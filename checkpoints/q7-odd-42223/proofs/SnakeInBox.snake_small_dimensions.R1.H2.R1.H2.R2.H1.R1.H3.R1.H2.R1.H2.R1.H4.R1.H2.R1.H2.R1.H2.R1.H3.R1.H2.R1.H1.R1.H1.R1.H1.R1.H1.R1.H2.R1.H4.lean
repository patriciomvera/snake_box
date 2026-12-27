import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (lf 12013887651) (lf 12027664488512300269574) (lf 62129789829168)) (node (node (lf 9887797121270329483268) (lf 12885819456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707655931444491223180) (lf 123709085556881) (lf 68727732019293)) (node (node (lf 117108257235077) (lf 16912449656) (lf 117108257235077) (lf 117108257235077)) (lf 3557179412) (lf 4501428942933745877018) (lf 3277083)) (node (lf 50579682574356) (lf 69823350956091) (lf 53332622835744) (lf 12483354682))) (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 12148121765) (lf 1794253) (lf 2056439)) (node (node (lf 2214731785) (lf 917571) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 1744981) (lf 69826438225983)) (node (lf 84023517438318590189256710) (lf 531458844581576742) (lf 53332555767885) (lf 3195205)) (node (lf 14966595743) (lf 106115691405495) (lf 1958087) (lf 14362402902))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 7315628109) (lf 8121147447)) (node (node (lf 5570207763) (lf 14227767375) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 8117540287063797563540) (lf 141304358772929)) (node (lf 18143619768329) (lf 105565532897460) (lf 139103053717709) (lf 3162463)) (node (lf 6509830169) (lf 4362584096) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 40134925950981) (lf 13893058618) (lf 40134925950981) (lf 40134925950981)) (lf 102816082649251) (lf 1712335) (lf 8523833451)) (node (node (lf 46732801122323) (lf 14227996756) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 9076798002144061571222) (lf 3211529)) (node (lf 1269787) (lf 12953542829) (lf 140202833862875) (lf 3342703)) (node (lf 1008911880453079192) (lf 811075) (lf 139104127393965) (lf 12482723880)))) (node (node (node (node (lf 548899) (lf 11543314476) (lf 548899) (lf 548899)) (lf 29139809902627) (lf 44535120453641) (lf 62129655382064)) (node (node (lf 9961593105864873607174) (lf 589891) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 5839167571) (lf 68727664902236)) (node (lf 954846693886673028) (lf 12416622771) (lf 16846151899) (lf 3227941)) (node (lf 2214846491) (lf 69823350956079) (lf 9445746397716005191888) (lf 1597447))) (node (node (node (lf 4630585349) (lf 12080242740) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1794243) (lf 2056371)) (node (node (lf 5436088337) (lf 16912449603) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 50583239802900) (lf 572024230268092478)) (node (lf 100615985504407) (lf 101717107859607) (lf 6510321741) (lf 3227975)) (node (lf 12819095703) (lf 140200686117047) (lf 135255903748262) (lf 1106032))) (node (node (node (lf 1105927) (lf 116560447045686) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 14832771277) (lf 13798732086666477617206)) (node (node (lf 10134659219) (lf 15033172047) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 9003002018649834291348) (lf 141304291655872)) (node (lf 17593863929864) (lf 279255615845777434) (lf 53332690034775) (lf 3318163)) (node (lf 35736342700049) (lf 12953575609) (lf 68727060930637) (lf 10201194520))) (node (node (node (lf 40134926082057) (lf 12483166266) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 1712209) (lf 8255135803)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 123709622509781) (lf 3195149)) (node (lf 10404369013426501148690) (lf 16980074669) (lf 140202699612375) (lf 3219847)) (node (lf 2617548835) (lf 1613893) (lf 62129856929839) (lf 589864)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 43985364631560) (lf 1007699)) (node (node (lf 1695889) (lf 1597519) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 5839151123) (lf 16980599021)) (node (lf 30238247673875) (lf 12416622741) (lf 9224371956933029675162) (lf 3195179)) (node (lf 2080595991) (lf 69823216705591) (lf 9445746397715736690848) (lf 1105992))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (lf 10846892702916925472774) (lf 1679437) (lf 16980549845)) (node (node (lf 11879456905) (lf 647240) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 121510599237843) (lf 9445881521099734106334)) (node (lf 118209782210711) (lf 9076653869361651925142) (lf 8389369941) (lf 3244363)) (node (lf 2214846489) (lf 140200551866551) (lf 7449960547) (lf 16912539772))) (node (node (node (lf 581639) (lf 12214796342) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 13758931085) (lf 2023639)) (node (node (lf 12013756563) (lf 983119) (lf 12013756563) (lf 12013756563)) (lf 97318457409680) (lf 531476438915366982) (lf 3195139)) (node (lf 119307817394327) (lf 549471593488007194) (lf 69825498701855) (lf 3309923)) (node (lf 87046201075363972919787536) (lf 12953526449) (lf 13429734148749316948012) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416811) (lf 53331750395921) (lf 16980598971)) (node (node (lf 5704425477) (lf 139652339056726) (lf 5704425477) (lf 5704425477)) (lf 12550856883) (lf 123159866687700) (lf 3260687)) (node (lf 2214813717) (lf 16980025517) (lf 9371954918370892693662) (lf 1105960)) (node (lf 2886000675) (lf 11953832472922519257092) (lf 13503584176538449985582) (lf 14362001448)))) (node (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 876621) (lf 549504032302579762)) (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 14698602707) (lf 16980484317)) (node (lf 47832447000599) (lf 34638307680295) (lf 6510321755) (lf 3244351)) (node (lf 6375858207) (lf 69823216672799) (lf 1941701) (lf 1695879))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 12282355879) (lf 5436448781) (lf 16443416757)) (node (node (lf 7674638256168252833928) (lf 917576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 117112149942421) (lf 9445881518900173848766)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 139103053766869) (lf 3178833)) (node (lf 53328528793625) (lf 9371810785588751483038) (lf 15906726059) (lf 94568200896536))) (node (node (node (lf 1630343) (lf 12482797626) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 663631) (lf 8523849851)) (node (node (lf 1677893651) (lf 17046683727) (lf 1677893651) (lf 1677893651)) (lf 3959857203) (lf 122609976631495) (lf 3293443)) (node (lf 7969822190145161576596) (lf 12819325083) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 106113677861009) (lf 1597507) (lf 139104127639725) (lf 139648178307096))) (node (node (node (lf 3020038157) (lf 13893107776) (lf 3020038157) (lf 3020038157)) (lf 216197523944275980) (lf 62128917192721) (lf 16846250171)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1794139) (lf 3211543)) (node (lf 2214764557) (lf 1564735) (lf 53332689952801) (lf 12080701492)) (node (lf 11476967587) (lf 14295801989) (lf 1144045712696787118) (lf 16912449576))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 801734203301724323) (lf 963883583311200390) (lf 508967238280806448)) (node (node (lf 112159850864772) (lf 12885884992) (lf 112159850864772) (lf 112159850864772)) (lf 1433647) (lf 123159329751244) (lf 68727664902236)) (node (node (lf 117110136316053) (lf 17046683768) (lf 117110136316053) (lf 117110136316053)) (lf 29140413874196) (lf 14967087323) (lf 3277089)) (node (lf 50579682574348) (lf 35738356211759) (lf 53332488618016) (lf 12885426183))) (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 11611185285) (lf 1925325) (lf 2023635)) (node (node (lf 3288473609) (lf 1597552) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 51132995624981) (lf 572024230805094494)) (node (lf 84023517546408279781031942) (lf 531458844581576726) (lf 68725987057749) (lf 3227973)) (node (lf 10671579287) (lf 140200686117051) (lf 1958055) (lf 15033171975))) (node (node (node (lf 13221666949) (lf 12214403126) (lf 13221666949) (lf 13221666949)) (lf 26391030841380) (lf 6241755149) (lf 8523800663)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 62125695639569) (lf 9003002018649834406036) (lf 141304224555201)) (node (lf 17593863946260) (lf 105565532897432) (lf 1135030266232520908) (lf 3211615)) (node (lf 4362346513) (lf 35738289045536) (lf 68727060930667) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 116560715481146) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022243) (lf 1695943) (lf 8523833435)) (node (node (lf 1677893637) (lf 14228062292) (lf 1677893637) (lf 1677893637)) (lf 3691405331) (lf 9076770979996205891734) (lf 3227913)) (node (lf 3959676955) (lf 16980123835) (lf 140202833862871) (lf 3211639)) (node (lf 1008911880453079184) (lf 1614019) (lf 1135037413930401964) (lf 12885426216)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543371820) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 44535120437257) (lf 1007735)) (node (node (lf 1187975) (lf 1597512) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 6107603027) (lf 8389492828)) (node (lf 7822230218758660702340) (lf 12148170917) (lf 14967070875) (lf 3211559)) (node (lf 2214846487) (lf 69823350956063) (lf 8302034753247350751392) (lf 1105987))) (node (node (node (lf 1409392645) (lf 13893009460) (lf 1409392645) (lf 1409392645)) (lf 25841275035683) (lf 1925315) (lf 1728691)) (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 46734747664404) (lf 572022031244836926)) (node (lf 118208171548823) (lf 100617327796375) (lf 8389402717) (lf 3342663)) (node (lf 14966579351) (lf 140200686117039) (lf 1925227) (lf 983047))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 26391030824968) (lf 15906513101) (lf 2089207)) (node (node (lf 10403094675) (lf 15034081376) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 1761367) (lf 141304157438144)) (node (lf 88520954929301) (lf 549473243359494186) (lf 69825498701915) (lf 3342687)) (node (lf 53328528744465) (lf 17248559295) (lf 68727060930605) (lf 13892780056))) (node (node (node (lf 79790579942186610048679940) (lf 12483231802) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053944579064422562) (lf 53331750395977) (lf 17114833147)) (node (node (lf 46730922074117) (lf 14362214486) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 119311441764505) (lf 3162383)) (node (lf 102265185853586) (lf 12953493677) (lf 140202699579551) (lf 10200743943)) (node (lf 2885984291) (lf 46734412161093) (lf 69826572574767) (lf 647208)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 43985364615176) (lf 1007667)) (node (node (lf 1302663) (lf 1695939) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14430150867) (lf 16980599005)) (node (lf 47830433718291) (lf 12148056213) (lf 1810525) (lf 3309867)) (node (lf 6375596059) (lf 69823216705583) (lf 9445746396616225063072) (lf 647175))) (node (node (node (lf 4630814725) (lf 12080513076) (lf 4630814725) (lf 4630814725)) (lf 10846928735012479320070) (lf 5436448837) (lf 16980549813)) (node (node (lf 14026940553) (lf 14227767368) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 119311307530437) (lf 9445881521099734106302)) (node (lf 6715326495144419672198) (lf 9076626847213796245654) (lf 8389369933) (lf 3260747)) (node (lf 4362346527) (lf 140200551833775) (lf 8255299691) (lf 17046683655))) (node (node (node (lf 1122439) (lf 138550679928886) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 15906611405) (lf 2023607)) (node (node (lf 14161240211) (lf 1695864) (lf 14161240211) (lf 14161240211)) (lf 105564995960976) (lf 531476438915366934) (lf 3227907)) (node (lf 119309428007061) (lf 4501284809600976371738) (lf 69825364451415) (lf 3342691)) (node (lf 106113677910169) (lf 12953526433) (lf 13429788191944845393964) (lf 10201464856))) (node (node (node (lf 79174032212100) (lf 13087801408) (lf 79174032212100) (lf 79174032212100)) (lf 59926403964965) (lf 62128917192777) (lf 17114816747)) (node (node (lf 5704687637) (lf 15033303136) (lf 5704687637) (lf 5704687637)) (lf 12282388643) (lf 119311374647448) (lf 3293455)) (node (lf 6241394715) (lf 105565599989932) (lf 9371950412022486253726) (lf 11543085063)) (node (lf 6644129827) (lf 11953868503918561476612) (lf 17114718443) (lf 15033172008)))) (node (node (node (node (lf 1597587) (lf 139649520484396) (lf 1597587) (lf 1597587)) (lf 11611185315) (lf 12175328519692063703106) (lf 2056437)) (node (node (lf 1695919) (lf 14362894422) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 14430134419) (lf 9445872513900345131228)) (node (lf 47832446984211) (lf 34638307680279) (lf 68725718605909) (lf 3277119)) (node (lf 3468267126628559306774) (lf 96111964126363120197550110) (lf 1941669) (lf 14227767303))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 819750800901554310) (lf 6241755205) (lf 2023543)) (node (node (lf 1204243) (lf 983112) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 121510599237829) (lf 9408965512754617893054)) (node (lf 1253401) (lf 101717107974297) (lf 123709890928845) (lf 3211601)) (node (lf 53330676293663) (lf 1581121) (lf 16040943787) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 647239) (lf 8389615723)) (node (node (lf 29138736029715) (lf 17047347326) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 122609976631447) (lf 3326211)) (node (lf 7969822186296669536392) (lf 16845856923) (lf 105785658228184424664121374) (lf 3244399)) (node (lf 123705863905425) (lf 565315) (lf 16980484301) (lf 11543085096))) (node (node (node (lf 42334217707533) (lf 116561118134336) (lf 42334217707533) (lf 42334217707533)) (lf 486415151055323172) (lf 101553310987325458780586000) (lf 16846119099)) (node (node (lf 117108257235091) (lf 983152) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 6376104027) (lf 3227927)) (node (lf 6241394709) (lf 35738356244535) (lf 53332555735073) (lf 12214255623)) (node (lf 12013838499) (lf 954875284410613892) (lf 62129856946257) (lf 17046683688))))) (node (node (node (node (node (lf 548869) (lf 11543273516) (lf 548869) (lf 548869)) (lf 1351717) (lf 44535120453701) (lf 508967238280806448)) (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 3288719403) (lf 114912791199888) (lf 8389607532)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 29140413874196) (lf 16846135515) (lf 3178789)) (node (lf 50579279872012) (lf 35738356211743) (lf 123710025212121) (lf 12886007872))) (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 12148056197) (lf 1794255) (lf 2023603)) (node (node (lf 5435957257) (lf 983107) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 51132995510293) (lf 572024230805094462)) (node (lf 100615582834835) (lf 531454995955236886) (lf 6510321749) (lf 3342661)) (node (lf 12819095707) (lf 106115691372719) (lf 1630375) (lf 15033491552))) (node (node (node (lf 13221798021) (lf 12214460470) (lf 13221798021) (lf 13221798021)) (lf 216195324652584968) (lf 3984911095072614285324) (lf 8523800631)) (node (node (lf 3422740499) (lf 14362001487) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 9002984002601856041108) (lf 141304291885280)) (node (lf 13745371906056) (lf 105565532881048) (lf 1135028616763703500) (lf 3244383)) (node (lf 6509830161) (lf 35738289045536) (lf 62129722712109) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 117660227125306) (lf 40133852274697) (lf 40133852274697)) (lf 837765199746654370) (lf 1827023) (lf 8523833403)) (node (node (lf 3556974613) (lf 138552693194836) (lf 3556974613) (lf 3556974613)) (lf 3959840803) (lf 9076798002144061472918) (lf 3326217)) (node (lf 3959644179) (lf 12550840493) (lf 123710025162911) (lf 3252619)) (node (lf 1008911880453030032) (lf 1630403) (lf 1957999) (lf 548904)))) (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 43985364631620) (lf 974931)) (node (node (lf 1302673) (lf 647235) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 5704933395) (lf 17249050875)) (node (lf 1237015) (lf 12148170901) (lf 14698569883) (lf 3227943)) (node (lf 4228128799) (lf 34638576148527) (lf 9445746397716005191840) (lf 1597575))) (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (lf 30239321546787) (lf 1925339) (lf 1126035163149123762)) (node (node (lf 2951695242168969035784) (lf 17046683715) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622121) (lf 414377900465750036) (lf 141304358985951)) (node (lf 118209782161559) (lf 7010591510958326464662) (lf 68725718556749) (lf 3162443)) (node (lf 14966841503) (lf 140200686117023) (lf 7449976939) (lf 1106040))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 1400875) (lf 14832738501) (lf 17114783959)) (node (node (lf 12013707411) (lf 917583) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 47834326425623) (lf 3162371)) (node (lf 101715094462613) (lf 549473243359494170) (lf 69825498701911) (lf 3195235)) (node (lf 53330676293657) (lf 141300197744817) (lf 62129722466349) (lf 116558433779736))) (node (node (node (lf 79791760533807327459983364) (lf 138550948364346) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 62127843418185) (lf 16980599019)) (node (node (lf 46732801155093) (lf 14362280022) (lf 46732801155093) (lf 46732801155093)) (lf 12148170915) (lf 123709622509721) (lf 3211535)) (node (lf 119857371898002) (lf 16980123829) (lf 8265145767599913156766) (lf 10201653272)) (node (lf 3422855203) (lf 42336097181701) (lf 69826438324271) (lf 1695784)))) (node (node (node (node (lf 1204359) (lf 11543642156) (lf 1204359) (lf 1204359)) (lf 10773096719422698307588) (lf 647245) (lf 811091)) (node (node (lf 1433735) (lf 14227767363) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 14698586323) (lf 17249050861)) (node (lf 30238650343447) (lf 9002839869819446395028) (lf 53332555817045) (lf 3326251)) (node (lf 4228112407) (lf 69823216705567) (lf 7181459491) (lf 1695751))) (node (node (node (lf 2508919334607006007301) (lf 12080578612) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100617059360931) (lf 6241787981) (lf 2007253)) (node (node (lf 14027071633) (lf 14362001480) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 121510330785989) (lf 9445881521099733975230)) (node (lf 7895918115861830975622) (lf 9076653869361651826838) (lf 123709890978005) (lf 3293515)) (node (lf 6509830175) (lf 140200551833759) (lf 7449960491) (lf 17046757502))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 15906480269) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 16912449615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 531472590289027094) (lf 3252619)) (node (lf 6789122479188201341064) (lf 12819325107) (lf 52232909938719) (lf 3195245)) (node (lf 123705863954585) (lf 17248559289) (lf 16980484331) (lf 10201530392))) (node (node (node (lf 83572078723204) (lf 12885491776) (lf 83572078723204) (lf 83572078723204)) (lf 26941055082509) (lf 53331750363153) (lf 17114816731)) (node (node (lf 46732801122309) (lf 15033368672) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 123159866687640) (lf 3326223)) (node (lf 1812111373) (lf 138551351525548) (lf 1843297) (lf 11543830572)) (node (lf 3615787041520735256611) (lf 14295867589) (lf 140203773485231) (lf 917544)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 12148056227) (lf 1695949) (lf 2007251)) (node (node (lf 927837191354318982) (lf 15033172035) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 14698569875) (lf 2089087)) (node (lf 47832447049751) (lf 34638307581975) (lf 6241869909) (lf 3350935)) (node (lf 10805829783) (lf 96114251527134608856825886) (lf 1613989) (lf 14228185172))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 7315497029) (lf 8523817079)) (node (node (lf 1543675923) (lf 16912449608) (lf 1543675923) (lf 1543675923)) (lf 62125695672337) (lf 121510330671253) (lf 141304359002337)) (node (lf 18143619768341) (lf 106115288719513) (lf 139103322218709) (lf 3244369)) (node (lf 2214797329) (lf 35738356162593) (lf 16846250155) (lf 100065759117336))) (node (node (node (lf 22541666164741) (lf 12482838586) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 778319) (lf 8389615707)) (node (node (lf 3556941843) (lf 117661971955796) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 9076798002144061571270) (lf 3350935)) (node (lf 7969822190145161576584) (lf 9224227823600260169882) (lf 105785658223678075989245982) (lf 3285391)) (node (lf 123708011454617) (lf 581699) (lf 16980484269) (lf 12080021544))) (node (node (node (lf 3020005381) (lf 117660629778496) (lf 3020005381) (lf 3020005381)) (lf 486415151055323148) (lf 101553901283135817486237712) (lf 9372081034554964132026)) (node (node (lf 117110136283283) (lf 16912449648) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 6241869851) (lf 3277079)) (node (lf 6241296397) (lf 35738356244527) (lf 53332622934096) (lf 12214919222)) (node (lf 11476983971) (lf 1630279) (lf 62129856946225) (lf 98967589650476))))) (node (node (node (node (node (lf 286739) (lf 13087637548) (lf 286739) (lf 286739)) (lf 24741763391523) (lf 40136939708425) (lf 62129789599792)) (node (node (lf 647199) (lf 139650862661696) (lf 647199) (lf 647199)) (lf 3288719399) (lf 1728595) (lf 8389607516)) (node (lf 810731505810817156) (lf 3557064724) (lf 14967070931) (lf 3195173)) (node (lf 50579682525196) (lf 69823350956087) (lf 141302345490653) (lf 548871))) (node (node (node (lf 2483101701) (lf 12080185396) (lf 2483101701) (lf 2483101701)) (lf 810742502000967812) (lf 1925327) (lf 2056403)) (node (node (lf 3288604689) (lf 1597560) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 50583239802948) (lf 572024230804963390)) (node (lf 118207768879251) (lf 531458844581478422) (lf 68725987057741) (lf 3211591)) (node (lf 14966579355) (lf 106115691372703) (lf 16040648871) (lf 917511))) (node (node (node (lf 7231862348606289805445) (lf 13893025846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542538801160) (lf 14027432133) (lf 7986667575)) (node (node (lf 3025491222364862709779) (lf 14362992726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91880723694654925561987088) (lf 9003002017000365523092) (lf 141304291885248)) (node (lf 17593863946248) (lf 1531963) (lf 1826911) (lf 3277151)) (node (lf 6510092321) (lf 4362469408) (lf 68726792478765) (lf 10201137176))) (node (node (node (lf 40134926016521) (lf 123157785346106) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 1958095) (lf 8255266875)) (node (node (lf 5704458261) (lf 139652204838996) (lf 5704458261) (lf 5704458261)) (lf 3959840787) (lf 9076798001593970114710) (lf 3178765)) (node (lf 6107389979) (lf 16980074677) (lf 140202833862815) (lf 3187075)) (node (lf 1335331) (lf 1728707) (lf 69826572574827) (lf 1597480)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 40136872591368) (lf 974899)) (node (node (lf 1433745) (lf 1695811) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 6107619411) (lf 139105067180253)) (node (lf 17044108140563) (lf 99517816152213) (lf 16846119067) (lf 3309863)) (node (lf 6375612447) (lf 34638576148511) (lf 9445746397716005126304) (lf 589831))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 1053962173398220994) (lf 2072821)) (node (node (lf 10805715081) (lf 17047249022) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 50583239688212) (lf 140204578693311)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 6241820749) (lf 3195211)) (node (lf 1318945) (lf 105015911309487) (lf 7315742819) (lf 16912449543))) (node (node (node (lf 319495) (lf 12214730806) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 15906480325) (lf 17114783927)) (node (node (lf 10403111059) (lf 1695856) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 52232641372183) (lf 3187075)) (node (lf 119307280507029) (lf 549473243359428634) (lf 53332690001951) (lf 3228003)) (node (lf 53330676293649) (lf 141300197744801) (lf 68726792233005) (lf 117657945423896))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941055131685) (lf 62128917192781) (lf 16980599003)) (node (node (lf 3556941829) (lf 138552827412566) (lf 3556941829) (lf 3556941829)) (lf 12148170899) (lf 123709622493337) (lf 3244303)) (node (lf 119859250970779) (lf 16980123821) (lf 9371954918371161129118) (lf 327687)) (node (lf 6644080675) (lf 46734143692805) (lf 13503521126143666798638) (lf 14227767336)))) (node (node (node (node (lf 1335431) (lf 11543707692) (lf 1335431) (lf 1335431)) (lf 10773132750418740527108) (lf 745549) (lf 679987)) (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 14295916691) (lf 17249050845)) (node (lf 47830836387863) (lf 1499191) (lf 68725987057755) (lf 3178801)) (node (lf 6375596055) (lf 69823216672815) (lf 1594332548849745954) (lf 1105999))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 12282290339) (lf 7315529805) (lf 2007221)) (node (node (lf 14027202705) (lf 15033172040) (lf 14027202705) (lf 14027202705)) (lf 62125695672361) (lf 121510330785941) (lf 9445881521099197104318)) (node (lf 7896026205551489900678) (lf 9076653868811560468630) (lf 139103322218715) (lf 3342667)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 7181459499) (lf 10200875032))) (node (node (node (lf 1368199) (lf 105565599039546) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 1695823) (lf 2056315)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 531476438915268630) (lf 3285391)) (node (lf 7969714099905612644488) (lf 12819325099) (lf 69825364418591) (lf 3309933)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 15906726061) (lf 138548666662936))) (node (node (node (lf 83572548509830) (lf 12885549120) (lf 83572548509830) (lf 83572548509830)) (lf 59926672416805) (lf 62127843385361) (lf 17114816699)) (node (node (lf 83418980840614172431630340) (lf 138553498501216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12550824099) (lf 123159866671256) (lf 3195157)) (node (lf 6241345549) (lf 138550948823212) (lf 53332690051105) (lf 12080021511)) (node (lf 11208532131) (lf 13758931077) (lf 17114718383) (lf 983080)))) (node (node (node (node (lf 873787397950718084) (lf 102266661453876) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 1679555) (lf 2007219)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 8043744303020015894674) (lf 69826975227967)) (node (lf 84022336846697872777953286) (lf 279253416822489110) (lf 8389369947) (lf 3178821)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 134156257886372) (lf 14362001415))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 5167947789) (lf 8121147479)) (node (node (lf 1812111379) (lf 17046683720) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 9003002018649834406084) (lf 141304359002305)) (node (lf 13745439023113) (lf 106115288703129) (lf 139103322218701) (lf 3342673)) (node (lf 4362346521) (lf 4362584112) (lf 1126030764565946538) (lf 102264782405656))) (node (node (node (lf 40133852209157) (lf 12482895930) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 909391) (lf 8389615675)) (node (node (lf 5704425491) (lf 123159530176596) (lf 5704425491) (lf 5704425491)) (lf 3959873587) (lf 8191327264458147414166) (lf 3178761)) (node (lf 7969822190145161560200) (lf 12953542837) (lf 123710025195735) (lf 3309935)) (node (lf 123708011454609) (lf 680003) (lf 15906480301) (lf 12214255656))) (node (node (node (lf 5167751181) (lf 123158187999296) (lf 5167751181) (lf 5167751181)) (lf 486413501586505740) (lf 101553901350691461298487312) (lf 2072701)) (node (node (lf 99516071190661) (lf 17046683760) (lf 99516071190661) (lf 99516071190661)) (lf 3557179428) (lf 6376087579) (lf 3195163)) (node (lf 17593931038732) (lf 35738356244511) (lf 53332622934048) (lf 12482723847)) (node (lf 12013854883) (lf 12027628456416746422278) (lf 62129789829200) (lf 100067101294636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdec483c2bb077d 0x14642a4857e9213 0x11bc29485829217 0x134c30b8322921b) (w 0x4742a78385121f 0x191c08c84d49223 0x10ae215801e9227 0x245637587670e2d)) (q (w 0x1a6a48bc65f0d09 0x1d9439849198a7a 0x246e005841b0da6 0x2476046808f076d) (w 0x247e29c8541085d 0x139a490c2d70601 0xb6417f49238932 0x2c36a86d2924b))) (q (q (w 0x1b443b486ec8da7 0x58c36ac00b0112 0x61c0c0807d02ca 0x249e24e862c830f) (w 0xc02494c1cd0781 0x77c04e492b85b2 0x83417f492d83ae 0x24c6295857e925f)) (q (w 0x1bd604486dd0de9 0x1d9c36f49338e56 0x24d6044806f0dd6 0x27249bc37b0645) (w 0x14c4343493983b6 0x3ec24b84c29277 0x24fe2e08684927b 0x7a4a0c49309b9)))) (q (q (q (w 0xf1a4a1c21d044a 0x251e1598945837e 0x4ca4a4c54d0afd 0x18b24a5c1a3019e) (w 0x125c316494d8ca2 0x2546338862c929f 0x254e29281c70afd 0x15d41dd869d0d91)) (q (w 0x255e24984e292ab 0x4d24acc53d0985 0x256e19783330352 0x1bb44aec7690e5d) (w 0x1a9a4afc0890836 0x193435849618722 0x259619f87e292c7 0x7a4b3c6bd10fd))) (q (q (w 0x35242dc85b0f02 0x230c04e4969892e 0x225c00f496b8f3a 0x1c463b48710912f) (w 0x1bfa4b6c0fd12d1 0x149425746ff8ed2 0x25c632684e092df 0x55a4b9c4890955)) (q (w 0x1254261497583ba 0x25e61d2832c92ef 0xcd24bdc19f0139 0x25e41d283358c4a) (w 0xea432786b292f3 0x25fe16b830292fb 0x1a1a2d3c5a70d75 0x197c34349818c22))))) (q (q (q (q (w 0x261633b835c9307 0x19ac4c3c62f0d35 0x262e335869a9313 0x26362e085130d35) (w 0x160a4c7c3a10661 0xeb404e49918a46 0x19bc21749938756 0xec419849958cda)) (q (w 0x26662a686a6932f 0x221a36ec6dd0e6d 0x193435a499b8722 0x267e35e899d8ac6) (w 0xcc24d0c5b706a5 0x1cbc20d49a38c9e 0x269e28984c6934b 0x1f7a4d4c6130d0d))) (q (q (w 0xe4419149ab85ae 0x184c35349ad8c8a 0x19941a549af8c1e 0x1aac30586a89363) (w 0xc0430b84aa8d53 0x103c052840c8d57 0x26d624484d29367 0x7860f0808d03c9)) (q (w 0x1a120f2c2d90609 0x1da436849b78cb2 0x1b3c396841a9373 0x1cb43b3871e8d9f) (w 0x404262472d87e2 0x26f624a84be9377 0x2724dfc387077d 0x126426e49c18252)))) (q (q (q (w 0x125426349c38abe 0x271e1fa84be938b 0x2726378875d0e35 0x85a4e5c089073e) (w 0xc1a0f6c2d703da 0x14e44e2421781da 0x1340278324938b 0x273e2e58916939b)) (q (w 0x10424e8c12d0665 0x75449c49d388e6 0x275616c892e9273 0x21524ebc3fd0b51) (w 0x6fc1bd87d90676 0x5124ecc3c7077e 0xe3419049db80d2 0x1b5c39949dd845e))) (q (q (w 0x83c12546d78836 0x277e1fa859e8e67 0x19ac338892b10dd 0x278e0d783c693c3) (w 0x167a228c4510b3d 0xc024f2c20507d2 0x3cc4f049e781e6 0x12aa4f0c66b1072)) (q (w 0x1a40a449e981da 0xcba4f6c1c113d7 0x4b419849ef86f2 0x27ce0e6814293e3) (w 0x138a4fac05b0495 0x6fc1e049f7825a 0x27ee398841a93f3 0x160a4fec64110a9)))))) (q (q (q (q (q (w 0xde419849ff88e6 0x280e07389ec9403 0x27663fd82b313b1 0x6fc2c984ed0fb1) (w 0xacc1e34a05835e 0xdb444387fb140f 0x19ac4f083711036 0x28144b988f09413)) (q (w 0xc541f4844701ae 0x23e4314861b0b3e 0x190449b4a05838e 0x434092885505be) (w 0xc4c125805b02aa 0x6bc50282051286 0x1fec15987b51412 0x1a4c338886f13b2))) (q (q (w 0x236c4ca85db1206 0x206c1b68887115e 0x1a4e33589e106e2 0x24de07381bf13d5) (w 0x221c3fd86930fb2 0x1a3433589e106da 0x250e24484a88d27 0x1a4e3358693117d)) (q (w 0x9a24ecc1c7078d 0x111c25f4297852e 0x186c27789e18b26 0x54c2634a058c4e) (w 0x54e313861b097e 0x2786313861b13c1 0x2812504c0d70601 0x24ac41c4a0583ba)))) (q (q (q (w 0x131c2cf80d70626 0x189c30d85db07ea 0x247c4ca867110de 0x19b4457869311ce) (w 0x22248fc66b11b6 0xaec1e346ed8dda 0x282e16c8a08932b 0x222506c1c10b05)) (q (w 0xb1e1638915922a 0xb3616782cd0139 0x283e08c86470645 0xc0c508c6170951) (w 0x28562e0859e9427 0x1a450bc4730825 0x45408886d49433 0x287616b82fe9437))) (q (q (w 0x12a250fc6110951 0x18742644a218a46 0x3b40a444c18982 0x288e31584c48993) (w 0x25ea512c639062a 0x25ee19983310542 0x1442513c4750821 0xb5c1924a298a72)) (q (w 0x28b6133835c9457 0x106a517c229066d 0x14ac34347378e6e 0xc02519c65f1463) (w 0x28d60798a119422 0x138c27284990add 0x28e6325862c946f 0x512371c7650dc5))))) (q (q (q (q (w 0x1d943914a3b8232 0x1d9c366800a8e47 0x28fe32c86a6947b 0x2906247854909a1) (w 0x272521c9a90601 0x43427047818f02 0x291e32c8686948b 0x24ba524c60f0601)) (q (w 0x26a417f4a4b9352 0x293623986089353 0x12a2527c48909a9 0x18442534a518c1a) (w 0x172c3fa4a538d0e 0x292e5258a558d16 0x1ade35c86210d6d 0x27235cc5cb0d15))) (q (q (w 0x26aa1dac3b3076a 0x26ae1838301041a 0x27252bc2d7125d 0x129a52cc3a7074a) (w 0x19044254a5b8912 0x18f44fe4a5d8c7e 0x11e4161860693fb 0x1bc63ae86f094bf)) (q (w 0xe743aec9c90111 0x272615782c3073b 0x1c1a396c72d0835 0x188c27247078ed2) (w 0x179430344df89be 0x17cc35944e588d2 0x298e2f285a894c3 0x137a532c6510b51)))) (q (q (q (w 0x1342533c7a10a8e 0x17fa202c57d080a 0x15f2534c6bb0bca 0x144c51a4a6b8a8e) (w 0x29be31085a894db 0x257a532c22914c9 0x1382538c5570aa6 0x192c35a4a738ca2)) (q (w 0x29de079892094eb 0x284a53cc5131305 0x3b41804a7b81da 0x1a0a53fc2d914fb) (w 0x21843c04a818cb2 0x2a0e09684de8f03 0x15c3da864f066d 0x140c35a4a8580aa))) (q (q (w 0x194c19845058a0a 0x19540988330950f 0x3cc2898a429513 0x106c36e87149517) (w 0x1da43ac46dd84aa 0x1c5620d85ef0e5e 0x1cbe2ef85d7085d 0x80a546c5231305)) (q (w 0x1c743a94a8f84ba 0x2a4600585970db6 0x1cbe43c88730e5d 0xcda549c5311469) (w 0x14c44c145a78b4e 0x1b343b38704952b 0x215a366c00b042a 0x4bc19847059256))))))) (q (q (q (q (q (q (w 0x2a662918a12952f 0x1a0a54dc2d70641 0x1d943a74a9d8a46 0x1cc620d85970e62) (w 0x2a54fc3e10c31 0x25743a146d18da2 0x1d741cd495d8836 0xb6c10886d28ebb)) (q (w 0x19dc35d4aa185ba 0x26e437c4aa38c9e 0x2a9609089b98016 0x134a378c6f10111) (w 0x1632553c4890232 0x1a1a554c6c10ac6 0x13942c74aab943e 0x1544a544e58d6e))) (q (q (w 0x1d602980749297 0x15c2201c3e50805 0x11942b6457188ca 0x15ce23285728adb) (w 0x127a2fcc4670bf1 0x11942b7449f87ce 0x8ee02b823a8adf 0x4ca09bc055026d)) (q (w 0x15409c413380aa 0x4d602a81348273 0x1212241c4610905 0x14c03b448588c2) (w 0x1ce029807280ef 0x27121fdc3e307f5 0xec455149c58c62 0x48602681209547)))) (q (q (q (w 0x11fa091c04d0245 0x116423d447f88b2 0xffe02883fe88f7 0x1aa200c0510801) (w 0x12c036406b8096 0x1be025806e80db 0x156a1f9c3db07e5 0x11742ac455b88ba)) (q (w 0x157622e855c8ab3 0x17ba2f8c45f0be1 0xf6c1f845ef88be 0x11f622c847c87e3) (w 0x8c22cbc3e10b2d 0x13408f4231809e 0x8ce0278232823f 0x28a24d6c2df1359))) (q (q (w 0x14ec4f04a29892a 0x281629d8a0493c3 0x1c5249ac04b1269 0x191c488471588be) (w 0x286e0268a1a9223 0x2a4e4c2c11391 0x1b6400546db8db6 0x1b6637780888017)) (q (w 0x222375c6eb0111 0x1cd420d40898de6 0x1bbe3a685968837 0x165a379c7530b2d) (w 0x1d442cb47358e9e 0x19263b186488b2f 0x1baa3a0c7670e81 0x1da437446eb8ece))))) (q (q (q (q (w 0x1bde3b486f68dd3 0x1d52390c7690e41 0x1da4368474d8ed2 0x1d3e3b489a48da3) (w 0x1ca2377c7690ddd 0x1d9437d47298eca 0x1c263b287088df7 0x1cd2386c7650e19)) (q (w 0x1d2400547358eca 0x2263a480888017 0x1b9220dc7490835 0x1c7436d46e58e3a) (w 0xf8e1f1801e8db7 0x7a20fc41f003d 0xf6400f43e787ce 0xf961f2801e87b3))) (q (q (w 0x7a214c429003d 0x224400f471d8f12 0x1d46449801e8e93 0x7a3a9c88b003d) (w 0x1f9c00f4755900e 0x1d96457801e8ec7 0x7a3b3c89b003d 0x21cc00f4769904a)) (q (w 0x1f9e420801e8f13 0x7a403c8a7003d 0x22ac00f47c58f8a 0x210644f801e904b) (w 0x10ba00fc8a3003d 0x4c217401b8036 0x7600e842e8027 0xffa217c78d085d)))) (q (q (q (w 0xf7420043ff87ba 0xffe22d83fe8803 0x1d42200c45b0801 0x118c20147518f32) (w 0xf663c583d88807 0x1c721f2c05907c9 0x1e5c3a4471d8092 0x10be3cc842e8e93)) (q (w 0x1d4a3c6c66f1451 0x1dd43aa47538f22 0x1d8e3b887628eab 0x1d9a3b2c7b50ec9) (w 0x1e7444b47678f42 0x1da63bc87688f33 0x1f9a3c4c7850f11 0x1eb4403479d8efa))) (q (q (w 0x1f163b687c48fcf 0x2102403c7b11049 0x1ea400f48258f4a 0x21063238aa6803f) (w 0xbdc439c3e3098d 0x1e62445c61f0c56 0xb5c19148918036 0x187c31584c69127)) (q (w 0x186c31384c4912f 0x14cc32d89fa9137 0x227e34586850a3e 0x131a451c6350b3d) (w 0x1b4a227c453089e 0x10a2453c2db05ba 0x2612455c2f905ee 0x18b2457c2f10762)))))) (q (q (q (q (q (w 0x1d2436a49858c6a 0x17cc2df49a587b2 0xac42e1895e9453 0x23243d186d4954f) (w 0x189c2614aad913a 0x1f9436a4aaf8c36 0x182c1a54ab18fd6 0xb7c117824f0642)) (q (w 0x2ad632283209567 0x100255bc08d05a1 0x91a499c45b1266 0x92255cc22d040e) (w 0x2aee50d822f0552 0x286a55ec2b70c11 0x93c36a4abf845a 0x7400d87e6849f))) (q (q (w 0x2ace1c68ab29583 0xd255fc22f157d 0x1f41f78061041e 0x74448403581e2) (w 0x2b0e03489d29123 0x232447c8abf1569 0x29441904ac5913a 0x12bc22c83db157e)) (q (w 0x18c56285250b06 0x39c0a4814300ba 0x7400d885a94a3 0x2b1e1bd89f8958b) (w 0x26b4564cabf0641 0x2b2e1c8864505be 0x1822566c2b3077d 0x743aa4acf8b82)))) (q (q (q (w 0x94c48d4ad18036 0x2c389825495a7 0xf9a56bc5b515ab 0x16424c849b003a) (w 0x257a56cc4df09c2 0x11b42094adb88de 0x2b7e176880695bb 0x2b86044875f0bdd)) (q (w 0x2b32571c3711069 0x4c3c44ae586f6 0x1da2573c01d0036 0x2ba600e801b0026) (w 0x2942568c01315a1 0x92a528c5750382 0x72c0a44aeb80d2 0x11e40564aed80c6))) (q (q (w 0x152c2a8895e815b 0x2b060098ac095df 0x11a43044af18bb6 0x2b160098ac495e7) (w 0x2bd636c872907fd 0x1d3a4ccc6431331 0x17943004af78bce 0x2bee290873695f3)) (q (w 0x12a257ec6651331 0x1e7257fc0e70a4a 0x211c00e80130036 0x35c08681449603) (w 0x81411483150666 0x2c0e174824b0492 0x2662574c82b15d1 0x2ba2582c6650702))))) (q (q (q (q (w 0x1ce2583c5db0baa 0x1b62584c47d0d9e 0x1342585c3890716 0x8345754b0d87fe) (w 0x1340258144961f 0x2b9e43c8ae69623 0x2c4e114810d066d 0xd4258ac20d042d)) (q (w 0xe044fc4b1782ca 0x224600988909633 0x121c0b085470a21 0x149457f81810afe) (w 0x190c4764b1b81ce 0x2c7e16083c6963b 0xdb444181bf1106 0x205a590c8fb0faa))) (q (q (w 0xe543534b2393aa 0x122c28a84a8964b 0x1f5453e88e2964f 0xefa594c83505b2) (w 0x2c845944b2b8702 0xdac40c4b2190d6 0x7341e34b29856e 0x2402597c2c1165b)) (q (w 0x6c3b14b219642 0x298a598c013003a 0x1fb45984a638452 0x2c8659087f69663) (w 0x12ac599c52107e1 0x1a9259ac48d0952 0x2cde33283930bd6 0x1824300846f15ed)))) (q (q (q (w 0x17142e6874e95ef 0x19942a88b249673 0x1bf459a81229677 0x17437686f10e42) (w 0x2cd60a1814915da 0x2b603182c30159 0x1a8a54fc3df153d 0x92259ec45f08ba)) (q (w 0x63c3534b3f8466 0x10ec1f84b41831a 0x12345a1c4a90956 0x1bac376871f0da2) (w 0x19940cb8b24968b 0x26e64dc8122964b 0x2cd25a3c489091a 0x280c0e085251286))) (q (q (w 0x2cec3bb8665167a 0x2d2631e8b371062 0x2d22056c1cb0159 0x2084361883301ce) (w 0x2d2618b8b2114fe 0x1b225a5c54d0245 0x2d3e34e8b4d8aea 0x2d4624584fb0951)) (q (w 0x15644a1843b12e5 0x1bb4378874f0e8e 0x25544198b370bce 0x208c3bb86a5167a) (w 0xe043538b5114fe 0x50a4aac63d0cca 0xf125a9c1b7032e 0x25525aac2bf0392)))))))) (q (q (q (q (q (q (q (w 0x2d5433286a716a6 0x2d224aac63d0702 0x29444184b499632 0x208416f83910d86) (w 0x294634e892b103a 0x19945a08b250285 0x39c4aa8a5096a7 0x20824aacb211692)) (q (w 0x23fa528c8390d7e 0x29425a4c8810d7e 0xdf41df4b559256 0x48c0a24b57855a) (w 0x1bf41f8800100ba 0x2c4437586f10e3e 0x6dc1bf83c08003 0x20c4597883296b3))) (q (q (w 0x24ac41c8b5b8d7a 0x2d6c5284b5596aa 0x25545aa80ed1072 0x250c599897292ab) (w 0x1bac38f8acb166a 0x52402e89eb1622 0xf7c1ed84aa94a3 0x15d41b686c89667)) (q (w 0x8cc12346c98d3a 0x2d442ac4b3580ba 0xe4450786a716ab 0x8844094b5b8cca) (w 0x14bc2db874e96bb 0x12a430c83510a3a 0x2d7e599848d02ca 0x186429785950e9d)))) (q (q (q (w 0x21d22cacb330952 0x1654244812313b6 0x14022cac63d167a 0x122c0b3851d16a2) (w 0x1d3c2db835096c3 0x250c30c852f02e6 0x1740a281230912 0x2d6c5af85950da2)) (q (w 0x2ccc59e8b6116a6 0x165631e86651622 0x12ac36880331669 0x185c16f82e505ce) (w 0x1bb4599836d0b2a 0x1bf43a380890e1e 0x2cf45888b370de2 0x165631e8b530cca))) (q (q (w 0x16544f5836d10e9 0x1c5a245958d92 0x153458646c99666 0x1bf436481230912) (w 0x2cf436c87290de2 0x10cc2c146c98cca 0x1be43a7852112de 0x2c9c59980c30246)) (q (w 0x12a436d8afa961b 0xd4c30b82e505ce 0x2bf414785ed161a 0x2b2c36483930d4a) (w 0x27ac0a1814900ba 0x199459e8b270382 0x18f45998b531622 0x220436188f28d93))))) (q (q (q (q (w 0x16562ca86c915f7 0x186411986ef0e15 0x1b260f4848d0222 0x1c2c3a18b5b0465) (w 0x12bc22085d28ddf 0x1d343688033041e 0x2ccc33286c90dde 0x1b4438545d383d2)) (q (w 0x12ac11980330d93 0x174c30b82df05ce 0x181c12585ad03d2 0x2d4c58886090492) (w 0x51457680851666 0x18c0a480a9014e 0x2bb457d85d38c7a 0x10ec25545958b2a))) (q (q (w 0x2c642ca46ef8952 0x11bc290857c8b2b 0x2bee1f8896e8e9b 0x7040a44b0d9406) (w 0x15743a68b0d00ba 0x1c7c5938aff0912 0x2c4437887470dd6 0x2cd6377874e961b)) (q (w 0x2d6e46c86bf10ed 0x2d7e303847307e1 0x1cc42d885af0c01 0x1c17386190e63) (w 0x7bc1214b63855e 0xcc1254b658456 0x2d943984b6780ba 0x17a45af4731855e)))) (q (q (q (w 0x1b4c51e89fb0e3e 0x2d9c398861905ca 0x2ccc25586ef16c6 0x1cc61578b11164e) (w 0x8ac124806915f5 0x48a115cb330db6 0x2bee0a28249045e 0x1cdc367871f0455)) (q (w 0x200a115cb271666 0x18042e2836d06e2 0x1741154b638bd2 0x12342ae8afb0e9a) (w 0x2c4459387310912 0x8ae3a186f9055e 0x11cc12482930c0d 0xfc2398c2af00d2))) (q (q (w 0x2d9c39647438e3e 0x8ac30884ab0dde 0x1cc41578b271666 0x182421e84ae8457) (w 0x8ac3a7846f0a42 0x2d2458682af16c6 0x8ae5938b3316b6 0x1234091837b1591)) (q (w 0x1bf45a186170912 0x2ccc37586f10e3e 0x116422e85808e9b 0x27cc588874c9593) (w 0x2b240a4805d13d6 0xdf41e2474d839a 0x7343a68afb855a 0x268430c422b8456)))))) (q (q (q (q (q (w 0xb9451e87428e9b 0x2ccc255872d0e9a 0x1d0c30b834c8e87 0x199c39684aa8e87) (w 0x148459987430c22 0x43c0c8805d0afe 0x50c0a48195032e 0x8ac04381b913d6)) (q (w 0xfc2043cb271622 0x1b3c376871f0e62 0x2c445938b330e9e 0x1c7c56183f08457) (w 0x148658886eb1266 0x8ac29082af16c5 0xfbc15780008457 0x18fc5a4822b16ce))) (q (q (w 0x183437784ab0c82 0xf9c316422b810e 0x27ac1be800087df 0x190431f82c1078a) (w 0x11f42ae85808003 0x1bac37887390e8e 0x1e9c0e689eb15f6 0x2c9c11581cd0002)) (q (w 0x183437784ab0c7e 0x7345644001810e 0xb041e2422b96b6 0x148639183f088fb) (w 0x522396c5dd1029 0x6441a6474380ba 0x40dc8143032a 0x8ac043860f0c16)))) (q (q (q (w 0x21e0df8b1e8003 0x8ae21a8433095d 0x117c303474d8c12 0x1af447949a188b2) (w 0x221a5a1c8ff15f7 0x1b0c47c496792ce 0x21c4b34b498d7e 0x60008b431692)) (q (w 0x259c5b1c1c90291 0x40318aed1692 0x64aa8b210b2a 0x51a2cac7610be1) (w 0x20fa4aac04d0096 0x91a5b2ca9f05be 0xe045664b6980d2 0x6073800096d7))) (q (q (w 0x1b4c37685e913f5 0x9c1244b6d8da2 0xb044ec4b6f8486 0x1f445b9c7d316e3) (w 0x1f6435f86bd0f82 0x2dde16083be96eb 0x2dd65ba8b798702 0x1f4a5bdc1c70781)) (q (w 0x11e43764b7596ea 0x1f0257bc60915ee 0x7142c14b7d86da 0x2e062ee859e96ff) (w 0x1eec4ea836f0f71 0x45ba87c116fa 0x219c59788688003 0x2dd63df886f0d7a))))) (q (q (q (q (w 0x2c2a5b1c06316c5 0x251c4004b838da6 0x2e0a5c2c7bf06e2 0xefc16d82dd0422) (w 0x1dfc1608a7d042e 0x3b45b1885f10b2 0x2dd45c2881f10d2 0x6540a14b758f7e)) (q (w 0x2e161b688569707 0xdbc10b820d1001 0x2dd442b8b85103e 0xe5c3764b758f7e) (w 0x45ba4b878732 0xadc16088028003 0x21f42a3896296eb 0x70429289430afe))) (q (q (w 0xdb43498945110e 0x81c128827a92c7 0x1acc1da809f16da 0x45c5b3851d0c9e) (w 0x25cc4a18113107a 0x21f431f8841136a 0x200c2c785470ac6 0x21e43c2888710fe)) (q (w 0x17944b1822b010e 0x1824300845908d2 0xdb41b885c116ea 0x2c4434986330d36) (w 0x190440e49639666 0x17842ec8ae896cf 0x15841bc8acd0ffa 0x11a42f2858f0d66)))) (q (q (q (w 0x29fc30486011062 0x20ba5b6c5c10582 0x20c440e85631082 0x2c6c5834b898a8e) (w 0x18bc34d8a7f0382 0x193c1bd881c9637 0x29fc1608b6d077e 0x163c4be8b8896db)) (q (w 0x182430084690bca 0x20841b787fd056e 0x29fc41885c116da 0x29fc58d8839130e) (w 0x258e073869312c6 0x174c59981c114a1 0x2cdc5a98665167a 0x2d843a749878c7a))) (q (q (w 0x1824300822b0bce 0x2c443768b330cca 0x179c2448b348457 0x1a9c3528b510ab2) (w 0x8aa528cb33167a 0x200c58dcb611672 0xe041b6837116ea 0x1bb4599898714a2)) (q (w 0x2cdc2e986f50e96 0x199459e8b531622 0xadc58d4b358c7a 0x20841b787fd1637) (w 0x261c528838114fe 0x1bb437a874b166a 0x174c5888b531666 0x18f43328b3d166e))))))) (q (q (q (q (q (q (w 0x20523a5c96301ce 0xdc40df83c70566 0x26d24b1c36d1102 0x29fc41949878c7e) (w 0x7a3a5c74b12c6 0x233c00e80130036 0x522528c5db12c7 0x92a59ac063037a)) (q (w 0x19bc57342b5856a 0x2dd44a24b398cda 0xdb41b8885716a3 0x2e263178b8096db) (w 0x8344f4880107d2 0xc0410b8617040a 0x21a45b6881f01da 0x1d2e0008b210e96))) (q (q (w 0xdec359864f0f79 0xdb43e08acd06f2 0x275430087bb0bca 0x17042ee87b9056e) (w 0x1a4c317869b0fa6 0x2dac3dc4b6d8fb2 0x2e2e1b683710f82 0x1eec5c6c2d913cd)) (q (w 0x1d2c3df8b6d1716 0x230c44840018002 0x22460df847c8e97 0x2db64ea85dd101d) (w 0x21ec46f8b2f11c1 0x22425c5c6bf0d7a 0x2e3e1b6887b0702 0x203a5c8cb8b11ce)))) (q (q (q (w 0x2de44ea887b06de 0x239c5c88b93905a 0x2e2e43188e11716 0x203c5c8c1bf1329) (w 0x2e561b6837110f6 0x2db63178b6d0d35 0x20b25cbc0e50601 0x2db648f8b9516da)) (q (w 0x2db25cac5470d4d 0x23845b68b93171e 0x218c3e68b8b0f9a 0x6c40340018002) (w 0x2db646b801d0026 0xba419c83a90661 0x2e3e3ac85f09717 0x23bc429864d1715))) (q (q (w 0x2e2e0868117022a 0x2c325c9c38f0645 0x1cc445e4b0d95da 0x1a74398c8d5161a) (w 0x2c3644286c111ee 0x9223a6c5cd0e99 0x2d8439b4b999626 0x174c37a822b0b8a)) (q (w 0x241431e8665166e 0x235415b874d161a 0x2d4a115c7af1152 0x7a41244b0d8c7a) (w 0x39c1154b9b8496 0x21c442836b1032 0x8ae47e8a7f106e 0x2c340a18b8b1209))))) (q (q (q (q (w 0x29fc41b80e70362 0x2e2e0db83c0961b 0x8ac5868b591109 0x43eb88e510da) (w 0x1bbc39b422b9642 0x2e7630886670cd2 0x2e7e3eb808711f9 0x1b625cccb99028d)) (q (w 0x45cf4ba18392 0x2e8e3068afe973f 0x2e8c47b856309c9 0x214c1d4863f11de) (w 0x29fc41b44e58c82 0x2e961eb83391747 0xea45d282a709c9 0x13ca272c64110a6))) (q (q (w 0x11a42c785930ac6 0x2d843a785c50c12 0x1d3437686f5173a 0x158c4da88ee8e9b) (w 0x2dc086858f0a8e 0xba45d2833105a2 0x2de1d4864f0672 0xa0c05b8ab310a5)) (q (w 0xdac40c8b350e9a 0x235445487af11ca 0x23dc47e88850fae 0x241427287311746) (w 0x23943eb888511fa 0x2e8c5948884816f 0x23f43eb88e5016e 0x23943eb8885161a)))) (q (q (q (w 0x2de3eb88e501ce 0x1bb41b58b1b1031 0x235445487af0ba6 0x18f459b8665110a) (w 0x22f2141cba301ce 0x2d040a384e580d2 0x18f43328283164a 0x1f5c47288fd016e)) (q (w 0xc8455f8322816f 0x81c11682428507 0x1cc602e87328ba7 0x44368b9f016d) (w 0xf1a000c22b1642 0x8743b140b7858a 0xdb453f87dc8457 0xdc45c887da8e67))) (q (q (w 0x1eda3a6ca7f0fba 0x1d343f187ef0e66 0x1fd43f787b70ff2 0x257a000c0010fc2) (w 0x1cce4058773100a 0x1d3622c845f0bfd 0x129a559c9cd0ef5 0x1e72586c3df07b6)) (q (w 0x4fc1234b1b85de 0x116422e857c827f 0x2ca62e486829643 0xea44d14b9d8a5a) (w 0x2e7e2f386a49347 0x2e8e157822f0491 0x2e960dc8115028d 0x2e9e2e5836b101d)))))) (q (q (q (q (q (w 0xafc5d4c1c9078d 0x1e8c44e895e9757 0x17b62f686a4975b 0x17425d7c2210b3d) (w 0xd4a2e8c41b0eae 0xe4435243538722 0x2ec610486d08eaf 0x170c3424bb38dda)) (q (w 0x2ec25dac8e10cbe 0xbfc37680db01d2 0x2d5c5ac8bab1256 0xa3412a4b5985b2) (w 0x27ec27e8351069a 0x110400586d30e26 0x1a1406d80e90412 0x275449582ff1306))) (q (q (w 0x20b45da82d90cbe 0x2ed63cd88951182 0x1b6c39b85c30fa5 0x3d410484410a36) (w 0x24944c1868501c2 0xcba5dbc7bb1256 0xa544af4bb9846e 0xab41c483be9777)) (q (w 0x2efe2918a80977b 0x8ca5e0c523148d 0x2f0e02780890e1e 0x197c34385310001) (w 0x62c4f54bc58002 0x4545c94bc793b6 0xb7c4ee4bc985be 0x2f2e145871493bb)))) (q (q (q (w 0xd325e6c5f10c0d 0xa2c12141898312 0x21c4704bcf8526 0x245a5e8cbc510f6) (w 0x2f145e888e1174e 0x6241e04ba78002 0x2a543e6418986fe 0x62c0cb857e97a3)) (q (w 0x45d38bd097a7 0x45e28bb4974f 0x1f245db4bb5974e 0x2ed43e687c30ed6) (w 0x2e9e000865f174e 0x12aa5dac547147d 0x24ec0004bb7891a 0x1a2a5e2cba710c6))) (q (q (w 0x39c2544bd18a62 0x2f143088bd10d02 0x2e9c3df88630002 0x2aae2988aaa8d03) (w 0x23245d64ba781ce 0x2f162918686975b 0x18b25e8c531148d 0x1b625eac49d05de)) (q (w 0x2bf21c6c38f071a 0x16c430c438f8722 0x11e40e589908b63 0xbbc17687e697af) (w 0x2f6e112875497b3 0x1a1a5eec5cb0d09 0xfac4af4bdf8a36 0x1a8a5f0c4af164e))))) (q (q (q (q (w 0x25025f1c6430a9a 0x4641934be58ac6 0xb8417186d097cf 0x27ec2aa86d897d3) (w 0xbcc17a83e28aab 0x2fb6131820297d7 0x2fbe174833b0665 0xcbc19882391381)) (q (w 0x1a924e0c33d14b2 0x38c0a44bf18c26 0x1134557405d80ba 0x15842c6489b9136) (w 0x6740994bf38a6a 0x27be11489ee97eb 0x263a5d9c2111765 0x1024303498f85e2))) (q (q (w 0xa6c0fe826697ef 0x2fee0dd83c097f3 0x5b41ae4bfd870a 0x20ec32f885297ff) (w 0x300e1fc83e29803 0x2b12602c4ef0985 0x19b43164c078a82 0x302e31584c29813)) (q (w 0x3036086854714e5 0x289417782ed1805 0x88c2154a25862a 0xb045754c038436) (w 0x30460e08142981f 0x301e4308539180d 0x304e23981c70b05 0x2baa60ac43712bd)))) (q (q (q (w 0x18445f14c17856e 0x306e23986069833 0x27b260ec6db0e49 0x185c26949ed81ca) (w 0x2b6a60fc119141e 0x14e42614adb88f2 0x131401d815a9843 0x198c4af4c238202)) (q (w 0x309e24984be984b 0x3092614c48909a1 0x6b45444c258cc2 0x137c2718a370c56) (w 0x30ae106824a946f 0x2bdc56d84410af9 0x17ac2f3866312be 0x1aa44cc81bb039e))) (q (q (w 0x35c2624c2d878a 0x30c62398580985f 0xbcc3298237066d 0x86c111885a9867) (w 0x30de2898686986b 0x47a61cc0d70985 0x30d44004c3b817a 0x30f60e08930986b)) (q (w 0x2a861838aa10601 0x30fe2f585e712bd 0x257c620c65b0d09 0x3102553c2b1154e) (w 0xe2c4af4c418b86 0x36c1804c438712 0x1bb436c86d1114e 0x311e09a8336988b))))))))) (q (q (q (q (q (q (q (q (w 0xc1c17f80e9114d 0x35c28984c29893 0x153c2a4895e9897 0x313e0d78154989b) (w 0x314615f81cf078d 0xe0c629c1cf12bd 0x31561df83c717fa 0xc8411ec23d05fd)) (q (w 0x110428b89fa98af 0x1a1a62cc6870d0a 0x317628b8c5b8cba 0x315e16b8c57077d) (w 0x216a62fc5230afd 0x1a1a630c2ed05de 0x1b52625c3011896 0x1d3a631c22f045a))) (q (q (w 0x283a632c5170a4e 0x26045104c6785ae 0x171c34249818a46 0x2842c04a218cb6) (w 0xa41f94c69814a 0x31b606e830098d7 0x158c637c64d09b9 0x2466318891898e3)) (q (w 0x1b62639c0dd0da5 0x160c2bf80ab0332 0x6740ad4c758512 0x28c4e54c7782be) (w 0x31ee2928a3498f3 0x31f62fb83ab0d65 0x10124e0c6531381 0x152c2be44058a92)))) (q (q (q (w 0x184c3424c7f8a32 0x147e28f8c5a9903 0x290a62dc64b18f9 0x320e2958c7d81ca) (w 0x4b432a84eb12ad 0x321e239857c990b 0x146628c854b0afd 0xd0a644ca1f0d05)) (q (w 0x250a645c31506d6 0xbec1f74c8d81e6 0xbee00d8013085e 0x1ffc647c20d0fbd) (w 0x6c00981069923 0x127406585109927 0xbee00e82fa992b 0xf9402a864d1245))) (q (q (w 0x1142491c4290ece 0xa84101445188aa 0x175457842a1853a 0xe1c3534af191a6) (w 0xcd41964c978c7a 0xcd632c8a30865b 0x326607980e50f99 0x250a64dc2f307c9)) (q (w 0xdc0ae4c9d8a62 0x1cc0ae403782b2 0xbcc11b8332993f 0x158433a86b49943) (w 0x256627489589947 0x3296074805f0291 0x1b52653c1a30269 0xef41a581eb050a))))) (q (q (q (q (w 0xf6c2564ca9839e 0x119435844ad87be 0xbbc3c44cab88ce 0x154435341ff83fe) (w 0x12fc07e83e2995b 0xbd43c44caf8986 0xaec4074cb185e6 0xaec4084cb390f6)) (q (w 0x17943024cb590fa 0x33e0678ca68c0b 0x131a653c5cb136d 0x160a65bc4970192) (w 0xcca65cc1c10a56 0x32e265dc05500ae 0xec43594cb988e6 0x19643514cbd8cee))) (q (q (w 0x330602183fa997f 0x330e19981a9065d 0x15344cc861109a1 0x331e23a8580998b) (w 0x11d623a81cf0b05 0x2a2652c8a890139 0x256a201c0590805 0xfa4206495b9976)) (q (w 0x332e2a08ae89993 0x33361d082f1065d 0x2ffa667c2f50fcd 0x23b20d1c35d0346) (w 0x1212668c8e30926 0x2bc0394cd3888e 0x7266ac15902b6 0x1b5266bc5350a76)))) (q (q (q (w 0x3bc06e8209057e 0xbfc0778bb099b3 0x11cc2064cdb8602 0x337e1bd83c099bb) (w 0x4e2670c1191821 0x73c36c4c7798ee 0x338e1df83c706fa 0x2b02630c2eb18c1)) (q (w 0x21845624ac191a6 0x2b464068ad0958b 0x259a514c6731451 0x175452849679692) (w 0x24ce028893294a3 0x27da5a4c2f717d9 0x18c44ac49f78caa 0x222e17c888a92b3))) (q (q (w 0x2f7a5f6c2d9172d 0x32ec4bd4bdf8cba 0x2ac63b78ab092f7 0x28925a3c04d168d) (w 0x18e46574a258c6a 0x2bbe22e8aee995f 0x2d824d2c71d1349 0x117453846698cd2)) (q (w 0x155622e855494e3 0x307a5b0c64717cd 0x13c6314be78c8e 0x243e323890e983f) (w 0x2b6a626c45d1899 0x117c61f4adb88b2 0x318e3218cc4987f 0x101263acac918e9)))))) (q (q (q (q (q (w 0x12b45f04405891e 0x2d165998b44895b 0x30b2553c2c5154d 0x19d45624be18a9a) (w 0x2562616c6770ce6 0xf7c5a349598926 0x18c429c869a968f 0x16e41ae4cc5923e)) (q (w 0x168426e45b98cf2 0x158c276858c99cb 0x33a619e833099cf 0x1b4a395c6e50e55) (w 0x19f2675c2110412 0x33b61f7842b0852 0xcbc101829d0771 0x149c3454cef9986))) (q (q (w 0x1bc437e812299e3 0x1644059899299e7 0x51a67ac0530ac6 0x33e60e58cf780c6) (w 0x33ee35382950d45 0x1a1258dc2ed1635 0xb641a882ff04e6 0x33fe1fc889699fb)) (q (w 0x3406368870b0465 0x152c35185fb0af9 0x72c5774d038cc6 0x17ec2f585830afa) (w 0x2bbe07788a68bf7 0x15045804d059616 0xe4455a4d078a72 0x289e0338a26956b)))) (q (q (q (w 0x120a684c5df0039 0x175c68444838896 0x342e32c89989a13 0x34363f982c111e5) (w 0x277e10d85df13bd 0x343e41982c10fb9 0x916149828b0489 0x8dc619814d065d)) (q (w 0x2a2c43d4d118ca6 0xc9c307831e9a27 0x5060a08248863f 0x232a193c2df1569) (w 0x192c6554ab58a56 0xdec61686ba9957 0x40c5124d1586f2 0x346615c895e9a2f))) (q (q (w 0x19645628aa311b5 0x119420e84670cbe 0x27ea68dc425084e 0x29941904c7398e6) (w 0x29ba532c46308ce 0x1bd2537c46308ce 0xacc5964d1d839e 0x34861bc83be9a3f)) (q (w 0x348e111821b0ea1 0x2dea692c0ed13e5 0x19544f84d2786f6 0x34a6106830693e3) (w 0x119420e84671a29 0xba419d83149a2b 0x299450788c69a57 0x8ee0fe823a9a5b))))) (q (q (q (q (w 0x291a697c54d12a5 0x33ac4fd4d318a26 0x34d628f80dd1a67 0x16a269bc48709a5) (w 0x119c19082290c96 0x234c320846388c6 0x192c68a4d3985ae 0x231a69ccd391a2b)) (q (w 0x236c1c38a6517c2 0x223c3ca84571a72 0x233c32082d70582 0xb044df48c791a6) (w 0x32aa69cc8cf14cb 0x34e446d86bd0cd6 0x231e46b88c71196 0xb7c655c3671589))) (q (q (w 0x235c2138425083a 0x190423188c71056 0x236a231cd1511a6 0x1aea231c4631a72) (w 0x119c33588c78c9e 0x3841804d3988ca 0x34f65bb88ce9a77 0xc1c49781c31a09)) (q (w 0x20ac406820d078e 0x1e5422b836706d2 0x2b1446782c1111e 0x109c212841d0702) (w 0x2bbe57783069a0b 0xde469c8d0511b5 0x235c23188471a7a 0x34160e0857e88c7)))) (q (q (q (w 0x235a69cc54d1369 0x34f6231887906c6 0x203269fc1c50b01 0xdb41b7882b13aa) (w 0x21e446b8d3d10c2 0x14c4644446388c6 0x211a69ec0e711af 0x26dc46d8aa3143a)) (q (w 0x118c2328467041a 0x350e32586ba9a83 0x190416b8d2d06f2 0x11942338aa3108e) (w 0x43c06348d391a6 0x107461688d2821f 0x2d4443c48d3868e 0x234c415836506be))) (q (q (w 0x233c231865911b6 0xd84043887891a7 0x234c34285cb101a 0x5bc23188cf0f96) (w 0x5ba3e5c4250132 0x234e21283470132 0xbc0f5828d15a9 0xd441a68c4105fe)) (q (w 0x1e5416c8cfd1256 0x118c32f88cf111e 0x233c2e58d4096a3 0x18d46024cfd88c6) (w 0x14ac29888cb1186 0x30162318a470a26 0x34c6028d4311b5 0x1f2c23284670196))))))) (q (q (q (q (q (q (w 0x234c562835b06b2 0x5b42138425083a 0xd7204cc4250132 0x172c34286571a42) (w 0x20345ba826710f2 0x26c213836506be 0x26604c88cf08c6 0x118c065c67f06e9)) (q (w 0x1704110828081a7 0xb4c06980830d0a 0x9ac0078091083a 0x218432f84270136) (w 0x118c00c82ef0132 0xdac5ee880c81a7 0x218432f80d306b3 0x233c23182ef0132))) (q (q (w 0x172469940998032 0x260c34282ff09fa 0x115c32f82d916a2 0x310405d888f0f2a) (w 0x233c23180991056 0x33ac148824281a7 0x1e5422b89fb12be 0x14cc345435b911e)) (q (w 0xd6c469c5c90f97 0x2ddc1e3818d0386 0xd8443c851f0582 0x34c5628cfd101a) (w 0x107404c882b1882 0x233c2318425084e 0x14c446140998176 0x118c68d86870c6a)))) (q (q (q (w 0x346c1ac88ce81a7 0x2f74231435988c6 0x1a14231435b919e 0x24ac69a82fe9187) (w 0xb6446185c90b86 0x1e5422b836110c2 0x20344678463111e 0x147c639435b86b6)) (q (w 0x118c447879508ae 0xd641ad882a9187 0x2dda1acc4631a36 0x2d4635d835b86f2) (w 0x2de41bc88c711b5 0x233c232846716ee 0x2ad2463c35910f2 0x1a1c0d785130b1e))) (q (q (w 0x2b1455186c7078e 0x119420e8467118e 0x19fc212842708c2 0x21e416084631a36) (w 0x314a212c8cf06b2 0x144c2c788cb0a2e 0x2ef4343838b035e 0x17242e183bf078e)) (q (w 0x30b446d86c70d0a 0x115c2308465083a 0x346c33f888f0f2a 0xb041dd842508c6) (w 0xfc140441d919e 0x29bc11b875104d6 0x172c4068d230b3e 0x346c04c86850b82))))) (q (q (q (q (w 0x26c1dd82d301a6 0x10741a38091119e 0xfe2128463084e 0xfe01f835910f1) (w 0x218446185331305 0x844104880d06c2 0x310449082ff125e 0x233c01f884705ae)) (q (w 0x273c406409188c6 0x233c1af836b10c2 0x246048882b08c6 0x2ddc4df8d1511b5) (w 0x211c04888790582 0x1a2a01fc8cf007e 0x172467840918b92 0x26e0f486d48133))) (q (q (w 0x62434384fd154d 0x1fb2069c34d077e 0x13ac68b403f807e 0xb4e09c815884d7) (w 0xd6606d80e90db5 0x2da20ec47916fd 0xdec1df4425839e 0x115e1788332884f)) (q (w 0x1602230c3810781 0x23f221ac57f086a 0x10c5f544638e5a 0x18d426144658986) (w 0x1b56106830288cf 0x1d4640b836f1201 0x104a3cac60f172d 0x8dc54747ed87d2)))) (q (q (q (w 0x20ae284862c901b 0x2b02423c92b0fc1 0x130a430c5390a82 0x28e243cc4bf0086) (w 0x253a447c67705ee 0xfc04e48c397d6 0x231e01f892c813b 0x25ea465c03f1271)) (q (w 0xfc4c948cf807e 0xed601f83b491b7 0x72496c03f14b1 0xfc56c401d807e) (w 0xb3601f82cc9273 0x4a00dc03f0035 0xfc4e04013807e 0x25ee01f8a36929f))) (q (q (w 0xbea4c9c03f1511 0xfc64942fb807e 0x28de01f8cd69383 0x33d252cc03f1a11) (w 0x16f4101403f807e 0x160c27d855c8b7b 0x244e489855c94df 0x312a544c4b50b3d)) (q (w 0x1302551c60b0c1e 0x15045734ab58a26 0x2dfe1448c4495b3 0xcb2602c195028d) (w 0x138a629c05500ae 0x2a8a639c05500b2 0x2fb442b4c938c6a 0xc0406b84c699af)))))) (q (q (q (q (q (w 0x228a67ec51319eb 0x34562e08d09840a 0x18b2667c2f3199d 0x24cc2074d1785e2) (w 0x348600e87529a37 0x345a691c9ed1179 0x14dc5604d178cee 0x8dc4ad4d2d8a7e)) (q (w 0x34d635e88fc92b7 0x25c443c80c9020d 0x124c274853d12b2 0x265a4acc6310ac6) (w 0x124c649499785e2 0x292606b8a489927 0x225a6a0c4931545 0x17cc4be4d438fda))) (q (q (w 0x351e2ed898a9a8b 0xf8a6a4c6350a82 0xfd4217801b003a 0x4c1134d4b87f2) (w 0x260c06b89a69a9b 0x269e313861b1256 0x20926a7c20d182d 0x354600d8013003a)) (q (w 0x13a43168465184d 0x1d9a232c53d0926 0x354e009801b003a 0x351e317853f1a8d) (w 0x2724f0c4e913c1 0x12fc240862b150a 0x131a6aac53b0b26 0x6c00f4a0b9416)))) (q (q (q (w 0x35163398d449aaf 0x4c00d83e51281 0x28de29d84e9146e 0x28dc33985f30d61) (w 0x326e17a8c9a946f 0x18b26acc49b0c59 0xbc419b4d5b999e 0x15046a84d5d8762)) (q (w 0x357e33989849aa3 0x167a65ec5e51979 0x17cc2d44d618baa 0x19ac35e86b09ac7) (w 0x236c2408ac09acb 0x1ac435b86730cea 0x1f9a6b3c6c10f5a 0x2dda54bcccf152e))) (q (q (w 0x23d445d8c1b0d3e 0x1fdc47d82c11206 0x19bc6a5469f9106 0x14f42328c270cda) (w 0x183c17f44658c5e 0x35ae1b4886a9ad3 0x35a4106881716f2 0x23b26b6c90311f6)) (q (w 0x238a6b7c6431a82 0x183c6b78d7193ce 0x1f5432188ed09da 0x18d46b84d6f8f2a) (w 0x2404481860f1ade 0x220c3fb869f1ada 0x35b62d68bca8d3f 0x1aea6b7c2c11835))))) (q (q (q (q (w 0x6ec6544d738ada 0x8e4094809c9953 0x32ec1da832f0662 0x35de038815e9aeb) (w 0xbfc01780e11761 0x358a5d8c60f0602 0x125c56083ef046e 0xfd4667862d092a)) (q (w 0x26f26bcc7ad07f2 0x177c2eb8ac10a6a 0x352a6bdc6350b3e 0x35e66bc86730cea) (w 0x182c6208b9d13f5 0x1fdc5b888fa973b 0x2e0440b4d7d9106 0x35e46b4892f040a))) (q (q (w 0x18d4307863b0806 0x1a141028a149703 0x24042018d791ad2 0x182c31d86351702) (w 0x35e630789e69703 0x18125c0cb8111c6 0x2e043fb460588d2 0xfe46ad4b818d3e)) (q (w 0x2ec46adc8e319a2 0x83440b85dd0b3e 0x19ac3178d69040a 0x19243d588a50c76) (w 0x1b2a6bfc3170d3a 0x2ec46684d818aea 0x23d42b184ed09c2 0x229431d8d7f1b02)))) (q (q (q (w 0x1f5409687f70f56 0x132c18b86490f2a 0x35fe34f869d1702 0x18b42628101199d) (w 0x238c6688d5b09d6 0x18ec3178bb10996 0x132c32487ab114a 0x1f5433583170d3a)) (q (w 0x182c51846498f2a 0x2b0424085909ab7 0xecc1da85f31196 0x189c24c899d0d62) (w 0x23d42b184ed09c2 0x35fc32489011ab6 0x1fdc3d6869f0c76 0x1e543ea8b81025a))) (q (q (w 0xcc435784e08c93 0x2f125c0c6290c4e 0x2c3af4d7f8c16 0xe0c15883be8017) (w 0x361600d87c49b07 0x220c16089d91105 0x1af447a88fb1b0f 0x35026c4c7f70d3e)) (q (w 0x214432388ed09da 0x35c43ca87d50c92 0x146c5ce4d418c1e 0x16845a84d8b8d0e) (w 0x350430d861d09ba 0x23ec365856309da 0x1e543ea869f0c76 0x24043fb864711da)))))))) (q (q (q (q (q (q (q (w 0x192442888831b12 0x36266c387f696a3 0x339a6adcd5b1201 0x17cc2fb88cb1a5a) (w 0x34b62b187ad1aca 0x23d46968d411201 0x191c4768b511afa 0x1e543ea864910a2)) (q (w 0x35c2696c63b0d3e 0x16442408ac117e6 0x17dc09588cb013a 0x187435884e10be6) (w 0x23d42b18d2d0c36 0x1a7c307863b1afa 0x23b43ca87d50f5a 0x2d4432488510c8e))) (q (q (w 0x13b46c488f48d3f 0x1f5432388ed0d3e 0x192632488510f2a 0x23ea34fcd7f1201) (w 0x4b44c746498c92 0x7640e9809c96a3 0x333c11c80371a5b 0xcf43d68331065a)) (q (w 0x18b431789009a83 0x15bc29285090d0e 0x3ec24d88e309c2 0x333c19982370fce) (w 0xe9c1e78159006e 0x23b4096860b1a82 0x1914428833d0c86 0x19243ca87d51206)))) (q (q (q (w 0x5526b8c8f50c76 0x104c255805b01ae 0x14942be460d8c1a 0x18ac2d284e70a8e) (w 0xcf431d8331065a 0x190c476812d0c92 0x1f54481864510a2 0x167a6bec8f50f2a)) (q (w 0x1c40aa80430082 0x126424d83e715e2 0x15ba6c4c62f0f5a 0x362431684e70cde) (w 0x4b419985a5046e 0x120c2cf4d898c5e 0x10c01e80410172 0x3624667807102aa))) (q (q (w 0xe9c49683cf079a 0x23ec239862f1afa 0x192419e87ad0c76 0x23d43228851025a) (w 0x35c445d84eb11c6 0x1f54481864311da 0x238a01ec6c50f2a 0x8dc3f380fb152a)) (q (w 0xdc4808ccf0666 0x13b40ee86c302b2 0x4b45a8886b007a 0x190c42888ed067a) (w 0x192431d89030c8a 0x2f7201ec7950faa 0x3ec1f243cd8c16 0xfe411188a2879f))))) (q (q (q (q (w 0x35c64c1886a8907 0xd846beca3310d5 0xf3632483cd102e 0x240447d86c111ea) (w 0xf601e86490d7e 0x2ee66678bb90fcd 0x54404e82390659 0x35c20a8c1d903a6)) (q (w 0x49c1fc83e3111e 0x18d43d68159098a 0x1f54295849309d6 0x74e3078a090f2a) (w 0x27419585f70b51 0x4a403884031aea 0x24b40a88d408657 0x35c619e87ad03b2))) (q (q (w 0x57c10680d70609 0x168c1964d898fee 0xc1607983049b1b 0xdbc3fb8b2310d5) (w 0x272591c64906c6 0xf5c35a80b10ad6 0x126c2d289f68ad7 0x333c19982370fce)) (q (w 0x23b40968d71006e 0x1914428833d0c86 0x18ec32487950faa 0x238c54688f49ae3) (w 0x21ac6b884eb09da 0x2144476833d16a2 0x192431d86450c86 0x2c8c48087950faa)))) (q (q (q (w 0x35c635c88fa96a3 0x158c47a8b231ab5 0x240c31d8cd109c2 0x214432388ed16a2) (w 0x19243ca87d5067a 0x29863398a609ab7 0x131426185051a95 0x53453085058c6a)) (q (w 0x240c01e863b1ab6 0x191c66888e316a2 0x1e543ea833d10a2 0x53632483c90c92) (w 0x2674668cd7f11e9 0x363e2b18cd09ab7 0x18ec6ad862709c2 0x191c4768b231202))) (q (q (w 0x1e543ea833d10a2 0x2d44481814d0c92 0x136c35a4d5b807a 0x339435b44db8c4e) (w 0x191c4768d5b09b6 0x1e543ea833d10a2 0xf431d8b511206 0x2c8c4808d8f0c92)) (q (w 0x23b45a88903029a 0x1f5419e88510c8e 0x19241e486490f2a 0x24042768cd0829b) (w 0x53427588e31646 0xcf4428864711da 0x5363ca87d50c92 0xb341958d89102d)))))) (q (q (q (q (q (w 0x350409281291772 0x1f543d6860f0c76 0x21441d483d70f2a 0x2d4448188ed0c8e) (w 0xcae0a6803d0c92 0x13bc47a83cd11f5 0x1f54591890111c6 0x25f2195c32b0f2a)) (q (w 0xea419886291b1a 0x172c2988688879b 0xf3409482cd102e 0x2404305863b0656) (w 0xea41eb88fb1646 0x23b43238851007a 0x1f545a88903029a 0xcae32487ad0f2a))) (q (q (w 0x57401b80b100e5 0x24bc3fb40b187ae 0x2c409582cd102e 0x1e543ea87ad0c1e) (w 0xcac324814d07ae 0x334447140b1807a 0x1f5405884eb09da 0xcac59189010f2a)) (q (w 0x4ae0e988f48163 0x2c8c480803d007e 0x240c058832b029a 0x240201fc64916a2) (w 0x240c1958b230256 0x35ea095c14d16a2 0x86c0958aa9097a 0x49c08087e706ee)))) (q (q (q (w 0xbf401f815d02be 0xcac05883a31646 0x1e543ea8b511206 0x1a7a01fc14d0c92) (w 0x16844e141279646 0x16446b384810a8a 0x49c47a85631552 0xf431d803f11c6)) (q (w 0x2c43d688db0656 0x2c8c3248b511206 0x238c5e288f4807f 0x182c01f84eb09da) (w 0x2c8c48087950faa 0x19dc6be403f8656 0x77469688f518b6 0x24045a88903007e))) (q (q (w 0x1f543d686491646 0x239a01ec03d0f2a 0x104201fc46513ce 0x306c02d82951266) (w 0x6ec0e7815716ee 0x11cc1808b1f01ae 0x27f4096860f117e 0x1e543ec863f11e2)) (q (w 0xf431e88870582 0x183c31d803e8163 0x18fc47887b513fa 0xfe01e863d11f2) (w 0x326c093c3f91375 0x321431a85a5066e 0x362a095c12d0926 0x239c18080e119d6))))) (q (q (q (q (w 0xfc4828d690256 0x182c307863b0162 0x23c446c88ad0f66 0x18f43ca87d90c7e) (w 0x23e201fc03d13fa 0xb0401f84ed13b2 0x1f6431f88f10ff6 0xf431e88870f2a)) (q (w 0x18f45bb8886807f 0xf431e87fb007a 0x18f447f803f06f2 0x29240ac403f807a) (w 0x23c401f812d067a 0x18f43ca87d90c7e 0x3562058c03d13fa 0x86c111876505ea))) (q (q (w 0x1a4c31785dd0b3e 0x4ac54689048257 0x18344ea83e91036 0x27f4096863b08e6) (w 0x1e543ec863f11e2 0x23fc01e863d11f2 0x13ac47388bf09da 0xcf44c7886f0162)) (q (w 0x27f4096863b007e 0x1e543ec863f11e2 0x18f43fd803d0c7a 0x2c7c443403f807a) (w 0x6bc47f803d0c7a 0x2c601e863d007e 0xcf4696823912f1 0x4b401f80b10257)))) (q (q (q (w 0x1f643da863f11e2 0xf44fe863d0f2a 0xfe01e863d0ff6 0x1f4c3ca8b710fa1) (w 0x2ec437640b18f2a 0x6245ab8425029b 0x5320e9c60b0c1e 0x182c307818916ae)) (q (w 0x256455187d6829b 0x18d417e803f0162 0x1e5431f87cf0926 0x1e543e087cd007a) (w 0x183c64c83008657 0x23a2195c32b0942 0xf4160863f13b2 0xf3601e863f11d6))) (q (q (w 0xf3a093c635024d 0x1ab435785051866 0x138464d862d0ce6 0x49c31a812d190a) (w 0x2dc442743cf8926 0xfc1e7884d08cb 0xcac01e86410c76 0x16c49989d289b7)) (q (w 0x2ddc60d8157052a 0x35c0d781bb039e 0x23841608301078e 0x4b431f860f1166) (w 0x237c01e86411092 0xf3619583cd09b6 0x21f441e83cf10f5 0x190431f863b079a))))))) (q (q (q (q (q (q (w 0xf36195803f007a 0xf3226dcd7f11f9 0x144c2bf43cd9af2 0x18c427085470986) (w 0x278c5f945058926 0x17546a988eb196a 0xf431f8d470bba 0xfc33586bd1232)) (q (w 0x35e446e460d879a 0x183601e863f0c1a 0x339c29f80131271 0x137c24c80591196) (w 0x19262b186bd12e2 0x339c29b853f1601 0x192402a812d1196 0x158c35885f30bee))) (q (q (w 0x18ec33586bd0c1a 0xcac01f803d0c82 0x230c3b3460d879a 0x15c11b88a307f2) (w 0x1a7e31a8d630bae 0x352c6a985df1145 0xbcc17a89228d5b 0x158424a81270c5a)) (q (w 0x1a7e31a869f0d5a 0x1a7c33986750d59 0x35a4102820d1022 0x297401f863b0806) (w 0x362a34fc03d0c7e 0x23ac18080e10da6 0x1e7c6b482110412 0x1a7c46e8899118a)))) (q (q (q (w 0xf431f860b0c1e 0x1a7e01e863f11de 0x21a2356cb7711c1 0x233445087a7029a) (w 0xed404f86ad16ee 0x1642d383790762 0x25c426f862b0c4e 0x1a7c2b1812d079e)) (q (w 0x720a6c63b007e 0x2122356c6730cea 0x5344298c9313ce 0x18341e6869f0c1e) (w 0x53601e86410656 0x158c6b285f30c91 0x124c4f3887a8c1b 0x20f42b1812d12e2))) (q (q (w 0xcac1e6814d10fa 0xfc320863f0c1e 0x2dc4475414d807a 0xf431f887d11d2) (w 0xf364f388dc8657 0x183c3e7832b09de 0x53401e863f0f2a 0xfa4499840c8657)) (q (w 0x11cc6b7859f052a 0x203c45984250bba 0x634079862f11be 0xc0431f8b1f16ee) (w 0x183c17f8205125e 0x3cc4704649807a 0x2c427583010c92 0x2c6195814d0c1e))))) (q (q (q (q (w 0x145c324c42512bd 0x1a1c3e985c30b92 0x1efc0c48b570d0a 0x18ec24986351a2e) (w 0xcac01f860b0c1e 0x1e543b587c30f92 0x1e543e887d709ee 0x2eea34fc0b1029a)) (q (w 0x10946b78c410376 0x149c4708b1f16ee 0x1e6c45986870a2e 0x237c47288c1112a) (w 0xa544e546af8c16 0x1ebc45e81d31ade 0x2ddc6bf89a11152 0xb0458f81bb039e))) (q (q (w 0x136c01e86410c7a 0x1a7c19584eb0d5e 0x11fa0e9c14d0162 0x2e74200840d1366) (w 0x1cec220851b094a 0x1a143438ceb0e4e 0xc0407082ff1762 0x1e8c47b88b709b7)) (q (w 0x1abc0e988c9113a 0x182c307869f09d6 0xcac0a6803d0c7e 0x35fc42441d38162) (w 0x1ef4426885309d6 0xf4320879503a6 0x2c6058832b029a 0x17742008cc90b3d)))) (q (q (q (w 0x814401872708e6 0xbfc4978bb11102 0x21c431f860f0c5e 0x13ac43d887f0f06) (w 0x5343ca87c110ea 0x74e01e80b10656 0x21ec0e98d7f1109 0x2c43e0887f09d6)) (q (w 0x2c6195814d0f2a 0x1af44ce835b0fa5 0x136c3eb41d38cd6 0x1f043e687c703a6) (w 0x13a43e487c30ed6 0xcac058857509da 0x1e54305860f029a 0x2c601e803f0c7e))) (q (q (w 0x183c1b7892f1021 0x536058803d0c7e 0x74e009801d1b09 0x183c1b7892f0f71) (w 0x552195c0b10f2a 0x314c696856b1412 0x18ec1d4812d067a 0x1afc3358c5b0c1e)) (q (w 0x324226dc03f0162 0x190430782ff06de 0xcac26d80b1007a 0x4b46c6414d829a) (w 0xfe461b84c68657 0xbcc18087c501ae 0x124c31a862d05ea 0x1f3c305860f0c76)))))) (q (q (q (q (q (w 0xf432087bd0c7e 0x2f143e644db8f2a 0x1f4430584db0a37 0x136e3ca814d0fae) (w 0x19d43398d4b134d 0x1e5401f86770f7e 0x1e543e8860b0a36 0x5343ca87d709b6)) (q (w 0xf3e27583ce89b7 0x13ac64280371935 0x28c4474451b825a 0x18fc0a688ef0c16) (w 0x2f1446e456b807a 0x1a1401d8a148d3f 0x35c40781550446 0x1e64470830117ba))) (q (q (w 0x35e4305860f11ca 0x4ac30f82f50a36 0x15ac0968ce91866 0x18ec1d4833d18a6) (w 0x136c0a680b1007e 0x29742758c928a37 0x214c6bf8849007a 0x190426d851b109a)) (q (w 0x1a0226dc14d007a 0x231c4f087cd1516 0x18a433b85f7150a 0x74c2b1899d0d6e) (w 0x35141d487cf0fae 0x159c6aa451b8d82 0x352c31a8c5b0d6a 0x328c6a284ef140a)))) (q (q (q (w 0xf340ee86c10752 0x146c6a2860f1aa6 0x534360863b1946 0xf431e863f09b6) (w 0x2c401f83a90f2a 0x26742768b80879b 0x146c19e83cd025a 0x1e5431d83a91946)) (q (w 0x1b0401e863f0c7a 0x534058803f09b6 0x21245f98a36879b 0x13b40ee8aa91516) (w 0x29743de88530ac6 0xf432087950c76 0x2c401f84db0d82 0x1aa058c3cd029a))) (q (q (w 0x103420984010e56 0xf362a081d2829b 0xbfa26dc0bf1951 0x3841df83c11952) (w 0x182c307830101ea 0x2c43ca87b68a37 0xf431f87f08ad7 0x151c53446af8162)) (q (w 0x12942cf857d0b82 0xbfc0a6820507d2 0x11cc18080f5084a 0x18bc1e787ef0fd2) (w 0x18fc3ca860f0c76 0x2c401f87f50cd6 0x2c43f187f3007a 0x1fba0a6c56b0d5e))))) (q (q (q (w 0xfc31d83cf0a36 0x2c43b787e50fd6 0x2c43f187f30fc2 0xec41bc86af0ad6) (w 0xf920a6c03f029a 0x4b42758c851846 0xcf419587f08a37 0x53435f83a912fa)) (q (w 0x2c401e863f0ad6 0x19043ef803f0cd6 0x1fba0a6c0b1007a 0x1edc31d83cf1afe) (w 0x1fcc058803f0f2a 0x1abc0a680b10ff2 0x2c401e86410fbe 0x24940f58ab0829b))) (q (q (w 0xefc15881890696 0x27c18080f501c2 0xec41da87e30fc2 0x1fbc3fa83790752) (w 0x18ac31384930b4e 0x13b426f897100b2 0x1edc3f8812d0ac6 0x1e54305860f0c76)) (w 0x2c401f803d0c7e 0x190405887df029a 0x3d807a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302908),(5,13540207406371123019780),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(26,382846103521140741),(27,7969822190145161576581),(30,974901),(46,22542136057861),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(57,9664798852),(58,10201669764),(59,10201727113),(67,62126769381401),(68,14942214005766452543494),(72,68727060791373),(76,68727060832333),(77,12961311711839042777250506621497425924),(78,95668115996806),(86,4169401032363879833612),(91,62126769307665),(101,105565599924349),(103,117658147291287),(105,170161456479510378529542199666225619288070),(135,24784824116133152814170131),(143,10256632915856673923090),(144,10256777031044749778962),(145,10256777044239291965458),(147,972894631594500229),(149,7121267459704650645638),(153,819742003801809042),(154,963857191877664914),(155,963870386419859607),(156,963870386419851410),(159,1512804170622910521365),(160,1771072099553774870551),(168,537324314731242956121084993670),(169,9261256434031359631513),(195,125236872338649382154235876181535344427014),(196,549474892626935839),(209,619035913110464153747476111506),(233,1053962173263577112),(240,123158188531864),(242,32439150084116),(246,10773146265066383122436),(255,7084364974254520827968),(267,46732801245209),(277,815242252062326824),(280,1324083581899038754),(281,1324087980348203042),(285,100067236470951),(286,238718271330000935),(290,499925399913136136),(295,106179065807071620372715647736749119029252),(309,64987621946023566655037574),(321,19607695129203419520865495694713159684),(331,1053944579265757355),(336,860285397108031651),(346,202684525636100104),(355,1582186420220897410657437207363590),(358,869292046472691846),(361,4381530368342877992108847482962066),(381,5071211541165355067697820354396340),(386,46732801359908),(399,34088551759894),(403,69822948237350),(406,855785096552431766),(410,8523849825),(425,38387896044061079367925786),(428,123615100264523036400721926),(429,105010944286761),(454,119686534117683002794442758),(455,572010484828954679),(462,2555776748051376657561661292544006),(486,76473192162267170082062360),(492,89070240825411),(497,887298196832829572),(498,109412279795844),(499,950348591616016516),(503,619044377583409274917980520580),(504,1459208065542299652),(505,1459212463857246212),(509,116561924366468),(511,21878079559),(512,21878194247),(513,1753287),(514,35666890761363059643064389),(525,14942340130748496445506),(526,62128917282833),(527,923326993851793540),(530,62128917061649),(531,35738087776304),(532,986377388634980484),(533,1058434982672908420),(535,128657491853447),(538,53332622811168),(551,9003078578194030895252),(552,134154177249421),(555,9076640358562769715350),(560,69823350923296),(561,130300450308140),(562,819708462857895977),(563,990910679573217428),(570,436899746289295377),(573,12396644407632368042000),(574,508942496181854240),(575,12396716473473078755344),(577,129756667682949),(578,14027423888),(591,981902380739747986),(598,144295842330118957532808900163662967341062),(608,990910679573102740),(612,382835107532316680),(621,91300099497732746570352261232207139469689956929159172),(623,999917878962077846),(626,1134975278569955337),(642,5132058761513128342844769420714016),(652,69825498669088),(653,4949440321890948652714245124989074),(655,1024091),(656,1787970838340345860),(682,8032096675049588280127517135863814),(684,12913153249393756520478),(685,12913288357932669026334),(686,12913288357382577635358),(694,1008928926708973726),(695,1144037465621479582),(696,1144037465621446814),(697,1144036915530088606),(714,1837537924649664558),(715,222108463161378),(728,4501537039771236974642),(732,8744815141316914987162),(734,9261323968782303264931),(744,277331515939624790701357154348),(745,247724370804678691),(758,4686022498755132506159),(759,1648379043718709294),(760,1648386740300103726),(764,139654017663150),(765,172882219992894570350111999319061985173510),(770,1076475217490837552),(774,5172640920948294274554240267657366),(804,153825244086824919958902382432858543472646),(820,50033483800596),(832,8117522257818525302825),(841,139105066270805),(847,7896161295396355448918),(852,69826371108926),(853,46733808017428),(854,140204578537635),(859,1153061708313116862),(860,68727060791341),(868,10883876259756947587076),(870,163421384845592134983488684036),(871,14352044320389790793794),(872,14499438098204019703812),(873,14647012050793696116740),(874,238718271061565460),(875,14794766178158820032578),(876,14610172612439680614406),(877,15089733908562725355524),(878,2150158270771006118235230364327970),(881,3252489),(882,3350793),(884,3219725),(885,14351918195407746891782),(886,14462598659850004201478),(887,46734747738132),(888,14794640053176776130566),(889,224307486416930),(890,15089787958356128956422),(891,3219733),(893,3252503),(895,3219739),(898,864793387331919892),(899,3219749),(900,3252517),(902,3252519),(904,3219755),(906,33854018603825024037568558),(910,89070240825351),(912,3219781),(913,3252549),(916,3252551),(918,139104126631980),(919,1067472971340554304),(920,216197523877076997),(921,425883413369146834369548369936),(922,218260172464162),(923,15053020595190753755202),(928,3187039),(929,184665178586120197),(932,89070240825423),(933,1053962173800874068),(934,7584186447),(935,14499618272979467206722),(936,106111194562604),(937,89070240825416),(938,774708206148550700),(939,4686022498755333808183),(942,1582186424452580546205703156662278),(945,89070240825384),(946,1144003375592931454),(947,963859390498111574),(948,810737003167514676),(960,837765198806908986),(964,864780198695960640),(966,1139532766214004890),(972,954852191243370580),(974,819744202422255670),(994,729666712316706840),(997,8389492813),(1011,89070240825464),(1014,108307264643080),(1027,1134996176338190460),(1030,8670793971243444109475),(1042,1008895386771816544),(1045,9076897085184422854834),(1056,423386199433338905),(1059,102258138480660),(1069,837758600931737658),(1072,1139539363417989240),(1081,4949452701291341407418559786696836),(1084,9003002018649834406021),(1093,66498779234051551420006532),(1095,1148552059492458659),(1096,508942496181854233),(1097,531458844581601302),(1099,990909029164671124),(1101,1130522268021661844),(1103,1783494179163848770),(1105,129756667871396),(1107,14647012061241271173124),(1109,986391134744920196),(1111,1148520721598988442),(1127,74355727132375418508853392),(1129,8389533773),(1131,68726725189652),(1155,62126769553453),(1156,508942495980642349),(1157,53332421566496),(1158,62128917159968),(1159,423386197889835030),(1160,436896996973273119),(1161,7099155350883293563325179190558745),(1162,11252865191024542220294),(1163,8389492795),(1164,9445872513899808170197),(1165,2150158270771006118228631549427716),(1166,864796144299327633),(1167,16980598910),(1168,3691421716),(1170,3959857188),(1171,9224480056518225838227),(1172,53330676531225),(1173,3959857172),(1174,869299743725060230),(1175,29140413947945),(1176,68725987065888),(1177,387348603703902224),(1178,193140408490553001469529890820),(1179,382846104863318041),(1181,8389607509),(1182,9003002018649833939091),(1183,15905824890),(1184,9076798002144061595846),(1185,50583374045204),(1186,4362469401),(1187,35737148137497),(1188,572010485164728352),(1189,100065961246871),(1190,1126034061691338930),(1191,7121267469050499432582),(1192,9335160520959879241906),(1193,53332622876737),(1194,2147688455),(1195,9076770979996407218326),(1197,609131183648982553635614556306),(1198,12950091770787864870978),(1199,2150158270771006118235229424582662),(1200,4686022498754260066359),(1201,128657491853424),(1202,833265447134036008),(1203,1157564200911634496),(1204,7859114700806403817619),(1205,954858789118541908),(1206,7859128224799693914259),(1207,53332018757652),(1209,47834460618772),(1210,68010047216041584393093256),(1211,9003002020299303198868),(1213,5152341173534668555019712390946966),(1215,30240126828564),(1216,68725986992148),(1217,8389361723),(1218,1126035161068748978),(1219,544987237797502998),(1220,1153061709319864540),(1221,9445881522748867313884),(1222,9445872513900344090717),(1223,9076667381809868628118),(1224,563003285440167968),(1225,532372554352735999789439778950),(1226,62126769414176),(1227,9408947465916891193494),(1228,572024229395619902),(1229,9371810715761507786807),(1230,9445881521098324631742),(1231,9408979025751650787518),(1232,7583948848),(1233,9408708773487305965718),(1234,3286111874179291240596150509764612),(1235,9261224899483353440309),(1236,68725651185700),(1237,100059115266068),(1238,69822948237334),(1239,69825297104947),(1240,571991241496346666),(1241,40136872591377),(1242,531476438915391510),(1243,8523849836),(1244,1744450650320982405170890815881220),(1246,9003002020299303198916),(1247,69823350890544),(1248,8634058123377103798421),(1250,1139531116543770772),(1251,9003002018649834406093),(1252,2555863408085367002833756348465158),(1253,2555776747748960717202868393869318),(1254,64874877435911),(1255,68727060521005),(1256,74356870835014338048475289),(1257,508960089106333704),(1258,32439150157865),(1259,135255903486023),(1260,6510092336),(1261,328785314464317460),(1262,531457195314110505),(1263,1098995420825493667),(1266,134156256845861),(1267,5704687666),(1268,382851052867067929),(1269,328785314934104084),(1270,436889299586457625),(1271,9076626847213795401767),(1272,7932955736791659724953),(1273,436884899660742676),(1274,75319768064036),(1275,7969961829224420925593),(1276,4362584089),(1277,14610298737421724516418),(1279,508960090381426720),(1280,9076626847213796114495),(1281,436895897998401561),(1283,35737148137504),(1284,9999654962),(1285,73752592523266994364440629),(1286,53332488618009),(1287,391847256133091353),(1288,50583239565332),(1289,414377898519330836),(1291,508960089106317320),(1292,4169401049958951755801),(1293,1582191373794443236556237485244420),(1294,3691421732),(1295,67626139820052),(1296,8389484589),(1297,9002984002600916377748),(1298,65289853400927223948673158),(1299,436889300727308305),(1300,140203572158634),(1301,531454996156563478),(1302,5071181814282179479670321510105242),(1303,9076653868811560337447),(1304,8389607521),(1305,8389402683),(1306,6174711861),(1308,1148555360309231794),(1309,391843405828882440),(1310,14351864145614343290884),(1311,572025880072405054),(1312,531478088451285062),(1313,68725651185684),(1314,9076798002144061571095),(1315,8523849820),(1317,68725651185709),(1318,508966138030923824),(1319,531472590490353686),(1320,139104127500400),(1321,68725651447876),(1322,68725651120168),(1323,30240126902313),(1324,130306759041187),(1325,50583374045252),(1327,508967237542289425),(1328,1153061708850094270),(1329,135253218680871),(1330,572019279445549097),(1331,7969885235041178214486),(1333,122602056810576),(1334,14831755317),(1335,866596112242180292797012377630),(1336,2576128491667288936085706539925510),(1337,999917878962176150),(1338,1153061709118423230),(1339,5704704053),(1340,14832083003),(1341,414377898519330841),(1342,46732801359897),(1343,46733204037657),(1344,69827377856604),(1345,8191327264457341984921),(1346,855784546460819582),(1347,855785096552530070),(1348,9003074078992651411620),(1351,8670771450496058425507),(1352,32040186972370535933067268),(1353,8389304373),(1354,8389304379),(1355,609131486101802892525762019448),(1356,4612122914324044087316),(1357,531458844581601318),(1358,563017030879158357),(1359,67078128689202),(1360,14647012061240600199174),(1362,1744450644276205706123557501714436),(1363,20771479569277307081933198623699615750),(1365,8389304340),(1366,554626153516774707917492453380),(1367,1130524467246309524),(1368,13904122818233013486354436),(1369,100063477383175),(1370,972894630654935133),(1371,97318457409695),(1372,247722721268752392),(1373,106179065725941981353646033718396168765444),(1374,508966136889843753),(1375,1582191373794258791633498526580740),(1376,128657491853432),(1377,4169401049959085973529),(1378,1053962173263855674),(1379,35738087776281),(1380,6510207008),(1381,2576059158259343650326785458044932),(1382,35738289020969),(1383,130299711848496),(1384,1053962173263740972),(1385,122514613606123305572604533166443140792324),(1386,2150098839976533167854894152990724),(1387,2251510887994791519974630409420804),(1388,76473192162267170082390080),(1389,2292174757820739162940200003551238),(1390,508949093990039560),(1391,9297974263098257735804),(1392,277332120402480537225142599686),(1393,139099831730228),(1394,292766415063457833),(1395,1053962173263904832),(1396,1053962173263806516),(1397,328789163828871193),(1398,436871705521192977),(1399,14647012061241271418886),(1400,139104127500408),(1401,114906549289008),(1402,23576710133412747406344198),(1403,172882219932017626141809767078320173989894),(1404,131399223705648),(1405,1157565308946219104),(1406,572010484828979259),(1407,53332018872345),(1408,1053962173263822902),(1409,4990076932854822215647017906151432),(1410,572010484829003835),(1411,1139541012483833908),(1412,2271892346101135253292025345753104),(1413,119688341966159519812812806),(1414,6174711875),(1415,2693463351933144473625),(1416,1677885447),(1417,9076653868811559428119),(1418,382835108404863001),(1419,549471593488007187),(1420,69823350923289),(1421,819754649997312054),(1422,117656267980919),(1423,62126769381408),(1424,6510313551),(1426,572022027821768727),(1427,53332421550100),(1428,563017031214661709),(1429,69823350923312),(1430,53330676416537),(1431,508960088569225241),(1432,128657491853352),(1433,5704802324),(1434,22541666254865),(1435,572022031445876783),(1436,1139548708125802560),(1437,572022030372134943),(1438,69827176611919),(1439,88858040206233278605443080),(1440,572024230804463647),(1441,1157564200911765600),(1442,14124629661441085538430061719322673156),(1443,25692736069540179337207812),(1444,1058448727910678691),(1445,688333048816540419273290604562),(1446,141304291393633),(1447,141300130111585),(1449,4686004451915929427988),(1450,105784551419031454325391380),(1451,35738087710761),(1452,193138595802885435365712404486),(1453,1157564200911495232),(1454,1008905833407053868),(1455,802219301670051118574847000580),(1456,391847256132993049),(1457,292756517445337105),(1458,819722210310119483),(1459,819754096349077556),(1460,328785315336847385),(1461,571992890763747369),(1462,1135035763589218428),(1463,26391030841349),(1464,62128917061673),(1465,684600474036674584),(1466,864785694038827049),(1467,62126769553449),(1468,572019279445581865),(1469,6510092350),(1470,1139510221728120856),(1471,106179065888221067641339624942728562917380),(1473,283744370790965268),(1474,1139512972453347386),(1475,118479416146543790589607942),(1476,139101375668388),(1477,35738288906265),(1478,5704736821),(1479,1765480330611736622),(1480,62126769414169),(1481,4353697344013394501654),(1482,1004372544080232510),(1483,3557179417),(1484,4989943235028162873250335076589576),(1485,26391030816776),(1487,4686022498755535527998),(1488,980472087565787576298069237766),(1489,508936997617082376),(1490,436879402505281544),(1491,8389304345),(1492,35737349333009),(1493,35736879570961),(1494,554629177676250378731163729936),(1495,1099008064605298861),(1497,12961311729172319095035640455412973574),(1498,1004372544281559102),(1499,46733807747091),(1500,74355948497810650423132280),(1502,69823350825001),(1503,572025879401341013),(1504,69827377766485),(1505,23576045938032255156076560),(1506,68727664812117),(1507,328785314866995220),(1508,531457195313979417),(1509,33854018603825024037568561),(1510,110621361583210181670862894),(1511,61026049794084),(1512,8523849813),(1513,53332488216599),(1514,9224480056518225862803),(1515,4612194978517299175441),(1516,99517815881848),(1517,6678496064539347533868),(1518,68727664943149),(1519,8389353557),(1520,21103786585557416757035583448711299078),(1521,572024230268117079),(1522,77078097811945552831226054),(1523,423386197889835033),(1524,14499438109751106387972),(1525,887309743919513732),(1526,3959857177),(1527,9076622342513851834518),(1528,572022031244574771),(1530,819743653069250706),(1531,4169459596754308956169),(1532,128654404575399),(1533,53330676531231),(1534,53330676473887),(1535,619035913110464153747476168850),(1536,1135009372893569078),(1537,1058441031262027910),(1538,283744370790965256),(1539,9335106465120168394810),(1540,9335160520961557151922),(1541,9003002018649834152084),(1542,972895731105652759),(1543,4169292959168036372505),(1544,53327991848980),(1545,508960090381426753),(1546,18112881600841156542584293692463513606),(1547,4169292948172920094745),(1548,572017632325853267),(1549,508967237542551600),(1550,11990680904179520684036),(1551,1582191373794258791636246970105860),(1552,76473561088140345507201172),(1554,2576170576490284032236265043787782),(1555,9003002018649968648388),(1556,531476438915391558),(1557,238717171549937672),(1558,140204578537530),(1559,9002984002601856040981),(1560,508960090515644448),(1562,837760250198573100),(1564,9003002018649834405909),(1565,10256632915856673923093),(1566,68725987065881),(1567,2576145827663652890332513010057222),(1568,8389533803),(1569,21103644591356310488466182758950109190),(1570,12961311729172318836749695477174288388),(1571,4990002658265853808806547877462162),(1572,14647012061240264695814),(1573,604180029024783564175887999026),(1574,2150175607069896720337866078683142),(1575,6789090952341407989793),(1576,53330676359185),(1577,104465954168967),(1578,17614238560734473457059873699916021766),(1579,4353724369459785146409),(1580,119688268377364150849486914),(1582,8389402715),(1583,563003286044188704),(1584,99517815881786),(1585,572010484829044798),(1586,118781573940590636859768898),(1587,391847256133115929),(1588,53332622319625),(1589,1459212463857246217),(1590,3557179411),(1591,9408839395470833500358),(1592,9408852906269715611846),(1593,1108004270019068039),(1594,119687235224564391571881990),(1595,4381530368342877960579801465110664),(1596,20936923117559486195339417478492135430),(1597,6510256181),(1598,68725651185689),(1599,69825498669136),(1600,8389492787),(1601,68725986730009),(1602,968391031162069145),(1603,508960090515800137),(1604,563009333223923732),(1605,604169751974581130313514287252),(1606,50583374045237),(1607,819684822552518693),(1610,9224371956933029175443),(1611,4686022500403527557175),(1612,116558433525781),(1613,109413689352324),(1614,68725315903508),(1615,65288783381669163635441796),(1616,1107986675685154966),(1617,9445881518899301408958),(1618,328791912003870725),(1619,69827377897517),(1621,9335106463470296932410),(1622,4686022498754461417503),(1623,544758907139085341769740632196),(1624,864791745782644800),(1625,7822284272946888998961),(1627,9003002016999425630355),(1628,563012082338439193),(1629,1107986675685277831),(1630,9445881518896750977135),(1631,572025880072536158),(1632,116561924366485),(1633,9076626847213796245663),(1634,9445872506202085826686),(1635,436900845800652817),(1637,76473192162267170082291764),(1638,9076667381809868628134),(1639,100617327509624),(1641,14027366544),(1642,7969822186296669536388),(1643,864793387331919897),(1644,106179065928785886849085737194586005217286),(1645,118779396986073316868636678),(1646,508960089106333764),(1647,35738087776288),(1648,436896996301938708),(1649,980477830443131674390876635142),(1652,74356059205296692592320662),(1653,119988322805682997972582406),(1654,42208100642531449852036821725117202564),(1655,42207978814358774201044346730204922019),(1656,68726725288013),(1657,1744480360882367976155257424183302),(1658,73752592523266994364391474),(1659,184665178586136593),(1660,436871705521209361),(1661,572024230804963375),(1662,73752334255331460054949938),(1663,990909028023566469),(1664,163424407381511107640194809860),(1665,38387748713332559537995867),(1666,53332622934041),(1667,9335106465120168362038),(1668,129756667871269),(1669,572025878663061566),(1670,123151745294385),(1671,98960409002033),(1672,7010587004608913285269),(1673,8154415749262129758261),(1674,117111142588453),(1675,9408947497254717448375),(1676,144294678971646624732516993322805295824902),(1677,25994598652619354292748296),(1678,1012664271464551554390421651462),(1679,436884901003075609),(1680,8634058123374821933128),(1681,9297717512833279008793),(1682,3579051192005664382998),(1683,53330676506679),(1684,29140078370836),(1685,9002835366218879410324),(1686,869290396399902854),(1687,572010484829167681),(1688,14832099453),(1689,17614096554156082120614530692296097798),(1690,1157565307067269232),(1691,950324398870159382),(1692,4686004472810408943638),(1693,46732801359891),(1694,68726725189657),(1695,53332622835729),(1697,66498779198005707406909448),(1698,1153061708111552695),(1699,1153061709319774413),(1700,1153061709319676109),(1701,128657491927237),(1702,70730204146705235658973346),(1703,4169292952571235082265),(1704,76473192175779618567659616),(1707,8634058123375895674992),(1708,9224480056517957402771),(1710,9408947465916823945366),(1711,9408947492307116638386),(1712,1139544861915512996),(1713,1148553160681898150),(1714,9408979023553500029150),(1717,139099831730234),(1718,33854018617335822919680049),(1719,4169459609948582846505),(1720,68727530553389),(1721,5172633493308538213648956292317342),(1722,77078097627279823683657872),(1723,65288783381669163501232261),(1728,141304157175905),(1729,62126769496111),(1731,864757106736898089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfba01fcb1d1205 0x25a2058c0fd020a 0x87c1dc8ced034a 0x644ad414d86ca) (w 0xb641c0834c8657 0xebc19b43b58cca 0xbfa1d7c6530472 0x12c431643cf840a)) (q (w 0x15ae582886a8963 0x2dea2d3c1c7140d 0x1abe435860f8702 0x1aba395c8a705fd) (w 0x24042d3881706d2 0x220c48187f7066a 0x1c5435146af91ea 0x34bc3f7479599f6))) (q (q (w 0x8dc5f748c38fe2 0x3e407f814f104a 0x27fc47d48c78ca6 0x3e407f87e69197) (w 0x55401c807291b7 0x15aa481c08d033e 0xcd4480456b86ce 0x32ec11b83ee9247)) (q (w 0x194c17884570ce2 0x24e63298ca088af 0x139a4acc92b10b5 0x2c14417495b8ade) (w 0x2044582880092d3 0x23bc582886c92e3 0x25f658f881492f3 0x18c425849bb838e)))) (q (q (q (w 0x270e58f88fe8963 0x27fc41949e1838e 0x278e41381c70a4a 0x24ac4ec837f19b1) (w 0x21bc5bd892516ae 0x26ee2d389ba93fb 0x1fd2502caef05fd 0x1f6c0e383c70576)) (q (w 0x28561b489bb9376 0xf1c3f082c110d1 0x1fea51bc1c708c2 0x1ecc45688d913fa) (w 0x207a4feca15146e 0x1ff41e083690702 0x1f740e389d90566 0x23f24fec9fd1072))) (q (q (w 0x285619a81c7163e 0x285451bc3350ff1 0xab451989ca9493 0x27641e0819908ea) (w 0x24140e389310a56 0x1ecc46c87fb117e 0x11d618b89fd1492 0x1340288a4f0f3d)) (q (w 0xf746318898917f 0x292622d8af493fb 0x30ec08f80c50601 0x29761c58bfa818b) (w 0x149c2d686490e29 0xda440946498a2e 0x24ac47b820d10ce 0x28d40798531060e))))) (q (q (q (q (w 0xb746364a698fe6 0x2a366758a049517 0x2a8e0d981c30db1 0xf04554c2bf1615) (w 0x2a2c5468aa3078e 0x1e8c3f98aef977a 0x23e457ac8c9113a 0x220223ac4751062)) (q (w 0x27fc4404b1d966e 0x134c37c8c3a9647 0x184c308830119b6 0x7146634b519516) (w 0x2d4467d86d89703 0x18b25ceca8b151a 0x26640ca84d3090e 0x27ec17886710cc2))) (q (q (w 0x2cec28c843510ae 0x15345c08b9d036a 0x13ac318887d10ea 0x22145468c7b10f6) (w 0x1f8c43f83351516 0x21dc4388783110e 0xc5c09d84751042 0x149464644758ca6)) (q (w 0x2ec65b58866973b 0x1a7e32c8d0b0d3d 0xc525ddc2250f11 0xde45bd49039206) (w 0xba40968bf38662 0x240c1dc4c238676 0xba4198863306ce 0x2f4447b4c338676)))) (q (q (q (w 0x231c46f8c33186f 0x2fbc11c84eb1846 0x308e3298475025a 0xde46118b7b11f1) (w 0xba4329812d0662 0x1f82611c4750676 0x2fca62dc7f1160a 0x318e19d82e90ca6)) (q (w 0x25c40e38a0718b5 0x239262dc37106ce 0x31b619a88ef1a72 0xd9419a85a71031) (w 0x323419a8978991b 0x308c23a8c5b146e 0x32361bc83c098b7 0x71c1b88a071035))) (q (q (w 0xab432d8c149923 0x1a2c2c1854f057e 0x14ac49883c70d0e 0x1ecc4858c91120a) (w 0x23c40e388d9115a 0x308c23a8c5b0ff6 0xd9c5d8881291e3 0xacc4094c1586e2)) (q (w 0x8a411c8243029a 0x32ec5f783311272 0x18e418a82050ca6 0x1bd20a6c2e90676) (w 0x281c39b81b30386 0x2092611c51f1442 0x308c4098219043e 0x18e418a814d024a)))))) (q (q (q (q (q (w 0x2ef4220853111be 0x23dc32c86850d0e 0x232419d82e9182a 0x11d446387a3113a) (w 0x53647887f311f2 0x231e07c80ff0f11 0x2fbc49c82391866 0x23c619d8653025a)) (q (w 0xde41b38afd10ad 0xcec17486530662 0x107c02284c69867 0xcbc57382370a82) (w 0x26640b583790f1a 0x121c30883671812 0x134c2b8831510f6 0x494094814f130e))) (q (q (w 0x21f42a68c33021a 0xba465d863311e2 0x221c23a833b0ca6 0x11d6357814d10fe) (w 0x11d42b8c3351109 0x5360a6887f110e 0x218a23ac21d1775 0x2dec1c0881f18f6)) (q (w 0x23c61608be08d5f 0xf1421a82ad0e29 0x20bc63d88dc9777 0x13402884d697c3) (w 0xf045468aa898b7 0x22640e38a8b13b2 0x2aa6417879f118a 0xf7c44c854d09a1)))) (q (q (q (w 0x31a41254c9387ba 0x32a6235857c9943 0x20922bbc5770781 0x313a65ac225043a) (w 0xf9c4394c4f81ae 0x31606284d290e7 0xd3423084db077d 0xbc16c83810cca)) (q (w 0x297467d864889b7 0x331e10986d28c93 0x27da664c0ff0629 0x1b62668c62b1936) (w 0x2f044424cd9857e 0x339e055858099cb 0x33b633886310c59 0x134c4fd852917a5))) (q (q (w 0x1844330866316a2 0x15342694b518a9a 0x56405788ce9a73 0x4b46a0c15b015f) (w 0x281c4084d538caa 0x23ba6aac1c706e2 0x2a2c5464d5b866a 0x124c2898466951b)) (q (w 0x1e6c44a8aee88cf 0x124c6764d679182 0x2bba6b4c65305e2 0x35a4462879f1132) (w 0x20b26bccc7b1ace 0x194c09689e30a0a 0x14160e38d79105e 0x281c6bdc3690ff9))))) (q (q (q (q (w 0x316c6498ac915de 0x285428284cb0a9a 0x2062282c1c7029a 0x24c45038d7d86ca) (w 0xd9c0e38d5b0a9a 0x1414178833b1aa6 0x136c4924505829a 0x25a440f44db9256)) (q (w 0x207c54686d892d3 0xafc42f877f10b2 0xf1c52e8bbd0702 0x35fe28281c716f6) (w 0xdc40e38a0712e1 0x1a7c1c0886292e3 0x32ec10e88728d3f 0x130c0228623092e))) (q (q (w 0x1a7c31c84c1062a 0xba45e08a470a26 0xcec6a9897112f2 0x14140a68d7f05d2) (w 0x31ec6b487ee8a0b 0x119c3f7469f8fba 0x1a7c3fc8bc1148e 0x1fac0a684db0fc2)) (q (w 0x14143ee876f0fca 0x136e28288c308cf 0x130c37e84870189 0x2ac28983890de2) (w 0x15fc52e83c1078e 0x136c31881c70b02 0x1fac0a683170276 0x119c3f8854d0ede)))) (q (q (q (w 0x32fa062c5050fba 0x19644db8a470c92 0x1fc42a680c50ff2 0x1dbc3f287eb08ce) (w 0x183c3f040c58a0a 0x314233ca3706ce 0x132c6bc40c58a0a 0x35e441644db93c6)) (q (w 0x136e35784cb09b6 0x14165bd83791a21 0x3ec4ab8cd107ca 0x195409684db0202) (w 0x2f8226dc0c5029a 0x359c416460f9a5e 0x2bba307c4db0c1e 0x316c64981c71592))) (q (q (w 0x3442324cd790a9a 0x14143b4469f991a 0x40407d864905e2 0x141626d80c50c1e) (w 0x217c3bf885915dd 0x31406b89691256 0x136e50a850509b6 0x3554316854d1a6d)) (q (w 0x194c22b810d025a 0x19c4319833b05d2 0x25ec49c83e488af 0x218a282c653025a) (w 0x1534582810d136a 0xcec2828d5518c6 0x4345f9445788ae 0x115c329850518da))))))) (q (q (q (q (q (q (w 0xcec07c80ff0206 0x3140a684db05d2 0x115c63d87dc88af 0x71c179869e89b7) (w 0x1fbc08080fb0ec6 0x136e22b80c509b6 0x3fc08185051185 0x115c26d833b01f2)) (q (w 0x205a062c14d018a 0x236a22bc92b1ad6 0xba40968d531272 0x31ec41044db8676) (w 0x31a41244505818a 0x192607987048c1f 0x1416062850510f5 0xe6c34fc19509a5))) (q (q (w 0x1c6430b89af19f6 0x1534546892f16a2 0x1abe1b488028737 0x4ec6b4887d0736) (w 0x1e0c4388877062e 0x104a1cdc571068e 0x2c7423986d900ce 0x167c43a83e91102)) (q (w 0x2a3417f82050bba 0x1e0c43888770c62 0x27544018b3b05b2 0x93410146fd90ae) (w 0xe6c37e85708e33 0x3143f188210a0a 0x3e407f83e48737 0x4b46a9897b1272)))) (q (q (q (w 0x141619d82e90ca6 0x1534269810d1865 0x2b6237ecce50912 0x302426188c38a72) (w 0x25a424b847492d3 0xcec08183150ca6 0x1bf443d863905d2 0xe6c282887d0ae2)) (q (w 0xc1a062c14d018a 0x2bd4418439b81ae 0x30da23ac0c510fe 0x1fca37ec8df182a) (w 0x8644124969982a 0x308c24b80451026 0x144c29984c30982 0x22744648bbd148e))) (q (q (w 0x40c31c83150f46 0xcec37e896911ee 0x1fcc43f847505d2 0x1342062c14d018a) (w 0x14c0ad414d890e 0x3e4092815a88eb 0x25a65ab8bb28dfb 0x1fec44389e111f1)) (q (w 0x319437640c5818a 0xe1c1c0883a92e3 0x8ae112822a92f3 0x25ee4248bc110a5) (w 0x2b824f0c22f0e29 0x1aa43308ab308be 0x307a4f1cc97135e 0x285619083230236))))) (q (q (q (q (w 0x254251bc0a719cd 0x2f4c090495185d6 0x2b86497880295b3 0x2f6257ac659192d) (w 0xe1c62b4b1d844a 0x278c0e78bba96a3 0x2402478c8f1045e 0xb042134bb39a16)) (q (w 0x198c4788320977b 0x26bc35488d50cc2 0x316c4888d0b1332 0x23c62a6838713fa) (w 0x153457a4bb39766 0x1f7c3fb87f10ff2 0xc0401883f295eb 0x281c1b887fe97c3))) (q (q (w 0x21240e38c7b103a 0x13c18f4bf3818a 0xe1c5bd4c09809a 0x25ea5f9cbf3182b) (w 0x3145f98b7b070e 0x2fce0dd8d1c92f7 0x71c3ef83870781 0x25ee062897b1867)) (q (w 0x2c8a631cc7b10f5 0x2c8e43d88750a4a 0x198c190846b13c1 0x1aa42be8c870cc2) (w 0x30fa235c6a7135e 0x2dd460d86090b9a 0xdc43c188711006 0x21d4235854b1102)))) (q (q (q (w 0x15e443880c5107a 0x2c8c0e281b508d6 0x21c443a8c631042 0x31443d8525107a) (w 0x31ec1b388208af3 0x15e41c8885710f6 0x21ec67280c5107a 0x20c22bcc97b0fc6)) (q (w 0x2b344098aef06e2 0x1e8c44e88c9070e 0x21fc062884d12f7 0xafc0e183c493c3) (w 0x2f444f088f69647 0x27862bc87f311be 0x24c440e836710a5 0x1534582883b15de))) (q (q (w 0x1dec41f88451096 0x2eec3544c63838e 0x325c33086631777 0x2d4441a882308fa) (w 0x2aa42a68387038e 0x71c23e88ea9553 0x27f45dd4b51870e 0x11f464b86610cc6)) (q (w 0x2d442b5854d070e 0x13ac6318aa9038e 0x356a2b5c0c513c2 0x318c1c3856b1766) (w 0x15ae06289e109d6 0x2e0421a82871849 0x184c1908911078a 0x15341c381c7192e)))))) (q (q (q (q (q (w 0x1f7c3fb87f10fd2 0x15ac3f587e50ede 0x15ae4f084eb018a 0xc8414985291849) (w 0x26bc354846b023a 0x15345c0890f1332 0x1e0c4388a8c93fb 0x20841b385709553)) (q (w 0xe5c42b86d91552 0x2e044fe83910732 0x1f8c43e88750a9a 0x21dc4388783107a) (w 0x278427580c50ad6 0x1841f68adc8ad7 0x285414989e3175a 0x47433086630642))) (q (q (w 0x243c35389af0d52 0x21341c3889d1192 0x278e29c8d5087db 0x2f2a4bdc97b10fd) (w 0xefc22085ad0582 0x19644db86a5148e 0xfb42a9897b11ee 0x23a445b83871646)) (q (w 0x21343f9887f11ea 0x2784275856b113a 0x298c19043ed818a 0x9245b7806c8aa7) (w 0x18ac52283228ad7 0x8943f3497b85aa 0x18944bd49e1843a 0x29161b3897892f7)))) (q (q (q (w 0x298e07c80ff0ec5 0x249a554cbf10641 0x2114577492785f2 0x31460a877b107e) (w 0x2c8e60686a695bb 0x2b760628add1865 0x214a5a8cd310985 0x35c4904bb3866a)) (q (w 0x291c2bb8c969777 0x26122bbc659070e 0x341c3368bcb8ca2 0x40c09384c31636) (w 0x30543188493103a 0x15e41f68add018a 0x22f44ff88fc97e3 0x40c31c84c30a26))) (q (q (w 0x124c0e38335106e 0x2fc42bc8add07da 0x2c141b3883a97e3 0x2b74062884b103a) (w 0x1bd256ecc1517e2 0x17bc38a876108e2 0x15dc477447195b6 0x342a2bbcbb311e2)) (q (w 0x214448088ed070e 0x2fc456e8af50aee 0xbdc6764577818a 0x22a432c8a9e8e2b) (w 0x2b76115831491e3 0x1b4444986f915b1 0xc0450e802f0412 0x130c28982d71516))))) (q (q (q (q (w 0x132c318878310e2 0xb5c09d8a090926 0x1aba504c0c5107a 0xe4442b8a1d041a) (w 0x1f8c41e83ed1412 0x1abe2bc80c50aee 0x11ac2a3897b1795 0x20f4249887110ea)) (q (w 0x2b9c3368513018a 0x40c26185390a82 0x215a235c6310926 0x11ac4bdc39106ce) (w 0x20f41f686af1042 0x15e42bb87e3018a 0x11c469f8a4888d7 0x198c08e822f09a2))) (q (q (w 0x1aa44fe86110cc2 0x15344cc890f1536 0x215c1b48ae08d5f 0x21dc16b86af0722) (w 0x1f8c41e878310e2 0x15dc235887d018a 0x1aa41fe85528d5f 0x188c24384d1135e)) (q (w 0x8bc238857c8aa7 0x198433183210a26 0x26bc35484c3023a 0x21dc2a9890f1332) (w 0x154e2a6878310e2 0x154a4fec59d0989 0x1abc410810312f6 0xfb4318846b10fa)))) (q (q (q (w 0x15dc3f1883d0af2 0xfb62bb8571018a 0x26fa235c54d190d 0x21fc062884d1a1a) (w 0x172c47943ed87da 0x15c60708bb68aa7 0x104a2bbc1e90461 0x9d4040457980d6)) (q (w 0x6040c180ef0872 0x1bac38086e702d2 0x31d40558a050de2 0x125461041838b06) (w 0x3e418a42758c62 0xda4437443985de 0x24bc40d8c5706f6 0x221c062885505ae))) (q (q (w 0x3362357c3ed0ff6 0x26a373c3c7151a 0xf0454d80a7050e 0xae41e3409b877e) (w 0x1b4437681cf0e03 0x19c60f497b8416 0x1abc64888389413 0x1fec1f6888711f2)) (q (w 0x172447f46af87da 0x1bb432d865d0e9e 0x2ff41c186870d16 0x22b43d98c5118ae) (w 0x23e256cc8f911b2 0x26a56ccad90a56 0x26e0178893017a 0x2ff45108d1918a9)))))))) (q (q (q (q (q (q (q (w 0x241456c87fa95c3 0x221c06288550d5e 0xaac5704ad987da 0xd9440d85cf18aa) (w 0x197c32d865d10de 0x22b43d986870d16 0x31442a88f911b2 0x1abc4828ad91072)) (q (w 0x241429583ed110e 0x3161f688f90d5e 0x1daa357c209168d 0x2b66026879b1a4a) (w 0xf6c44a89e90f85 0x152c3534ae187be 0x2d2c0a34af58cc6 0x1b440518a370df2))) (q (q (w 0xb6c16e80e91616 0x73417f83071892 0x9c6224b05870e 0x52416d8b478146) (w 0xe2458280e50602 0x23040e68929078e 0x2b8452e8c7b0f9a 0x2c2a52ec0c515b2)) (q (w 0xf041e381490146 0x27a401988a7037e 0x3b418083070c2e 0x232444e87a311be) (w 0x29760628a5d0fa2 0xb2256cc2dd1a75 0x10d41f842c9922a 0x1c091854d12e6)))) (q (q (q (w 0x31a40a34007968a 0x24565108d18886b 0x160c0e584ad10e9 0x15442f585e708e2) (w 0x12a430886a70d4a 0x2c9c3c1887110ee 0x29ec3e044ad81da 0x2c1652e80c510f6)) (q (w 0x21ec582852510fd 0xda43824b0594ba 0x1f04076820d1006 0x2c1406287e310f6) (w 0x63462f4b0594ba 0x3b454c4b458aa2 0x31443f87c1110a 0x220429184ac9533))) (q (q (w 0xa245af44ad910a 0x27ec019895f0e46 0x340c2578bd7168a 0x2a742e185c90bf6) (w 0x19643c1887110ee 0x12b444280ed0a46 0x21fc43d8b051532 0x220452e80c50f82)) (q (w 0x24dc41344ad94ba 0x24de16087f68bf7 0x1e39186fb000d 0x33ca075c0eb0e85) (w 0xd9c3eb4743809a 0x2c2a52ec3bb018a 0x27ac4f98aed000e 0x3ac1c58389070e))))) (q (q (q (q (w 0x23540738007839a 0x1a075c1cd12aa 0x3aa003c1cd1592 0x1a745e08a5d06ce) (w 0x3ac1b387f881d7 0x39c00340eb9782 0x3ac3df877f0fc2 0x1a741dd80c50702)) (q (w 0x17ec3dd400796f6 0x12842568007018a 0x12b43ee869d0776 0x1c34e83bb0942) (w 0x219c1b38c36800f 0x128425688310702 0x3ae1dd869d000e 0x30da2fdca7111d1))) (q (q (w 0x2b3440948e986e2 0x1c41880eb11d2 0x1a741dd84a1095a 0x1d8a003c0070fe6) (w 0x3ae3ed821f0432 0x200210cc3671af9 0x864436821f86e2 0x874112801e895b)) (q (w 0x27ce2768a8291d3 0x3ae0ac812501d5 0x4b46a9893914c5 0x298e0b984a894bb) (w 0x2a0e2d483fd09a9 0x8c254cc0690491 0x2e6c59f4aed83e2 0x6de0db8ba0960b)))) (q (q (q (w 0x2cfe00d80131a41 0x2da5a2c5db15a1 0x2d2e4538c45036e 0x2ba253ec2d714f9) (w 0x27425afc5df0bae 0xd9443549d18caa 0x329c5d0c835102e 0x2c4e58981469767)) (q (w 0x2843508bf71491 0x23bc1248987149e 0xf1c086812d0452 0xcec3298331065e) (w 0xe2c436885305d6 0xde41c083870712 0xefc48082c10f5e 0x23f416088370fae))) (q (q (w 0x2c12350cbd10ff2 0x2eac585870d09ca 0xe2416088d50f5e 0xb0435083bf070e) (w 0x13965e887f911fa 0x1ebc46a88a915dd 0x13945e886a18ff2 0x2ede329832e89cb)) (q (w 0x201a5a5c2db1695 0x50a5e5c0ff01f2 0x30925ebc1bf01ce 0x2fa41914bf18dde) (w 0x85c0138b4a97ef 0x3b40df84c90602 0x2fc63088bf09697 0xf1a21fc43f0309)))))) (q (q (q (q (q (w 0x30561628c0d8386 0x1406245851d0a01 0x30fc297843f095d 0x2fc45aa86a30a02) (w 0x1eea21fc6f10e8e 0x298c21f44af86ce 0x81c36980df091a 0xcdc114824316de)) (q (w 0x208c417812d0caa 0x180221fc8290eee 0x147461f895f0b8a 0x140624489430dde) (w 0x293c5cd840700d9 0x5ec61d86d314b6 0x1404078c0f101be 0x20a43bb8823087e))) (q (q (w 0xf1c6bd86fb0dc6 0x1f7417880070aea 0xe241c38b0b06ce 0xd9c41487770716) (w 0x343c6068379095e 0x3c2003c4e506ce 0x87a078c6fb0dc6 0x1dfc42c885f0a02)) (q (w 0x87c07883c6843f 0xe2c1c483871616 0xb043bf885910be 0xba419d89f110ca) (w 0x30341c083790f7e 0x1c3f0881f0582 0x11ea003c38109ca 0x3c63008607086e)))) (q (q (q (w 0x2bbc10683691009 0x84c1b487da843f 0xe2c1c4821f1562 0xc0416e82db060e) (w 0xb04124421f81e6 0x10fe025804f0ede 0x2cf421f8c15043d 0x3cc27283010c26)) (q (w 0x2bbc3f0421f800e 0x87c42f88590efe 0x2072003c381000e 0x20fc3ef8aef06ce) (w 0x21143bd83811076 0x1e2728007070e 0x2bba10fc2dd0601 0x1ff440588050ee6))) (q (q (w 0xd9c1b489070fb6 0x12be5bb87f688f7 0x1392280cae3102d 0xd9c6bd447b88f6) (w 0x11ee003847a949f 0x2c6a531c6530c59 0xa6c11d4ab185d2 0xa6e3258d628477)) (q (w 0x265a530c64b14c1 0x193c6ae49978c9e 0x2c6e35e8d4695c7 0x35821d7c2f1075d) (w 0x14f44f14b558c5e 0x2a6e01e8a9a93c7 0x3442449c03d1125 0x193c68b4bf185e6))))) (q (q (q (q (w 0x2a2630e8a889843 0x1bf24a8c63312a1 0x14452446fd8676 0x30ce3298d749493) (w 0x2c2195c2f30655 0xcf40a840b18c72 0x146e249851a82a3 0x2a5a5dcc6531771)) (q (w 0x13b43064a978caa 0x30de1798cee8c1b 0x11c20d4c1a91205 0x191c50a447188be) (w 0x285631f8a829207 0x277a0c1c2890305 0x86c5c449df8c6a 0xcae329832a9507))) (q (q (w 0x2452306c6510c19 0x84c4bd49158556 0xdc45c68d0e92f7 0xb0415d87e10fb6) (w 0x11ec00383bf09ca 0x1fc12b827c800f 0xc8a03fc4190b9a 0x95e0c98191135e)) (q (w 0x11ee2f5822f1551 0x62c5a086130645 0xd945ee88169553 0x6a25c4c60b1202) (w 0x8e446d83b90c6e 0x27c40968bef1272 0x18ec1dd82e9007e 0xf0e0e383c298bf)))) (q (q (q (w 0x318e003863d0fa9 0x214419d8b8918bd 0x191401e869d106a 0x2e2663180070c7a) (w 0xaec1bc83c311e9 0x136c28089f109da 0x1a74174833b007e 0x318c003863d007a)) (q (w 0x18f432288511712 0xf431e8835000e 0xd1c5d94007800e 0x139431e8901007a) (w 0x136c595886a89b7 0x1fdc272863d0582 0xfba26dc4e50c7a 0x6da595c013003a))) (q (q (w 0xc5c5cc8b050e1a 0x2e661b384da9713 0x217c5c4806910b9 0xe043298b990efe) (w 0x1c16083790712 0x100c2d44b8985d2 0x317e35285e51767 0x2e261608b89077d)) (q (w 0x2e245228891000d 0x2c643f044db89b6 0x136e5cc800709b6 0x224642c866516c9) (w 0x2c7c3ee87eb1695 0xe2c1c489551666 0x1c26d80e7037e 0x1d0a003c00713f2))))))) (q (q (q (q (q (q (w 0x21aa0c8c1910186 0x4b43eb44db94fe 0xd9440b4a4591de 0x2e2600388fa9667) (w 0xc524f7c9ef0485 0x1bf25ccc0ff044a 0xc544f08125015e 0x18dc471810309de)) (q (w 0x2be3ea82e91712 0x238c01f84eb0a09 0x1a741dd80af07da 0xfe32987d51712) (w 0x2be08280fd0f89 0x28944f0849713f9 0x191406284ef0f5a 0x1a741dd803f10a2))) (q (q (w 0x2e2447181030c72 0xd943dc403f8faa 0x299442843ed8f7e 0x1f5419d87f711f6) (w 0x4046bb403f807e 0x1bf6080801e8a0b 0x12fa504c0611411 0x19e433d8b899a96)) (q (w 0x277c00e4c638c4e 0x352c260810107ce 0x22945774c65892a 0x1fdc41a88d10f56) (w 0x1141f1403f807e 0x31b608084c0808b 0x31b263ac2bf1819 0x3f400f4c6d87f2)))) (q (q (q (w 0x21e46574c8d820a 0x199459189ac9923 0x14402584109647 0x33ac06d8aa08097) (w 0x2eac58580519892 0x312633d8d4a9617 0x209265fc67b0c59 0x11fa668c10501fa)) (q (w 0xfa23fc6eb0e72 0xd9440b82b3128a 0x1ce458588348e73 0x1fdc46887ab114a) (w 0x171c39b4739807e 0x2b345d04b0b8b9e 0x20d25d0c2fd068e 0x229439c8ba115de))) (q (q (w 0x1ce63fb88d10f56 0x1ce44358b19007d 0x1ce628b8b0a807f 0x234608280fd0fcd) (w 0x291c22084fb1ad9 0x252c2884ba1936e 0xbe41f24cd989ce 0xb7c5074ce599da)) (q (w 0x19b43378b8899cf 0x1c546724b898c4e 0x252e4a58a728e2b 0x58c2a889af0699) (w 0x15345f34ce58cca 0xba419d89f097cf 0x5400687c493e3 0x33be1b8881499db))))) (q (q (q (q (w 0xbfa679c1250f31 0x341e36988a70416 0x1f4a688c213060d 0x18f42724d17800e) (w 0x1c3fa4d19807e 0x34861b388689a3b 0x5c42544d258702 0x2b346774d2f82e6)) (q (w 0x233457788331a4a 0x346468e88a10f4e 0x2c543fa4d1d800e 0xd9c1b48833102a) (w 0x2c644344b15800e 0x26c258ac007162a 0x1392172c2e504a2 0x139601f863d162a))) (q (q (w 0x2c5659e865911a9 0x1fd2048c52d0121 0x1a2a692c2bb0566 0x16ec5fc4d378b9e) (w 0x351e2968d369a77 0x30a2365c6cb0d69 0x2f7447d4d518c7e 0x24545d4895e9aab)) (q (w 0x2c7c3f04ba99442 0x116c61488c49ab7 0x357658f87f09853 0x355a6b0ca9510d1) (w 0x19cc33a80130d5a 0x355e0d78b1e8d5b 0x265a6b1cbdf1235 0x6345c14d67868a)))) (q (q (q (w 0x35a60cc869e9707 0x30a245fc4cb117d 0x142c2b64c2988ba 0x19dc43641a7834e) (w 0x3484419450b8cd6 0x602690cba711fa 0x2e4410c4d6b8a4a 0x1fca10ccd21174e)) (q (w 0x2cbc3fb4d6d963e 0x219c0e68d5a9aeb 0x8644368865133e 0x34845d3850b06f2) (w 0x356e58f87dc8433 0x267c4188d77839a 0xde410c8837105e 0x8666908ba70a16))) (q (q (w 0x1fe2690cba711f9 0x35e65d38d21010e 0x23ca6bdcd7511e9 0x6c5954d7d933e) (w 0x6040c88bd69aff 0x23343fa80e716c6 0x4ec0f080010a26 0xd1c5d384a10776)) (q (w 0xdec2728693133e 0x35f20f0c37906fa 0x139434981e1039a 0x2c7c3ef41e186f2) (w 0xb140c88d6a96c7 0x39c0e689d90286 0xb164ff87e88323 0x2c7c3f581911ad9)))))) (q (q (q (q (q (w 0xde42728693133e 0xdec1be81e1037e 0x7346ad88328323 0x64410c41e19062) (w 0x6fc6ae41919af2 0x2f5a0c8c19111d6 0x2e9c42982198232 0xb040a08b1e9ab7)) (q (w 0x43419b87f90452 0x72405b414185d2 0x34840a08bd6816f 0xde441b8d5b0c9e) (w 0x127a0a0c191174e 0x2f5e00c862d0a0e 0x21441bd836710d5 0x356e2178d7e9a43))) (q (q (w 0x328c58d8a611581 0x24dc59688f50c9e 0x24de47d8d2106f2 0x23ec49b86bd1af5) (w 0x213c0df8b62926f 0xde435a85471082 0x2d8e32584e50d26 0x2bee2448aff15f5)) (q (w 0x122410c8aff1099 0x90a5b1cb630d7a 0x1b42690c229040e 0xdf43768d2100ba) (w 0x233443488150fea 0x1fd40df82b31142 0xa8c04e809f102a 0x4340ca8113066e)))) (q (q (q (w 0x1ad41b38567009a 0x1af41bc86b306e2 0x151c4c3864f05d2 0x193c34986bd0d6a) (w 0xba41bc84e5150a 0x151c4a988f280bb 0xde402e8afb0d6a 0x17632784e50d26)) (q (w 0x328c5308b1b1ab5 0x193c31986930d7a 0x35b2089c2e909ca 0x17408981bf15fe) (w 0x12241bc893716c6 0x44e10c819080bb 0x101c0148b1f1269 0x2514144814912e6))) (q (q (w 0x1a7c0df80b71aa2 0x20cc31f848901ce 0xde435e86b50a8e 0x193c41484e50d26) (w 0x17441a8113103a 0x1740f081910282 0x214a02ec1910282 0x1a4404411386f6)) (q (w 0x182423988268283 0x219c1bd884c8323 0x86653e805c83c3 0x181a151cba710a6) (w 0x48c1f881450816 0x28f414486f90e3e 0x2e0c0198b4b0da2 0xb744f486ef042e))))) (q (q (q (q (w 0xc042f2861705b6 0x26742b18d350d76 0x1ebc02e80ed06f2 0x193c18b88a911aa) (w 0x1322091cba711de 0xa245c1840798f2 0x132618083c705b2 0x139409188f7039a)) (q (w 0x23543d7805d01da 0x101a091c317174e 0xc044a282d90512 0x2e9c46a87af09ca) (w 0xf42448d69037e 0xa8c18b812301da 0x24ac285412380ba 0x1740768ba70246))) (q (q (w 0x267c10c884c8247 0xde427281230d26 0x3b427284c88547 0x23243d1805d080f) (w 0x13940918693133e 0x48e151831706f2 0x1744aa8ac9080d 0x101a091c1230432)) (q (w 0x23143cf805d14fa 0x359a091c1bf0246 0x214417e83bb0276 0x3b40a1810d14fa) (w 0x86602e84db00ba 0x101c22d845d1aa1 0x86453e803d117e 0x1760df812300ba)))) (q (q (q (w 0x13940df89c30ff5 0x144c4a1405d80ba 0x17602e83c08247 0x336210cc3b1065d) (w 0x20ea151c4990ad2 0xeda203c2d705b2 0x144c50843b7854a 0x1760df805c8993)) (q (w 0x20da26dc0e71939 0x15ca272c62f0c6e 0x276c45e45098a12 0x29642cf450b821a) (w 0x1e7e2748be48d3f 0x22fe4fd865d18b1 0x167a229c4530bc5 0x39449049359a96))) (q (q (w 0xe0c15583be926f 0x19742ad84d29387 0x13ec26949e98c22 0x1a1c3428b0b091e) (w 0x1bc437a874713d2 0x28461bd8a0e93d3 0xf7c26a4a5985be 0x117426b43df87ba)) (q (w 0x18624f4c9e908b6 0x7243804a7d8182 0x1c061c28b8a8393 0xcba542c18d1809) (w 0x31257dc2e90672 0x224a58dc1db1a5a 0x7ec1974197832e 0x13bc0af4b4b83ee))))))))) (q (q (q (q (q (q (q (q (w 0x9c41644b638206 0x6241df8685050a 0x34a138c65f0696 0x19d431640d38cbe) (w 0x2e2e32b8686850b 0x352a5f2c21d07cd 0xa162638d5f050a 0x11d25f2c22517c9)) (q (w 0x31dc0ad447580aa 0xf743a3891282b7 0x2ac4af86f11396 0x10dc308865b0332) (w 0x1a1c61e85831592 0x2554519851f0d16 0x14ac5238b2d0512 0x4641ef4913839a))) (q (q (w 0x197c4af839f07bf 0x1a2c34384370cb6 0x157431f86f10e36 0x255437887470b06) (w 0x7342bf81991592 0x1aa41448c24873f 0x47452444378d46 0x309a38dc4d309a2)) (q (w 0x8743c44c0589d2 0x208261ec04101fa 0x6a63bc205060e 0x21f263cc5df0bae) (w 0xa3c3524c9d99c2 0x31da651c3930696 0x99263bc0d7187a 0x7e4132c357053a)))) (q (q (q (w 0x33820fcca2914c2 0x2dd4587429d81ce 0x31dc2cf4b0f9006 0x2ce446185db098e) (w 0x2ce631786270cda 0xefc1e081b3154d 0x149c4fd4c778a3e 0xf3266cca210d16)) (q (w 0x27543dd43cd8a72 0x1edc1b7836d0f72 0xd340c986a69a43 0x8a438c4193872a) (w 0x1c6616f83210696 0x2eda10cc64f0431 0x345c3e64bb785e2 0x34d62a684d69a2f))) (q (q (w 0xefc4db85fd1741 0xfc31e8a3f0d4a 0x19e431645fd8cb2 0x35761c085fc9aa3) (w 0x357e16182af12bd 0x90a624c6791891 0x200c5ba8d67841a 0x1d5e33287569ad3)) (q (w 0x9226b5c3911645 0x15da6bcc0670586 0x188c6ad4577847e 0xf8c1f384be9af7) (w 0x10bc00e80130036 0x35fe15d86089afb 0x361601e863f105d 0x2fd26c4c40705fd))))) (q (q (q (q (w 0x3032064c14b0192 0x147c469895f154e 0xe1463b4bf59882 0x30366c188d317ea) (w 0x1a9405e81e915ad 0xe444d683271362 0x2b5205ecca3005e 0x1a942da81eb017e)) (q (w 0x328c01789b1069a 0x2b5e01b8c9e83d7 0x26c40b18165049d 0x228a0b1c665069a) (w 0x1ae2127c3f9044a 0x199430c4c778a56 0x246a64fc03d05b2 0x27ea6c5c207041e))) (q (q (w 0x36365108d4717be 0xbfa65ec64f1979 0x358a640c5cb1902 0x36c10f4d6395b2) (w 0x32061068c80843f 0x363e10482db05fd 0x24fa2d7c5af0c31 0xfc26c8c8a30cbe)) (q (w 0x2d1c0a44d938062 0xe2c1c482db060e 0x3944fc8301078e 0x1ce43424b47837e) (w 0x2ae455d47398d0e 0x358c25185ae9577 0xb643438441007a 0x5cc34344a39256)))) (q (q (q (w 0xdec16f834d0782 0x2e8435241738cbe 0x26a5d0c659147e 0x2ff601e837b17fa) (w 0x2dea672c39519c9 0x149450649139226 0x15741cb85ec941b 0x1c7c3a086eb0d9e)) (q (w 0x454014843307e2 0x15fc506840b014a 0x50c4b78b27143e 0x149432080e70292) (w 0x17b628986b88867 0xe8c33b86c11339 0x4540d881428d9f 0x26760de8cf68e83))) (q (q (w 0x11ea4b0c66512c1 0xadc398447b872e 0x28362e58abc8e63 0x1a0e32e85170d05) (w 0x308a4b6c2ef12d9 0x9c5bf4abd9386 0xf041e381950146 0xc1c0e681430292)) (q (w 0x25a25bfc30105b6 0x3a4688496998a2 0x344616c835099ef 0x358e24984eb0985) (w 0x36326cac2af1835 0x6644af4d8d9a0e 0xef44ff8c310a2e 0x25c44c143bd8562)))))) (q (q (q (q (q (w 0x2e3a4b8c37f06fa 0x26dc34585270e9e 0x165a5c7c6831882 0x310430c841b03de) (w 0x197c49285270a2e 0x365e01e82d91306 0x6d461f84370c0d 0x153429485811702)) (q (w 0x36662398c7f08d6 0x7aa6cdc9331585 0x199405e4d9d8cca 0x367e54689fa817b) (w 0x2a2c5518cc71409 0x31044698d9e998f 0x3846c64d9f8a3e 0x128a6c6c30101ea))) (q (q (w 0x197c49286850412 0x2ed65da87b48947 0x543cc80070f51 0x1df26d0c017001a) (w 0x2bbc3b84da38ca6 0x1e5c0248bef0ef2 0xcdc1d087890f16 0x5c00a800d05e2)) (q (w 0x15402b8ae30f6a 0x1dc423e87a895c7 0x2b8c23ecced037e 0xcdc1d0878906f2) (w 0x5c00a800d05e2 0x1e046d1805500ae 0x1df404a80930116 0x1e7c5bd882495c7)))) (q (q (q (w 0x1e241dc805d12d6 0x32ec67683790672 0x545588bef066e 0x15c00b800d00aa) (w 0x254049808b00b2 0x368e57183470efa 0x20926d2cc310f51 0x32142748ced1906)) (q (w 0x3402a801512ae 0x1de43be8059002e 0x29fc3bc4da79b46 0x369c3cc8ae31b46) (w 0x36a600b8015001a 0xde41d48bb509cd 0xcf4199832d0c56 0x15c02a8da90eda))) (q (q (w 0x1de401e877d00b2 0x158c4f94bb59b46 0x34643b28bc50f4a 0x2ed43c4805d0eda) (w 0x3400a8da70f32 0x197c3be8059002e 0x1dc24f9cae30f62 0x12418080f50946)) (q (w 0x2b8c16c878b0f2e 0x6245ab86e68947 0xc0406b8157035e 0x1e2c3cb804900aa) (w 0x13bc32f82d900a6 0x1de4251896b0ee2 0x15c3be805517de 0x25404987b115c6))))) (q (q (q (q (w 0x3042d744a38116 0x31444b48b5712be 0xf43c587970092 0x1dc416c81890602) (w 0x1a1434384410a2e 0x542518825124a 0x2b8c32f8017001a 0x1df402a8bef0ef2)) (q (w 0x24aa0c4c7b100ae 0x14c02a83c1189e 0x1e5c0248b588947 0x5c67687710f16) (w 0xde44fc45af95c6 0x1de44b4cab1066e 0x1540c48ced0b5e 0x1df402b8017001a))) (q (q (w 0x2ac419c8cba8313 0x33b22d7c77d001a 0x2ed619e8b59972e 0x2b8c16c877d002e) (w 0xb6400b8b58978b 0x26640ee87a496b3 0x15418080d702aa 0x342c4124c4f80a6)) (q (w 0x5c006801503ba 0x1a1413986dc9977 0x328c0f985b703ca 0x1e2c3cb8c9f0696) (w 0x14b416c803d0cbe 0x1e642448bdf0d0e 0x35c68587a509de 0x2d6465d815502ba)))) (q (q (q (w 0x5c0068055002a 0x1ed43d0865f00a6 0x2f1419683790752 0x27cc3be805700aa) (w 0x6243c285af0ef2 0x1ea20c4cae30f62 0x54006878916e2 0xd12296c771002e)) (q (w 0x15c02a8ced12d2 0x3400a87890efa 0x17743aa46dd802e 0x2fbc3bc82d9125e) (w 0x15448c87710dba 0x19ac571877d00ae 0x62429687a50d7a 0x5c00680150eca))) (q (q (w 0x2fbc5c687788313 0x6243cc805d0eda 0x2b8c3be805700aa 0x5c00680150f12) (w 0x1de4251847c8313 0xccc19682e906f2 0x1df402b80550312 0x54006878915c6)) (q (w 0x9bc0f54189802e 0xc044d883bf124a 0xe04332878b0092 0xba43bc803f0c7a) (w 0x1a741dc833705aa 0x15400a87890312 0x24c02b8017001a 0x2b8c1a3877d012a))))))) (q (q (q (q (q (q (w 0x344f387988313 0x2b8c16c8017002a 0x7ae0c485af0ef2 0x1db46428c4f0f41) (w 0xde43bc8059172e 0x2ed402a8057065a 0xb643be801703d6 0x19940c485af0ef2)) (q (w 0x2ed4629405795c6 0xb6402b87650752 0x540c485af0ef2 0x2b8c3be8017001a) (w 0x1ea202bc77d0ca6 0xdc442d87751212 0x19444ab418986ce 0x78a0f5c05900aa))) (q (q (w 0x11d4049808b07a6 0x14c02a80d702ae 0x15c3bc82d70602 0x55c19f81e284df) (w 0x154137810308ea 0x9be049808b00a6 0x78e049808b03c5 0x151c4a184df0f41)) (q (w 0x55c06b89530a4a 0x14c02a878903c6 0x9bc3cc882500b2 0x78e00b8015001a) (w 0x1544a18a670afd 0x35c292832d80b2 0xcfc0ae8475035e 0x2094029805503c6)))) (q (q (q (w 0x54006826f0f32 0x149441241e3802e 0x54006826f0f32 0x3cc196447d802e) (w 0x1de441281af08fa 0x34137879903c6 0x55a137c017002a 0x78c3bc826f1776)) (q (w 0x78e02b805300aa 0x1e62137cce100ad 0x5441281eb0a4a 0x1ec20f5c017001a) (w 0x3b429187790c66 0xcb431a896a865b 0x9bc04a80930116 0x1aec2dd8d4a865b))) (q (q (w 0x2ffc269854d0eca 0x1304261862b090e 0x3400a852312d6 0x254049808b002e) (w 0x28cc3d8447d8a26 0x1d9435a86bf0947 0x216c1bd89ad0f0a 0x15c00b800d002a)) (q (w 0x11f43d8452d86f2 0x15b42968379065a 0x46413780d70126 0x33b432081eb0f42) (w 0x54412805703c6 0x1de223ec017001a 0x11f42d7c0e506ce 0x464049856d0a5a))))) (q (q (q (q (w 0x15c0f587a104de 0x5441281e319da 0x1e6223ec017001a 0x11f44bb852d853a) (w 0xcb413780d70a26 0x33b402b81eb0f42 0x3400a882503c6 0x1534349447d802e)) (q (w 0x1e6429188410f62 0x5c0068015155e 0x15a36ec51300ae 0x3400a8825053a) (w 0x14ac1b387b0853b 0x319c16f87790f02 0x254049808b141e 0x5441287a100ae))) (q (q (w 0x14b23bec017001a 0x1df423e86230986 0x9bc06b832d0dba 0x209428981eb0f42) (w 0x78c676800d002a 0x33b20f5c057002e 0xa7600b81e3053a 0xd7c1b684a310b5)) (q (w 0xcb600b800d002a 0x5c0068015104a 0x11c42f387a888fb 0x134c308848f17c6) (w 0x1242a683990afa 0xb5c19282910f16 0x15c3208c670232 0x14b634387b08947)))) (q (q (q (w 0x320c3d846dd84ea 0x1b742b686b50d7e 0x15c63383790c96 0x254049829d12d6) (w 0x128c3b284cb0116 0x33b40f5847d0ef2 0x3400a882503c6 0x72c2c1429d802e)) (q (w 0x260c32d839d15b6 0x152435a86bf0f62 0x184426985470a9e 0x12432587a9053a) (w 0xa441bc878b0f2e 0x319c08c82d7064a 0x128c3b280570c82 0x7ac3c2847d0ef2))) (q (q (w 0x5441281e319da 0x1ec214ec017001a 0xe0c3c0839f0b5e 0x254049808b06f6) (w 0xa1c37644a380ae 0x128c18f8bf7078a 0x160c0128549014a 0x25240a181470afe)) (q (w 0x46414e81cd1222 0x20943c587970092 0x78c676800d002a 0x7ac02b8641002e) (w 0x137c2a38d04814b 0x154052829d8f42 0x3400a882500b2 0x7ac00b81e319da)))))) (q (q (q (q (q (w 0xa7406b826e814b 0x54412805900aa 0x5c0f18ced001a 0xe3c42d426f83d6) (w 0x5433986790f6a 0xa7602b8017001a 0x25ac33d889b085d 0x15341c788410f02)) (q (w 0x15c04a80930116 0x188427187a1053a 0xa7602c862700aa 0x195c14e891f0a59) (w 0x33b40f5826f014a 0x3400a882503c6 0x72c21a40a5802e 0x29426584f483c7))) (q (q (w 0x24cc56187a883d7 0x20940dc81cb0ee2 0x1e440068015002e 0x190419183250522) (w 0x5c67681eb00ae 0x4f4490805684df 0x4f600b8ced04de 0x1de2137c65109cd)) (q (w 0x7343c2813d065a 0x33b40068015104a 0x151c6d2413d802e 0x16402a865109ce) (w 0x5c0068015104a 0x1e843c8813d0926 0x4f605284f703d6 0xa7605284a109ed)))) (q (q (q (w 0xa744b5849304dd 0x1e8402c80550a8e 0x24c045809503d6 0x51402f879084df) (w 0xc468d8790853b 0x78c4d2829d004a 0x33ec35383990636 0x3400a882504de)) (q (w 0x7ac320801719da 0x4f417182e10c26 0x18e4316426f80ae 0xb5405284f70926) (w 0x1e8432682d70ef2 0x9bc3b2867703d6 0x1e0400b800d002a 0x25402b813d05be))) (q (q (w 0x1e0209ec0930116 0x281c1bd875506ca 0x5c00680150782 0x15c04a80930116) (w 0x20943c48771038e 0x11f400b800d002a 0x60e545818283d7 0xda43ba8a8b12f5)) (q (w 0x2ff43c0809b0706 0xb5c180864105fe 0x1243c5879700ae 0x9be049808b012a) (w 0x2764485852b0305 0x2ff4488809b038e 0xb5c180864105fe 0x1243c5879700ae))))) (q (q (q (q (w 0x1dd449787708307 0x9bc0c187b0853b 0x5441287891222 0x13ac3d08017001a) (w 0x7ac3bc80a5027a 0x234c3d440a580ae 0x1e2c3cb80491236 0x2a2c29586870cb6)) (q (w 0xbfc180802f0a3e 0x1dc209ec05705ae 0x54412813d0412 0xb5c17f8017001a) (w 0x4f602b81eb0ef2 0xa720c1c5e51835 0x4f43d880a506de 0x15c0f5877905ae))) (q (q (w 0x7ac53b8778814b 0x34052879900ae 0x1dc2052c017002a 0x4f61f585d1157a) (w 0x5c00680150311 0x4f4345418980ae 0x24ec298865b14b6 0x1e2c3cb8049181a)) (q (w 0x6243d8879117be 0x2a543d8413d80ae 0x6261af836d10b6 0x3400a813d0f0a) (w 0xdb43d8413d802e 0x9be1af878083d7 0x3400a80170311 0x36843da41898f0a)))) (q (q (q (w 0x1db427684df0ac6 0x4f43d0818900ba 0x29402c80550942 0x1ec41b38780827b) (w 0x15c64b86590cca 0x16402a84df0a8e 0x124c639864d0f6a 0x24c09e896b09d2)) (q (w 0x626052808b012a 0x6243c2896104dd 0x137c32685470f6a 0x15424984e918e6) (w 0x29402b864100b2 0x254049813d12d6 0xcfc5b140598116 0x2f743d4418983ba))) (q (q (w 0x134c308836b0eea 0x62467681190c82 0x254049813d12d6 0x5c02980a50116) (w 0x9be02c87a100ae 0x1a1c2ad853312b9 0x197c5e48a210a3e 0xdac42d8775135a)) (q (w 0x5c006801506be 0xa7602b878b0f2e 0x9ba170c17b028d 0x4642ba8641053a) (w 0x25ac3c2818919da 0x22c04a8093027a 0x15c00b8053014a 0x1e140f580590f42)))))))) (q (q (q (q (q (q (w 0xf041c389e88313 0x1dd40df89c30392 0xd9c3d883650e02 0x12408c8a590f02) (w 0x24c05285750f16 0x1643d0808b012a 0x12602b86410312 0x6bc50383650ea9)) (q (w 0x624029805502ae 0x3405284ef0ee2 0x1db40818015002e 0x24c09e896b0092) (w 0x216a02cc08b012a 0x55c0d7805919be 0x1243b684ef0206 0x5409e896b0312))) (q (q (w 0x14c00b800d00aa 0x15c04a80930116 0x62c1e0400d814a 0x1db42778974802b) (w 0x15407980e512d6 0x254049808b00a6 0xb5c052830101ae 0x1e1402b800d0ef2)) (q (w 0xeec1a08474802f 0x3943b684ef062e 0x2540498a7712d6 0x5c18080d70116) (w 0x15c006877905ae 0x18f401f400d814a 0x3600687ac802f 0x144c4f18a47100d)))) (q (q (q (w 0x15d421586391922 0xf9c2748c710eca 0x256a024c00d07ca 0x19544fb812d09da) (w 0x15615b860080a7 0x1d9461089210f39 0x1d2438e83d9168e 0x1da43c480e507ce)) (q (w 0x1da40728959001a 0x1da45f6885a80af 0x1e7452c876680b3 0x2ac2045c64f0c9a) (w 0x1e240458b2b158e 0x10a4215805906da 0x3442d866b083e 0x13bc4f18d7c80b3))) (q (q (w 0xc3408540938aea 0xdb46c88806812b 0xf8c04a8107061e 0x31840834095801a) (w 0x28445584095812a 0x1e7c3b382d5020e 0x18943e2805d0f32 0xc043b440a587ca)) (q (w 0x29605287888217 0x2540528c610215 0x25606b876505aa 0x1e743b381190285) (w 0x18e40588c210c9a 0x2b146168107037e 0xf9c20f84290856 0x1e6404a80d70eca))))) (q (q (q (q (w 0x29600687c500ba 0x1d92058c08b0f89 0x2ac41f7866b1632 0x15c4a8885b14b2) (w 0x1e641dd83e70c62 0xb22085c00d00ba 0x2ea45fa875300d2 0xf0414481170146)) (q (w 0x251428f81430292 0x110443980d7037e 0xf6452389b70a26 0x1743cc87490e3a) (w 0x244c4124117801a 0x1d9c02e87990092 0x2dfa024c807022e 0x3014439882501ae))) (q (q (w 0x1243b48a470a26 0xf641f181170ece 0x1743cc87490e3a 0x1e6431a800d100e) (w 0x2c64655404980ba 0x3420f84290856 0x1743cc863100ae 0x1d9a024c3bb0092)) (q (w 0x19343ce882519c2 0x254461080d7014a 0xf9c02c8873068e 0x1e6431887650276) (w 0x42a02cc00d00ba 0x13fc2ae81690116 0x1bfc0c081430186 0x2ac37887470dda)))) (q (q (q (w 0x1c741e382890b06 0x15fc3b283c10332 0x1644f181cd0a26 0x1241dd863100ae) (w 0x1d24215805d0f32 0x349c3ce4059801a 0x1e644f1810b0c9e 0x22e006842b00ba)) (q (w 0x19341f78d271561 0x15c335808b0ece 0x1e644f183bb0c62 0x32ac006842b00ba) (w 0x107c214842b10e6 0x1743cc863100ae 0x16202bc00d0776 0x15e3b2805701ae))) (q (q (w 0x30b4630864b1655 0x34215841f0852 0x287468a868a80b3 0x144c3ce80590ed2) (w 0xf9c1f188731842 0x201c3b2805d0f32 0x107c2148ac500ae 0x209202cc00d0856)) (q (w 0x35c4958b7f014a 0x4ec3a4871d07b2 0x22c31a88728117 0x144c02e87990092) (w 0x18d402c408b801a 0x12452180d71306 0x22e045805d0f32 0x18e44398a7900b1)))))) (q (q (q (q (q (w 0x1743cc808b0ed2 0xcc202cc00d0092 0x2c41bd879d0622 0xde40868095014a) (w 0x244c1e08143104a 0x4ec02c80d7037e 0x1243b2808b0ed2 0x201c024805680b3)) (q (w 0x1c00f404980b2 0x18c404940578f32 0x1a7400b80c500ae 0xeec20f84290856) (w 0x5e00680490f8a 0x1e74558864f07dd 0xdb43c44057801a 0x3946084059802e))) (q (q (w 0x15445a0857e8117 0x25602689b88127 0x2cd40348abb0289 0x18c429e8c04814b) (w 0x30e295868a8163 0x272085c5230d15 0x34496409d801a 0x4f6006841e822f)) (q (w 0x10aa0c0c00d07cd 0x342144189801a 0x7ae00683e28393 0xb32137c00d1115) (w 0x34455429d801a 0xb8e00683ee859b 0x253a196c00d1449 0x346014341801a)))) (q (q (q (w 0xf960068bea87c7 0x32ba1f3c00d1325 0x3413543ef801a 0x546006815084d7) (w 0x34b2095c00d0255 0x34439441f801a 0x10ae0068c648853 0x2f92022c00d0089)) (q (w 0x3458d442f801a 0x150429c8962801b 0x11d632c893e886b 0x11f617b82f9003d) (w 0x2a8a251c4931299 0x26a26fc6e7151a 0xadc6b34015802a 0x13de39d80f08137))) (q (q (w 0x13fe31785d51315 0x2ab2296c28d04f1 0xb6c16e80a1004a 0xc1c1258291031a) (w 0x241c503892f0136 0x2d5c26f4549841a 0x2274464836910ce 0x2ddc1e3818d0f46)) (q (w 0x23cc68685491026 0x18b226fc8f70fe6 0x1b222a4c65305e6 0xc9c4d682310222) (w 0x5140de8a1a8ab7 0xdbc47b41bd8292 0x58a2aec4df10fe 0x295c42645af85ca))))) (q (q (q (q (w 0x18962ae88130fe6 0x8a4364c3a1176d 0xcf44ea809b10ce 0x23cc3f9881310fe) (w 0x137e2ae84df0c4a 0x22da312caeb116d 0x8343e888f3182e 0x157440984df0fe6)) (q (w 0x15761f2862c89bf 0xf1615883830789 0x2b3236ec4eb1aa5 0x1cee159870193de) (w 0x1d2619d82e91731 0xc54566837917e1 0xba43f98825043a 0x1743e887490676))) (q (q (w 0x20c447b863311be 0x81439d476789be 0x193c19d87670872 0x137c418863305d2) (w 0x1743e887f311ee 0x2424479473b91be 0x1d9c1b388668ecf 0x213447b84df1062)) (q (w 0x125c51c473b8e76 0x23dc335863305de 0x1d9e39d84df1062 0xcec0f0c1e116ed) (w 0x18cc316842f062a 0x20c408187f311ee 0xba40f0476d89be 0x1fcc26f88310eda)))) (w 0x23dc335864b11e6 0x23ca0f0c73b0ece 0xd9c0f087d11722 0x78647b84df1062))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302908),(3,69826572361793),(5,13540207406371123019780),(6,9371729704300569567350),(9,128657491853445),(10,160626238498441842470970558828870818242566),(11,9334782164709875376193),(13,128657491853459),(14,128657491853475),(15,89070240825456),(26,382846103521140741),(27,7969822190145161576581),(30,974901),(31,8523808833),(34,108312969625746),(36,729663412841750553),(37,5369307143),(40,14647012061240600240134),(41,628939434347187993419564957849),(42,508967238280519721),(43,631424986902096203095028564022),(44,9334867741899828002943),(46,5704785945),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(57,9664798852),(58,10201669764),(59,10201727113),(63,737846418409550579635088367650),(67,62126769381401),(68,14942214005766452543494),(69,53329870921750),(72,68727060734029),(73,4686022498754461663263),(74,212945636025510547506212257796),(76,68727060832333),(77,508935897971236902),(78,11678236816),(82,1582208708279871326762035203702788),(86,4169401032363879833612),(87,7859128216003466666008),(88,1139534415213011140),(91,62126769250321),(94,21103887920844689250334527205771747334),(97,8389492833),(98,1144037463540572278),(100,100066363891861),(101,105565599924349),(103,117658147291287),(105,20771479539566141307234877989118689286),(117,35892888302700564835693743892144160808),(120,101553938307238249435103248),(133,68726725288021),(135,24784824116133152814170131),(137,9297978736455878959163),(139,106115691372688),(143,10256632915856673923090),(144,10256777031044749778962),(145,121501874036756),(147,972894631594500229),(149,869295344202227862),(153,819742003801809042),(154,963857191877664914),(155,963870386419859607),(156,963870386419851410),(158,112710814679172),(159,1512804170622910521365),(160,774643327915204617),(166,950324398870159430),(168,8006756227183914786969),(169,9261256434031359631513),(173,534854781291855219797137703048),(177,172876403707588198608537464232609346273284),(185,68723839295543),(192,116009349562500),(193,1076422439858675760),(195,125236872338649382154235876181535344427014),(196,129203489095812),(200,6641336832673469333552),(201,4686022498751911182367),(203,427876053152079903),(209,619035913110464153747476111506),(211,123160269340827),(212,604172472168369241218740330644),(219,119686534126683053747281926),(222,1582191373794443236556237283852292),(228,120407396073604),(233,1053962173263577112),(240,9408848352084566220845),(241,436900842579345425),(242,32439150084116),(245,108312768168068),(246,10773146265066383122436),(252,9445881513402413973669),(255,7084364974254520827968),(267,46732801245209),(268,9408681751889541742758),(271,3556974611),(277,99516876472360),(280,1324083581899038754),(281,1324087980348203042),(285,12215214247),(286,238718271330000935),(290,499925399913136136),(295,129756667748485),(299,4686004453566807531547),(306,105014904578210),(309,7933059319582954913945),(311,8117526761969183522948),(312,20771459257153212961959533025851211782),(314,1139531116745236628),(321,19607695129203419520865495694713159684),(322,631423777976452256893163159700),(331,1053944579265757355),(333,140203504746662),(334,106114751766686),(336,860285397108031651),(337,5172633493307874108342654270357656),(346,202684525636100104),(354,508960090381156384),(355,1582186420220897410657437207363590),(356,2271823009066154195719340926566406),(358,120409074065540),(361,4381530368342877992108847482962066),(368,418848510717370376),(369,75566940622974765004636292),(370,571991241496305699),(381,5071211541165355067697820354396340),(386,46732801359908),(399,34088551759894),(403,69822948237350),(405,963871487609299096),(406,7969952807730374017172),(410,8523849825),(416,869295345343078544),(425,38387896044061079367925786),(428,123615100264523036400721926),(429,105010944286761),(454,119686534117683002794442758),(455,572010484828954679),(461,9999654948),(462,2555776748051376657561661292544006),(463,171523084569998875114142967040228114767888),(471,102816619552918),(474,571992890763812890),(475,8818408463377465000094),(478,11419241678047238074816723173241299758158731935750),(481,53330676531248),(482,508942495712141344),(486,9335106465120168116248),(487,11073396786),(492,89070240825411),(495,531472589282271257),(497,129204227448978),(498,108314177724548),(499,64986884076261718724296848),(502,815235099330445336),(503,66498890031626628634001540),(504,1459208065542299652),(505,1459212463857246212),(509,116561924366468),(511,21878079559),(512,21878194247),(513,1753287),(514,35666890761363059643064389),(515,102266795630643),(525,14942340130748496445506),(526,62128917282833),(527,106114550341785),(530,62128917061649),(531,35738087776304),(532,73752592523240602864861316),(533,579422437275589595830643007634),(535,116010624786578),(537,20106541042929786098442766135540785158),(538,1139539363417989232),(539,172883050740072379654446714704344276664326),(540,9002839869818506780819),(543,7583834119),(551,9003078578194030895252),(552,134154177249421),(553,1135037413930541228),(555,1139476679979532308),(560,69823350923296),(561,130300450308140),(562,819708462857895977),(563,815221358052515880),(565,4685981954812607651913),(568,2251609938613435822092305500979206),(570,15905841277),(573,4686004481604354170921),(574,102816350765168),(575,2271867584580155762065474714730502),(577,129756667682949),(578,14027423888),(591,981902380739747986),(593,1126034061691363506),(598,99514124288044),(599,65978281500734),(600,76473782570669169008353458),(608,990910679573102740),(612,121501739556884),(621,68725315903513),(623,123153624596533),(626,16442687540),(635,118478899781843057880989712),(639,1153061709319856348),(640,139096274403372),(642,65289853400915678338359429),(644,1144052309028421790),(645,9297839124865819549716),(652,69825498669088),(653,604179726793211598816805068946),(655,1024091),(656,1787970838340345860),(662,2324505951911060733964),(676,1126034061355573411),(681,1008875043323379757),(682,8032096675049588280127517135863814),(684,12913153249393756520478),(685,21102833218212929555571108649533227012),(686,75566940622992359539794052),(693,79791760641907464358526992),(694,1008928926708973726),(695,1144037465621479582),(696,46733808017427),(697,1144036915530088606),(699,1324083581831913481),(700,653656521952603979258330742788),(714,1837537924649664558),(715,222108463161378),(723,53330676391977),(727,21103076624461450025456233425624154116),(728,4501537039771236974642),(732,8744815141316914987162),(734,9261323968782303264931),(744,277331515939624790701357154348),(745,247724370804678691),(758,121504424402989),(759,1648379043718709294),(760,1648386740300103726),(764,139654017663150),(765,304928560186176601732599363992270003109894),(766,572025876582506558),(770,1076475217490837552),(774,77078356066362032257179798),(775,3579091715055656681489),(786,8264573716977137516569),(804,864793388741296181),(820,50033483800596),(832,8117522257818525302825),(833,68726725288027),(841,139105066270805),(847,9002993000452778655907),(848,1134976933407760437),(852,69826371108926),(853,46733808017428),(854,140204578537584),(855,1724210330679367463498384385695748),(859,1153061708313116862),(860,68727060791341),(868,869297544769233062),(869,631425591586659707359870845118),(870,163421384845592134983488684036),(871,1148541614467588283),(872,14499438098204019703812),(873,14647012050793696116740),(874,238718271061565460),(875,14794766178158820032578),(876,14610172612439680614406),(877,15089733908562725355524),(878,64987621946024667106189460),(881,3252489),(882,3350793),(883,1582191376817016094061834581295110),(884,3219725),(885,14351918195407746891782),(886,14462598659850004201478),(887,46734747738132),(888,14794640053176776130566),(889,224307486416930),(890,15089787958356128956422),(891,3219733),(893,3252503),(894,7859042642662542950512),(895,3219739),(896,4989928379747691525252079115640868),(898,864793387331919892),(899,3219749),(900,3252517),(902,3252519),(904,3219755),(906,76473634848091743106588804),(908,440756225958387649719451476023),(909,292182262238213492242815238160),(910,89070240825351),(912,3219781),(913,3252549),(916,3252551),(917,14647012061240264540164),(918,139104126631980),(919,1067472971340554304),(920,508931499656159237),(921,425883413369146834369548369936),(922,218260172464162),(923,15053020595190753755202),(924,123315045836203089296113709),(928,30238650343444),(929,212949262803023434589264822288),(932,1098978926540300421),(933,1053962173800874068),(934,7584186447),(935,14499618272979467206722),(936,106111194562604),(937,89070240825416),(938,774708206148550700),(939,572022031244550199),(942,1582186424452580546205703156662278),(945,89070240825384),(946,1144003375592931454),(948,810737003167514676),(964,864780198695960640),(966,1139532766214004890),(970,2576168112700792003365691481227330),(972,954852191243370580),(994,729666712316706840),(997,8389492813),(1011,89070240825464),(1014,108307264643080),(1027,1134996176338190460),(1030,8670793971243444109475),(1042,1008895386771816544),(1045,9076897085184422854834),(1059,102258138480660),(1069,837758600931737658),(1072,1139539363417989240),(1084,9003002018649834406021),(1095,1148552059492458659),(1096,837769594772832323),(1097,34088551882774),(1099,990909029164671124),(1103,1783494179163848770),(1105,129756667871396),(1107,14647012061241271173124),(1111,1148520721598988442),(1119,119688268305301607734149186),(1121,9335106465120168443968),(1123,7084364964907732607040),(1125,540485287773020192),(1127,74355727132375418508853392),(1128,959366237305086072),(1129,8389533773),(1131,68726725189652),(1133,815240603264786552),(1140,99516876472432),(1144,1134976933005123634),(1153,14456936645536870513363243336462368772),(1155,62126769553453),(1156,508942495980642349),(1158,62128917159968),(1159,423386197889835030),(1161,68725986828313),(1162,20771013044145257318815120054573842438),(1163,8389492795),(1165,2150158270771006118228631549427716),(1166,864796144299327633),(1167,16980598910),(1168,3691421716),(1169,138546988908641),(1170,3959857188),(1171,9224480056518225911955),(1172,53330676531225),(1173,3959857172),(1175,29140413947945),(1176,68725987065888),(1177,387348603703902224),(1178,9003074086139812552868),(1179,3691421721),(1180,101167352012950),(1181,8389607509),(1182,9003002018649833939091),(1183,15905824890),(1184,9076798002144061595846),(1185,50583374045204),(1186,4362469401),(1187,35737148137497),(1189,67103352950441142543147160),(1192,1139545959749345461),(1194,2147688455),(1199,2150158270771006118235229424582662),(1200,572022030170808375),(1201,128657491853424),(1202,833265447134036008),(1203,1157564200911634496),(1206,959366236768223379),(1207,53332018757652),(1208,20771337609741241701296168668869296134),(1209,47834460618772),(1211,9003002020299303198868),(1212,837769594772398143),(1214,774654872988753952),(1215,30240126828564),(1216,68725986992148),(1217,8389361723),(1218,1126035161068748978),(1219,544987237797502998),(1220,1153061709319864540),(1221,9445881522748867313884),(1222,9445872513900344090717),(1223,9076667381809868628118),(1224,563003285440167968),(1226,62126769414176),(1227,1148520721666203798),(1228,572024229395619902),(1229,9371810715761507786807),(1230,22541666271249),(1231,9408979025751650787518),(1232,7583948848),(1233,9408708773487305965718),(1235,9261224899483353440309),(1236,68725651185700),(1237,100059115266068),(1238,69822948237334),(1239,69825297104947),(1240,571991241496346666),(1241,40136872591377),(1242,531476438915391510),(1243,8523849836),(1245,11543519297),(1246,9003002020299303198916),(1247,69823350890544),(1248,8634058123377103798421),(1249,35737819275309),(1250,1139531116543770772),(1251,9003002018649834406093),(1252,2555863408085367002833756348465158),(1253,2555776747748960717202868393869318),(1254,64874877435911),(1255,68727060521005),(1256,7932928714643804045465),(1257,508960089106333704),(1258,32439150157865),(1259,135255903486023),(1260,6510092336),(1261,328785314464317460),(1262,531457195314110505),(1263,117111747092643),(1264,99516876472440),(1266,134156256845861),(1267,5704687666),(1269,328785314934104084),(1270,436889299586457625),(1272,968378385771700377),(1274,75319768064036),(1276,4362584089),(1277,14610298737421724516418),(1278,9002984002601855787156),(1279,508960090381426720),(1280,9076626847213796114495),(1281,436895897998401561),(1282,1787965339506868230),(1283,35737148137504),(1284,1582208708279871308746537518120969),(1285,73752592523266994364440629),(1286,563012081197359145),(1287,391847256133091353),(1289,414377898519330836),(1290,74357719304142844427124758),(1291,508960089106317320),(1292,4169401049958951755801),(1293,1582191373794443236556237485244420),(1294,3691421732),(1295,67626139820052),(1296,8389484589),(1297,9002984002600916377748),(1299,436889300727308305),(1300,140203572158634),(1301,531454996156563478),(1302,5071181814282179479670321510105242),(1303,9076653868811560337447),(1304,8389607521),(1305,8389402683),(1306,6174711861),(1307,53332622581777),(1308,1148555360309231794),(1309,391843405828882440),(1310,14351864145614343290884),(1311,572025880072405054),(1312,531478088451285062),(1314,9297983254902872915992),(1315,8523849820),(1316,324298208920715280),(1317,68725651185709),(1318,508966138030923824),(1319,139100770697260),(1320,139104127500400),(1321,68725651447876),(1322,68725651120168),(1323,30240126902313),(1324,391848905669009433),(1325,50583374045252),(1326,534855083523314642449234862120),(1327,508967237542289425),(1328,140754603040958),(1329,1126034061355573426),(1330,572019279445549097),(1332,123151745458229),(1333,122602056810576),(1334,14831755317),(1335,866596112242180292797012377630),(1336,2576128491667288936085706539925510),(1337,999917878962176150),(1338,1153061709118423230),(1339,5704704053),(1340,14832083003),(1341,414377898519330841),(1342,4501537032620585689107),(1343,46733204037657),(1344,69827377856604),(1345,139101375668387),(1346,34636696854536),(1347,855785096552530070),(1348,1062971022390223012),(1349,434195),(1350,1787965339506909190),(1351,8670771450496058425507),(1352,32040186972370535933067268),(1353,8389304373),(1354,8389304379),(1355,64986773395797275392901240),(1356,328789163828887577),(1357,34088551882790),(1358,563017030879158357),(1359,67078128689202),(1360,14647012061240600199174),(1361,14610172622886114959366),(1362,1744450644276205706123557501714436),(1363,20771479569277307081933198623699615750),(1364,4686004453566807547935),(1365,8389304340),(1367,1130524467246309524),(1369,100063477383175),(1370,972894630654935133),(1371,97318457409695),(1372,247722721268752392),(1374,2535494342074613157976190023442438),(1375,1582191373794258791633498526580740),(1376,128657491853432),(1377,4169401049959085973529),(1378,1053962173263855674),(1379,35738087776281),(1380,6510207008),(1381,2576059158259343650326785458044932),(1382,35738289020969),(1383,130299711848496),(1384,1053962173263740972),(1385,122514613606123305572604533166443140792324),(1386,2150098839976533167854894152990724),(1387,7969822190145161576592),(1388,5704687635),(1389,2292174757820739162940200003551238),(1390,73751264213560903794311208),(1391,9297974263098257735804),(1392,116558433640501),(1394,292766415063457833),(1395,1053962173263904832),(1396,1053962173263806516),(1397,328789163828871193),(1398,1324083582100373543),(1399,38386272762113288078434310),(1400,139104127500408),(1401,114906549289008),(1402,572022030372397118),(1403,172882219932017626141809767078320173989894),(1404,131399223705648),(1405,9076667383459068944550),(1406,572010484828979259),(1407,53332018872345),(1408,1053962173263822902),(1409,4990076932854822215647017906151432),(1410,10846928736112460767240),(1411,1139541012483833908),(1412,2271892346101135253292025345753104),(1413,123315045777652445849600045),(1414,6174711875),(1415,475420963065122413234861973529),(1416,1677885447),(1417,609123930057148783290159931400),(1418,138546988892239),(1419,549471593488007187),(1422,99517816152184),(1423,62126769381408),(1424,6510313551),(1425,534855084482293098060597125175),(1426,572022027821768727),(1427,53332421550100),(1428,563017031214661709),(1430,53330676416537),(1431,508960088569225241),(1432,128657491853352),(1433,102816484884524),(1434,22541666254865),(1435,572022031445876783),(1436,9335183021914646380608),(1437,572022030372134943),(1438,69827176611919),(1439,128657491853384),(1441,1157564200911765600),(1442,9335119983066211516460),(1443,38386272762113288078303238),(1444,1058448727910678691),(1445,9076653869361651818659),(1446,141304291393633),(1447,141300130111585),(1448,73752444949314401467359357),(1449,4686004451915929427988),(1450,139103993102500),(1451,35738087710761),(1453,1157564200911495232),(1454,1008905833407053868),(1455,1067472970535247924),(1456,391847256132993049),(1458,819722210310119483),(1459,819754096349077556),(1460,328785315336847385),(1461,571992890763747369),(1462,1135035763589218428),(1463,26391030841349),(1464,62128917061673),(1465,684600474036674584),(1466,864785694038827049),(1467,62126769553449),(1468,572019279445581865),(1469,6510092350),(1470,1139510221728120856),(1471,240183944110109239443512786950),(1472,53332622778385),(1473,34636696854548),(1474,1139512972453347386),(1475,118479416146543790589607942),(1476,9335183038958687420629),(1477,16845348956),(1478,5704736821),(1479,309519166071412808453791957038),(1480,62126769414169),(1481,4353697344013394501654),(1482,1004372544080232510),(1483,3557179417),(1485,26391030816776),(1486,53332153114677),(1487,4686022498755535527998),(1488,38388006990269236795392049),(1489,508936997617082376),(1490,436879402505281544),(1491,8389304345),(1493,35736879570961),(1494,554629177676250378731163729936),(1495,1099008064605298861),(1496,67706708659224587333378089),(1497,135255903879334),(1499,855786745887121574),(1500,7010591510956178702456),(1502,508942495980642345),(1503,572025879401341013),(1504,69827377766485),(1505,23576045938032255156076560),(1507,328785314866995220),(1508,531457195313979417),(1509,9297974253752878801020),(1510,110621361583210181670862894),(1511,61026049794084),(1512,8523849813),(1513,53332488216599),(1514,9224480056518225862803),(1515,619044377583611965492944060579),(1516,99517815881848),(1517,6678496064539347533868),(1519,8389353557),(1520,11953868503918561370162),(1521,572024230268117079),(1523,4685909891718998056985),(1524,14499438109751106387972),(1526,3959857177),(1527,9076622342513851834518),(1528,855784545454334101),(1529,123616244075262640916799494),(1530,309519164853738530810278166534),(1531,973056536625236998775969464324),(1532,128654404575399),(1533,53330676531231),(1536,1135009372893569078),(1539,9335106465120168394810),(1540,4161200135),(1541,9003002018649834152084),(1542,37783101178434879249375238),(1543,4169292959168036372505),(1545,508960090381426753),(1546,7583834129),(1547,4169292948172920094745),(1548,572017632325853267),(1549,508967237542551600),(1550,11990680904179520684036),(1551,1582191373794258791636246970105860),(1552,1148552059492458679),(1553,2535494342074613157971242221117446),(1554,2576170576490284032236265043787782),(1555,9003002018649968648388),(1556,117655663714383),(1557,238717171549937672),(1559,9002984002601856040981),(1560,508960090515644448),(1561,9408668240540568068240),(1562,837760250198573100),(1563,5152341163862155053838420426391715),(1564,9003002018649834405909),(1565,10256632915856673923093),(1566,7859177766045600620608),(1567,2576145827663652890332513010057222),(1568,8389533803),(1569,21103644591356310488466182758950109190),(1570,12961311729172318836749695477174288388),(1571,4990002658265853808806547877462162),(1572,138003005087931),(1573,604180029024783564175887999026),(1574,2150175607069896720337866078683142),(1576,53330676359185),(1578,17614238560734473457059873699916021766),(1579,4353724369459785146409),(1580,119688268377364150849486914),(1581,64877494984711),(1582,8389402715),(1583,74356833860430607252635710),(1585,9261364524272049627323),(1587,391847256133115929),(1588,53332622319625),(1589,1459212463857246217),(1590,990910679572750469),(1591,9408839395470833500358),(1594,4362412049),(1595,68727060832301),(1596,130306759041171),(1597,6510256181),(1598,68725651185689),(1599,69825498669136),(1600,563012079385419817),(1601,68725986730009),(1602,968391031162069145),(1603,508960090515800137),(1604,563009333223923732),(1605,604169751974581130313514287252),(1606,959366237305086064),(1607,819684822552518693),(1609,963840147165290563),(1610,9224371956933029175443),(1612,116558433525781),(1613,109413689352324),(1614,64684615335991317232820244),(1615,572011034249224245),(1616,3579091715055656665105),(1617,4686022498751911182383),(1618,328791912003870725),(1619,69827377897517),(1620,436900847076089929),(1622,4686022498754461417503),(1624,864791745782644800),(1625,7822284272946888998961),(1626,1008905833407463520),(1627,9003002016999425630355),(1628,563012082338439193),(1630,1153061704890245231),(1631,9076897082984795431090),(1632,116561924366485),(1633,9076626847213796245663),(1634,9445872506202085826686),(1635,1582191376817016094064033738792966),(1636,73751264213560904868110469),(1637,76473192162267170082291764),(1638,9076667381809868628134),(1639,100617327509624),(1640,8265100711259184210016),(1641,14027366544),(1642,7969822186296669536388),(1643,864793387331919897),(1644,980486294030817753450192322605),(1645,118779396986073316868636678),(1646,508960089106333764),(1649,980477830443131674390876635142),(1650,69825498406943),(1651,391847256401567769),(1652,74356059205296692592320662),(1653,119988322805682997972582406),(1655,139100368535596),(1656,68726725288013),(1657,64079820677573586363383892),(1658,73752592523266994364391474),(1659,29140078239749),(1660,436871705521209361),(1661,572024230804963375),(1662,73752334255331460054949938),(1663,990909028023566469),(1664,163424407381511107640194809860),(1665,38387748713332559537995867),(1666,53332622934041),(1667,119988322805685195720671236),(1668,129756667871269),(1671,98960409002033),(1672,549471593689333786),(1673,8154415749262129758261),(1675,954846692409614360),(1676,138546988621889),(1678,8523522113),(1679,436884901003075609),(1680,1139516818797846552),(1681,9297717512833279008793),(1682,4362477613),(1683,53330676506679),(1684,29140078370836),(1685,9002835366218879410324),(1687,46734747377691),(1688,14832099453),(1689,17614096554156082120614530692296097798),(1690,4686004472810408820758),(1691,68725651382317),(1692,4686004472810408919062),(1693,131403183644839),(1694,68726725189657),(1695,53332622835729),(1696,609131788111892360949530804372),(1697,66498779198005707406909448),(1698,1153061708111552695),(1699,68725181620269),(1700,1153061709319676109),(1701,128657491927237),(1702,70730204146705235658973346),(1703,4169292952571235082265),(1704,9076897091780888453298),(1705,65289927187904619238072468),(1706,68727665000493),(1707,88518269870121),(1708,9224480056517957402771),(1709,75566940623005555088785586),(1710,572025876582506555),(1711,18777495598732707710884511605890203654),(1712,102262970908757),(1713,9003002018100078125204),(1714,9408979023553500029150),(1716,58034785530405502293712934),(1717,65289927304967419196825655),(1718,1008868445380943904),(1719,4169459609948582846505),(1720,68727530553389),(1721,5172633493308538213648956292317342),(1722,540494084201521177),(1723,6641336826624007897113),(1724,508946892819054609),(1725,75566866790984467414089906),(1726,73753109063630655013429452),(1727,508966136890007597),(1728,141304157175905),(1729,62126769496111),(1730,117659824758903),(1731,864757106736898089),(1732,102266795630628),(1733,17614096554156082120578501895277133830),(1734,309510702373001221809254014982),(1735,3557105699),(1737,1459208065542299669),(1738,4169459609948582699049),(1739,309519165554786870353447051317),(1740,2576158207668766957905804379308038),(1741,2292152471574858675216783537020944),(1742,21103887920845596092273190767329189894),(1743,37783101178434878443954182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc26f83671061 0x1fcc0f088f91762 0x20c41b888f683c3 0x7860f0881309be) (w 0x20c239dc3651061 0x21fc47b84df06da 0x4a456b41e183c2 0x1fcc64088f289bf)) (q (w 0x13123b3c1e11026 0xcec543476d81f6 0x1dc63b3883105d2 0xcec07c89391049) (w 0x17ea3bac7671062 0x28fc51084eb048a 0x14c429988df0d4a 0x1fcc102805b0d0e))) (q (q (w 0x1dd418a815902aa 0xe9408b841f013e 0x18dc3a4877106f2 0x1964409889d0f46) (w 0xba44d188f90c7a 0x1d9c41888f50676 0x18dc418424583c2 0x154c34443a58ece)) (q (w 0x20c408188df0a62 0x107e40981e10ece 0xe9420f8cb50629 0x91409282e90676) (w 0x219a122c7671062 0x9141d2c65f06be 0x9163b3883103c2 0x2fe469d842d1ae5)))) (q (q (q (w 0x22bc0d386ca883f 0x8644f88129083e 0x219c32783b1132e 0x182c32b865f018a) (w 0xba419d81e10cfe 0x31612287671062 0x154c062868503c1 0x34da062c81303c2)) (q (w 0x1e8c55e81a78a66 0x204c0f088c9113a 0x316062884d0fe6 0x154c0f083a50d09) (w 0x31443f81e11026 0x80a062c7671062 0x245c4334219846e 0x5dc0be810e848b))) (q (q (w 0x246c3098611175a 0x147c3428c4104fa 0x11b4101824d0d72 0x1804114829308ee) (w 0x8141078249141a 0x1e8c03482b715d6 0x3143e888c9113a 0x79c0f088130b96)) (q (w 0x1fcc3b3883105da 0x912087c8f3116e 0x20c440985cb05d6 0x204a0bbc1e10ece) (w 0x21fa0bec1e1139e 0x5f44338c0d06be 0x20c4464889d0f46 0x5f647981e10ece))))) (q (q (q (q (w 0xc5419c8b9110fd 0x3143e8863919a2 0x5dc08787671062 0x5f442688f31026) (w 0x43c69e88de821f 0x204c2e580c50fa2 0x1892087c1e111e6 0x23cc15b810f040a)) (q (w 0x1fcc06287d11026 0xba419c8314818b 0x5de0928996821f 0x287418080150645) (w 0x237a00ac2d7007a 0x1cea0bec1e1152a 0x5f443380c514d2 0x3d4395417d91be))) (q (q (w 0x34ca07acaa119d6 0x28745ef80911882 0x1e8c606424595b2 0xe960f088c9113a) (w 0xcec0818b5d0629 0x213417480c504da 0x5f60be8639074a 0x5f43e881bf1ad9)) (q (w 0x22743d18d9f1062 0x5f60f087f31192 0x232444e87a31b3d 0x3120f0c1e10fe6) (w 0x20c40be887f06d6 0x4408340c583c2 0xe4438c41078032 0x31606288f282fb)))) (q (q (q (w 0x1d720f0cb831959 0x15344cc8c6919f6 0xb6c01381e1012a 0x52418389210c26) (w 0x2fb407281c10602 0x25610f803d0116 0x19bc3368d4b1671 0x15fc0558c4c83c3)) (q (w 0x32cc47040ab8b06 0x1b8c0378a84874b 0x22fc1de8aa701d2 0x25541e3892916fe) (w 0x145c29381cd1592 0xd8c42f406f884a 0x107e0bd8300877b 0x10422a9cc1d07e5))) (q (q (w 0x8f44d045fb80d2 0x211416b8325119a 0x158c539810d025a 0x8f601e88c50926) (w 0x14f4462814d097d 0x117422d84ef0162 0x184c20f40b18c62 0x31459e857d1592)) (q (w 0x116401e8b150162 0x144c59040b188ba 0x5362758631184e 0x53446a852b0af9) (w 0x2b220a6c45d08b2 0x117422c857d083e 0x53446284d10c2e 0x53601e845d08b6)))))) (q (q (q (q (q (w 0x124417f82090aa5 0x13bc11e84d10c2e 0x2c446c814d018a 0x1e4c22e845b0942) (w 0xf41f4888d082a 0x170430188cc8163 0x117c22c861d0b3e 0x4b45158844829b)) (q (w 0x8fc0a68a73021a 0x13b401e82050482 0xb044d0414d8ac6 0x217c3678877119a) (w 0x2c5446c814d124a 0x224c422414d807a 0xa94306810d025a 0x158c4cf8d6506f2))) (q (q (w 0x8f632888d90d26 0x21dc59e86650779 0x534466823d000e 0x904181414d807a) (w 0x233430984a51836 0x117422f8b3d0afa 0x2304614814d018a 0x10341f480610162)) (q (w 0x116c2fd87c90822 0x263211ec03d08b2 0x35bc2ff857d16b6 0x11643178693119a) (w 0x2c82152c45d08be 0x8f415288d50a46 0x2304614814d018a 0x103403083e90162)))) (q (q (q (w 0xf42fd87c90822 0x2c63f5845b08b2 0x3120a6c6c30189 0x1af4062423d8d82) (w 0xef629e80c4854b 0x31220ac4ef0189 0x14fc062441f8b0a 0x117e29d80c488bb)) (q (w 0x312252c5870189 0x158406244bf8ac6 0x14ee2b380c489df 0x31229ec5650189) (w 0x13b406244818902 0x13a627480c489db 0x3120eec1dd0189 0x14dc06245358a6a))) (q (q (w 0x14fe2af80c48a6f 0x3120ebc1d70189 0x77c06241d583aa 0x76e0ed80c483bf) (w 0x3122a9c5930189 0x1634062455f8b12 0x158e2c780c48ac3 0x3122b2c58b0189)) (q (w 0x15d42b640c58b22 0x15b62ba856e8acf 0x150a27ac57509e9 0x15d427845438aea) (w 0x15be2ba86c489e3 0x2582006c08f0019 0x19143ab45758c8a 0x161e3218d348b0b))))) (q (q (q (q (w 0x11ea12bc64504ad 0x634554447b8c8a 0x64e33281928b13 0x1c6a2c5c6651945) (w 0x1914591458d8c8e 0x10ce0e084328b1f 0x26822c8c6450179 0x21dc1b8880b0576)) (q (w 0x22c4058882906da 0x2d42af4593919a 0x7740ae40b58ac2 0x180e0ee815882bb) (w 0x2eba305c69d0d8d 0x1d341f4880b0b82 0x116c22c840d141a 0x20a431b859311aa))) (q (q (w 0x22c43f588cd0162 0x1ee402e88028163 0x1434287862c88b3 0x141e283882a88b7) (w 0x2cfa286c01d1a99 0x164e336866f0bb6 0x814338892510b9 0x19bc6a585931146)) (q (w 0xdbc11345938cda 0x41c2ed88a30082 0x18bc1de84c71382 0x19b43378d4b0c4e) (w 0x1dbc3f280948c1b 0x4ec30689ed0162 0x189648f83bb05fa 0x18bc1e68a0b0f7d)))) (q (q (q (w 0x19bc6a586710c4e 0x1a3c2cf43cd8cda 0xbfc06b8205098e 0x352c313862f1256) (w 0x190e16c866d0cde 0x2e242758d9910c9 0x190c60388590efe 0x19b4338862f007a)) (q (w 0xf361e680b1123e 0xef430684151711 0x190c434460d8c5e 0x164c338860d079a) (w 0xf362c9862505fa 0x6c00e8013002d 0x18962ed859395ce 0x1040098541098d))) (q (q (w 0x190e337866d0c4e 0x1e241e6836d15d1 0x247c00d801d002e 0x19b43378d4b0c86) (w 0x15d440e468f8c5e 0x53c41783330a9a 0x7dc083815309d6 0xdbc306881f044e)) (q (w 0x19c43108629079a 0xc4c5c48643123e 0x189c3478541098e 0x18bc336866f1a96) (w 0xe045bb8832820f 0x41c0f08307103e 0x81448f86710626 0x1a3c2a084c701ae))))))) (q (q (q (q (q (q (w 0x19b43378d4b0c4e 0x3f409e41078c5e 0x24943ee4153843a 0x131c0a981070fc2) (w 0x814321868f0a82 0x352c33886270c5e 0x167a083c66d0cde 0x18bc6a581070d22)) (q (w 0x162083c66f0cda 0x19b400d801d0026 0x20f202cc91f0cde 0x340a58391119e) (w 0x13b412985530696 0x123401a887d1236 0x12ac30b84890916 0x1e0c438885712de))) (q (q (w 0x18f468e88751006 0x52e058836d01ae 0x54e43d8b6b101d 0xdb4084814b10c6) (w 0x188431483710d1a 0xc4433586710cae 0xfa421881eb03ce 0x167c223844d0086)) (q (w 0x247c08380590bb6 0x251c40741098c5e 0x1d0a0a5c87b0f9a 0x2940c585af0726) (w 0xd44f58b35028a 0x1a425586170912 0x1e0c43888570f82 0x52c22c8d1d10ea)))) (q (q (q (w 0x2ec07c837106da 0x247c08386710212 0x1642ed859f07d2 0x42605880d70c5e) (w 0x42448f8d1d0fc5 0x42408387ef06da 0x1f0407389ea8213 0xdb468e87e310ea)) (q (w 0x62c0a587ee8317 0xdb433f8001035e 0x62e5b5887a8297 0x54e43181530fdd) (w 0xd2c05d816715a5 0xd409e82e5069a 0x20f41c882df0e32 0x1e0c43888571006))) (q (q (w 0x18f468e87e310ea 0x54c058836d0862 0x195c1b6814b0676 0xfdc48f81070ce2) (w 0x176c2cf844d06e2 0x18a4084831500b2 0x2de447040598c5e 0x347443181098fde)) (q (w 0x52e083891f0ce2 0x52c410864910f5 0x54e08380590ce2 0x25c55b41e186de) (w 0xe4e07988628623 0x93410180d50279 0xd341a5822902c2 0x26b41c88327021a))))) (q (q (q (q (w 0x14242788562849b 0x5641d385a500a6 0x189c31483310666 0x9a2029c33d0c42) (w 0x8dc0398203011e 0x7ac2b184f102be 0x4a409681250a12 0x14e314833d00a6)) (q (w 0x9340acc0f31091 0x195c313862900a6 0xe4c06b844d088e 0x9341a081588667) (w 0x189c3148333001a 0xe4c06b863d0cae 0x19b4338868d1932 0x41c48f866b0cde))) (q (q (w 0x176c2cf83f702a6 0xe4a006c1e10c5e 0x19c4006815985b2 0x12ac431400d820e) (w 0x34180861705b2 0x167c1f481070ce2 0x2cc2006c62f0bb6 0x19b40f0cac513aa)) (q (w 0x177456886710cde 0x7400981eb0b3e 0x19b4317800d0036 0x39c4ed400d8cde) (w 0x936086812d0f76 0x1eec0ee836f00a5 0x19c46cc80e7029a 0x20b43bb88230cd6)))) (q (q (q (w 0x19b4574844d088e 0x2c406b88270cde 0x20b431e83e912e6 0x104c033893280a7) (w 0x2cdc59d8473081a 0xe4e27687ba8667 0x104c1fe806909c6 0xf363108627081a)) (q (w 0x24cc27383951729 0x13b40ae439587fa 0x16c03487bb067a 0xf3423b8395081e) (w 0x14c4178333049a 0xfa432b86210c4e 0x209c4168b370fba 0x14e338881f0c7a))) (q (q (w 0x35ac23980690725 0xff4201840d081e 0x161411485e50b52 0x1f74029881d064e) (w 0x18f431086271066 0x19c440f8153123e 0x167c41383f707d2 0x19b4574862f160e)) (q (w 0x41c02c800d0cde 0x14e01f8882801b 0x20d41b6800d123e 0x3cc36a4059801a) (w 0x220c16c836f102e 0x238c338886b007e 0x16408387f7123e 0x4945dc400d801a)))))) (q (q (q (q (q (w 0x89a02ccce9007f 0x1fba0a9c00f0032 0xb641028107060a 0x343ee86710fc2) (w 0x564183415d86da 0x814083867105fe 0xcf41974159801a 0x9361bc8391103a)) (q (w 0x2074201833d13a1 0x16bc2f282df0b52 0x19c114824d0d4a 0xadc3dd824b0486) (w 0x1ddc4118833182e 0xd405888270c7a 0x81432b86210c52 0x1ff4338881f123e))) (q (q (w 0x5644138107105a 0xdb40ae800d06de 0x57616c830482b3 0x56443588e3106a) (w 0xdb400682050ce2 0x8b45524159820e 0x93619389ad071e 0x272a0c3c0b1030d)) (q (w 0x2c450d43058162 0xe4e05889c88667 0x2b2a1cac0b1113d 0x2c436c43cd8162) (w 0x142605889fa87ef 0x1baa2d7c0b1157d 0x2c4044460d8162 0x190e05886ec8113)))) (q (q (q (w 0x1bd2324c0b10de1 0x2c439b468f8162 0x1a4e058874e8d23 0x106a35ec0b10dad) (w 0x2c42e8441b8162 0x1b06058895e8ba3 0xa0a361c0b1170d 0x2c41c642838162)) (q (w 0x1b160588af6871b 0x31521cec0b10739 0x2c462246c78162 0x1b3e0588c1e8d97) (w 0x338a36ac0b118b1 0x2c416346d78162 0x1b660588aa2858f 0x240a375c0b117e5))) (q (q (w 0x2c457746ed8162 0x1bd60588c248de3 0x1b9a38cc0b11845 0x2c43a146e78162) (w 0xb2605882c88e37 0x6da395c0b11229 0x2c450441b78162 0x1cee0588c428e6f)) (q (w 0x246a23fc0b108fd 0x2c458547438162 0x34e05880d28e9b 0x2fd23a7c0b11b15) (w 0x2c413847578162 0x1d760588b0884e3 0x10da0b1c0b102c5 0x2c46af44378162))))) (q (q (q (q (w 0x1dc60588cd88ecf 0x2dfa3bac0b11785 0x2c44b847798162 0x1e060588d968efb) (w 0x292219c0b10865 0x2c45c740a58162 0x1e2e0588cc68f0b 0x36623c8c0b11819)) (q (w 0x2c45a347938162 0x1ce605887388f2f 0x36320dec0b10379 0x2c400a479d8162) (w 0x9160588244802b 0x2523cfc0b11b3d 0x249441040958162 0x22023d0c2050163))) (q (q (w 0x21d40068205182e 0x26b459287368f47 0x1ea60928bee8f4b 0x92c11487a5107a) (w 0x1f044408b750486 0x1e8411088030f46 0x2ec00682050c42 0x18f4438867110ae)) (q (w 0x21d4441813d0fc6 0x19b4337891f0b26 0x215a2c9c14b02b2 0x249443140b18162) (w 0x8940588d1d105a 0x3410281070ce2 0x203a058c91f02b2 0x20b443187ef13aa)))) (q (q (q (w 0x27543f146219a3a 0x188442b88031042 0x2c42c9821d0436 0x41c48f867102b2) (w 0x1b4c1fb400d801a 0xef427f8d5a8163 0x566006862f1a92 0x56a2c9c5cb1501)) (q (w 0x1d5a0adcd63127a 0x6342e58601052a 0x1c8c2844621878e 0x1e8e1748a628f43) (w 0x137a3d2c0e51a51 0x16b42e844df811a 0x165c53e47ad8882 0x229c2cbc41b0e86))) (q (q (w 0x1ec601e85091542 0x1ed632684bf0d69 0x2723d4c6530f51 0x21220ebc1d703be) (w 0xe8c1d8887b0f22 0x1e623e4c79b112a 0x354c07c80ff046e 0x3fe174833b13a2)) (q (w 0x2fea3e8c2c10fdd 0x355c2b147eb86fe 0x6341be87568fe7 0x1fbc405cb1f16ee) (w 0x218c3cd889511c2 0x204e1b5887b06ca 0x204e409837111c9 0x5960b281670e85)))))))) (q (q (q (q (q (q (q (w 0x1a6a412c22913ad 0x1124062482988ba 0x11743a5482b8ac2 0x1d3467848318a6e) (w 0xdb44ec887a9083 0x1fbc409880f056e 0xadc526484591c2 0x2394459884d8b96)) (q (w 0x204c40787ef108a 0x7541db484591c2 0x158435a86b106ce 0x3429b84ef06da) (w 0x218c1b6818a876f 0x1fbc409880f06ce 0x62c65388e48317 0x62e4708813101e))) (q (q (w 0x195c43187c90f69 0x203c2e58685122e 0x20a23e4c8e11026 0x17cc3a588298bb6) (w 0x239400683b70d62 0x192c25f86370f92 0x2114276818b11ce 0x3fe42284ed01fe)) (q (w 0x218c1af879110f5 0xede3cd8895139e 0x298414d81fd04c9 0x1ac23e4c5d51452) (w 0x176c3a584ef15f2 0xe94418898b0b82 0x204c00687c906da 0x192c47088450c6e)))) (q (q (q (w 0x18021d2c18b11ce 0x273c15b8863197a 0x172c1db88490fde 0x3fc20183a511ca) (w 0x239c4708813101e 0xce443d40ff8316 0xadc0348b03010e 0x21ea1d2c6370fde)) (q (w 0x23823a5c86306be 0xede409880f076e 0x203c1db83a51091 0x239c32588e11026) (w 0x22cc07f87cd0316 0x2e441b6887a8317 0x3fc3e6818b11ca 0x3fe4708813101e))) (q (q (w 0xefa0c5c5cb0c01 0xdec00a43a58c42 0x1f2654683f6876f 0x3fc416879b112a) (w 0xefc1bf8b57182a 0x218c3f788e10582 0x18c41de869a9027 0xcc01883069063)) (q (w 0x217e4e788fe908b 0x2ae343865b0155 0x272433c03d1455 0x6c436740b98172) (w 0x6f42d780d9028e 0x3a44bf45af845a 0xbbc6ac48738422 0x179c35e874690ef))))) (q (q (q (q (w 0x15d42c28a0f0ab2 0x21fe16f8bc90722 0x222e07e81050279 0x28da446c3870bf9) (w 0x153430788938a9a 0x30fc21d84128c1f 0x15f244dc473190e 0x11c469f489d8152)) (q (w 0x4744d783210526 0x324c3548661121e 0x26643318c090996 0x8c244fc54d0c82) (w 0x104c39b806b0006 0x1bd436f870f0876 0x227c30680890b1a 0xc8414984710afa))) (q (q (w 0x46c30886630cc2 0x266435489af023a 0x19046048c93121e 0xe5f3854d0996) (w 0x134a238c3671709 0xb1a18dc6170636 0x110422186c504fe 0x7a43fa846b187e)) (q (w 0x324c1c3823115da 0x1c3c524848f0996 0xe6462d81e30112 0x134c3088be3072e) (w 0x135c001831b064a 0x7a62a681190c82 0x16d42d6827f0595 0xbc01585ef0496)))) (q (q (q (w 0x1a436789db1136 0x2f8c38b875f03d2 0x123c524860d0112 0x78c19286110922) (w 0x316c18d84d309ae 0x132c32081191926 0xe5c1cc83870a9a 0x1f413f402b8006)) (q (w 0x183436787170596 0xe1c39b824b1126 0x78e00183970732 0x7a62a688931941) (w 0x29242f785b503c5 0x135c308849117c6 0x132c649831d09a6 0x316c0f480890ebe))) (q (q (w 0xe5c1cc854d0c82 0x16c421b41e38006 0x31fc29486f50d26 0x324c26684090afa) (w 0x8c62a68c5b0996 0x2f8c0fa85b50bdd 0x8c426886110c2a 0x132c64980610da2)) (q (w 0x153462d80890ebe 0x17bc2da827e83eb 0x1b4308802317c6 0x46c16581f50b1a) (w 0x78c19282470486 0x22436f87170ebe 0xe1c0f486c30c1a 0x316c01583970732)))))) (q (q (q (q (q (w 0x19042a680030636 0x83c55c86d08047 0x15ac0f1c2410596 0x16342c38491063a) (w 0x1b0c1c3854d1492 0xe5c30687170dbe 0x15ec0bf41f58732 0x2042068185830a)) (q (w 0x3dc26685d318d6 0x1cdc01383250da2 0x122437b87210dd2 0x1bfc247816919d6) (w 0x61420940278922 0x1b3c019802f005a 0x17bc20c80270492 0x123c5f181e302d2))) (q (q (w 0x1bfc1fb86110922 0x2243af860d0e2e 0x186429486f4804f 0x1b4420481ef0afa) (w 0xc740f18b6f0492 0x9c26984d10236 0x1b0c306871703ea 0xe5c1cc8391070e)) (q (w 0xc6c62d84cb1926 0x2a40bf40278a9a 0x5a4017802d1a7e 0xffa016c6ff0da2) (w 0x123c01687271702 0x8b426984d70922 0xe44013860f063a 0x324c01580030732)))) (q (q (q (w 0x15343208c5b0996 0xae2d685ee804f 0x1bd42c684411951 0x1d7c0158be30c22) (w 0x9c0f480230112 0x324c00183970732 0x15343208c5b0996 0x132c64987928047)) (q (w 0x15f2013c54d18b6 0x179c61f8adb0a52 0x29242c68a411832 0x316c2658c93004e) (w 0x11e469f40278a9a 0x15340118027804e 0x190400183970732 0xae44e857e8047))) (q (q (w 0x9a016c9650f6d 0x15343208399072e 0xe01187f50006 0x1fba011c35f10d9) (w 0xce50e8027841a 0x20620a83bd1279 0x1b9a044c0fb0df9 0x541c183850db2)) (q (w 0x22843d387f5151a 0xae415583f681ef 0x5fe49787f482d3 0x1ac40cf85f50139) (w 0x193425f8561016a 0x117429b8962830b 0xec45c68868833f 0x23fc53a80f7109e))))) (q (q (q (q (w 0x13bc528898883c7 0x31ec47f8a6d03c6 0x31ec5a141e39a3a 0x78e00681e31a3a) (w 0x78e0f18a9311f9 0x2a340bc852d0db1 0x2b34503820d1a52 0x22843d387f51a4a)) (q (w 0x7d624b818083d3 0x86c4d480891569 0x2260f188e1040a 0x83e0ed81d50139) (w 0x167a118c21b1019 0x78c47086350112 0x1e9c54683950b82 0x8c421540899142))) (q (q (w 0x18b424b84b50302 0xfd41fc83e50d5a 0x1bc447f864f0112 0x3dc42781e9102a) (w 0x1e9c20a86350fea 0x2260f188e11142 0x1e5c15f82ad0609 0x276c1e383c1032a)) (q (w 0x22843d38bed1172 0x1f4c07281bf01ee 0x28c4044c7f50112 0x151c0e38930832b) (w 0x21a432783b10d6a 0x195c32c865f11fe 0x360407b884f032a 0x2261dd867f0112)))) (q (q (q (w 0xb7401282910161 0x92c12181bb05b6 0x24bc566820d1a52 0x1fd46928c51140e) (w 0x21a2058c8a10f4e 0x1fd437387eb06d2 0x71c4ec8b7b0512 0x22843d380b1102a)) (q (w 0x2492058c08911fa 0x3bc06e86f10d9a 0x31b400b81e70602 0x2fb43e984150102) (w 0x20c44348b4305b2 0x1e9c006846306d2 0x2c41de86311142 0x78c470808911fa))) (q (q (w 0x2e0c1824089902a 0x2260f480888163 0x4e207bc3870029 0x55c49e8d63067a) (w 0x234059863502be 0xf920cac4c119a6 0x140c2b340438086 0x58e172816283c7)) (q (w 0x7a60ee841502bd 0x24aa118c5730ac9 0x90623083b502e2 0x9fe1a48613069d) (w 0xab619d82e91a81 0x354a163c12d1271 0xb2e19d82e909da 0xc6e12182290f51))))))) (q (q (q (q (q (q (w 0x87440d87650566 0x18dc3a482050442 0x80c1ab8c368693 0xc54329823717e2) (w 0x1d9417486370676 0x18dc3a483490872 0xd263fd833b0776 0xc54102864f0e01)) (q (w 0xba419d86390206 0x8743aa434f8566 0x18b21abc7490442 0xd5c40c84970296) (w 0x18e418a834f0442 0x193c19d82e90206 0xd3e5bb88148297 0xd5c0928a8706f2))) (q (q (w 0x6a1abc33b05d2 0x11721c1c5db0baa 0x262c0fc801b09e2 0x13c415243838706) (w 0x21dc24b849d0706 0x15c09282ad0f46 0xc5418b8749043a 0x18cc1b882e90676)) (q (w 0x33ba02bc66b0c9e 0x27621c1c2c10566 0xdc44dd43959a4a 0xed622d8510872f) (w 0x18b21ffc19307ed 0xb7c0b144438b7a 0x180a03ec07d00f2 0x32c0a54163882a)))) (q (q (q (w 0xe041a740cb8776 0x32e1a380cb1036 0x13640f183bd093d 0x6451c81fd0536) (w 0x1ac40d682650402 0x192c53085f31452 0x6634c866d085a 0x2d120a5c5391379)) (q (w 0xb7c40041ad8baa 0xd3e317862c83c7 0xe0c2838af30fe5 0x167c2e081ad0e5a) (w 0x14941f48819054a 0x250c25585130a62 0x35c68e881b0912 0xb1c4084383862a))) (q (q (w 0x332421c87550706 0x1f6c22c833b05d2 0x200c68e881b0c9e 0xe0e31b87fc858f) (w 0x1f6c1c18357058d 0xb1e3fe880308b2 0x20021abc2370ea9 0x32e3ed83670196)) (q (w 0x25f21c1c21d17b5 0x1f6c06587b9037e 0x1ff4163880f1006 0x24f419a84148197) (w 0xc541c18a470a26 0xba419d81030c72 0xe0a22cc80f0ffa 0x116440d837502ee))))) (q (q (q (q (w 0xba419d8103062a 0x1ff4163880f0c72 0xc12163c0cb1032 0xa2403482bf150a) (w 0xd1c3ed83c713f2 0xc5c3b981bf06ea 0xb1c3dc88030196 0x133c2fd42bf9012)) (q (w 0x36423f84370e36 0x27ac0a385330f5a 0x291c4db8bab078e 0x6fc489851f010e) (w 0x205c31e88050ee6 0x27e41c4838b00d2 0x206440182bf062e 0x202416387b90196))) (q (q (w 0x25c51640cb8fb6 0x18b215fc135019e 0xefa163c4930caa 0x309a21bc2950516) (w 0x87c036445989d2 0x1c7c3928a3d0dca 0x82421e840b07e2 0xa5412186010c0e)) (q (w 0x6343e488450522 0xfc658f80a116ee 0x24ac1fb80dd19d5 0x2ddc0c68b57124a) (w 0x32c3ed8b1f0142 0x11863b988051006 0x128c24384d51021 0x19dc17886351842)))) (q (q (q (w 0x203c07986aa88c7 0x1b4437c811f08c6 0xfc440d84091516 0x181c5b78801100a) (w 0xa441218209052a 0xc5c3b98461060a 0x2ddc58f80a1031a 0x1f6c401803d16ea)) (q (w 0x13da08fc8090196 0x87c59780690da2 0x90c5b78209023e 0x11841828291052a) (w 0x2dd418b88050ee6 0x2c7c0508b77031a 0x1bc43ed80cb1006 0x32c3ed88050ee6))) (q (q (w 0x2a2c065411f9006 0xc5c40287731a02 0x2ddc12482911736 0x2dd408f824b0422) (w 0x205406587db1006 0x47e68489248197 0x147c5468c410a11 0x1a142e0811e87e3)) (q (w 0x10266a5811f8cbe 0x102440c86bf1a91 0x203c21184210196 0x1dcc1f887da8813) (w 0x206440a8431100a 0x32c204880106c6 0x12ec1f282848813 0x18d408f8c4b07f2)))))) (q (q (q (q (q (w 0x206432f830101ae 0x108624a82d90c9e 0x14e467a83f90ab9 0x125433a84210c62) (w 0x108616c864f15a2 0x32c1d486bf14c1 0x35143c0823c8847 0xfe41f28985090e)) (q (w 0x19cc2118819023e 0x193c06588050842 0x1e7c40c411f902a 0x1f6c08f880106c6) (w 0x32c40788050ee6 0xfc208fc409102a 0x19ec33c8ad10862 0x206440287731002))) (q (q (w 0x87c56a44098fb6 0x13f420a8d110f72 0x8242e487b10a2e 0x245c6258c410422) (w 0xb6459b89251306 0x1dcc40c87db0812 0x189c30d803d100a 0x2002204c00d0cae)) (q (w 0x1086065892506c6 0x1ee418084151871 0x20045f6849505b2 0x53434d8363035a) (w 0x2022211c631077a 0x64c32182331af2 0x336c104870b0b16 0x1dcc18080dd0fb6)))) (q (q (q (w 0xb6401e8317100a 0xbd431644619036 0xbc4230880088c7 0x194c21086310c5a) (w 0x2022210c81b0812 0x108424988110f26 0xf440287730846 0x47c40d84090196)) (q (w 0x1a43dc4421901e 0xe412381e91012 0x11d445182050082 0x1f6c3aa83f91a72) (w 0xcc41148237021a 0x121c065803d065e 0x128c408862d092e 0x50412344238c6a))) (q (q (w 0x1d541fc88a3040a 0x125c114823708ea 0x7bc1ac86f28283 0x200464f89251256) (w 0x17e42dd85ab06ba 0x33c09a8a15012e 0x1ee40a08337021a 0x2044211833d0fb6)) (q (w 0x18b42518487092e 0x32c40b88050ee6 0x206c20486351036 0xfe467e8982812f) (w 0xbcc17887551002 0x206416a862b05ea 0x194c04b40cf8c6a 0x108440c880f019e))))) (q (q (q (q (w 0x24aa04bc815023e 0x20143b989251b3a 0xe8440082d9007a 0x25c40d80cb06f2) (w 0x2cdc5384097823e 0x2d427488151022 0x28cc2d685130882 0xf2c40c89b70d0e)) (q (w 0x27c402877306da 0x199435385470d4a 0x203c1bc88170c7a 0x206c1d08801022e) (w 0x25c3fe80cb0752 0xe40928754819f 0xce451881e902c6 0xd7c400865f101e))) (q (q (w 0xc4c065836d1032 0x1ee201cc0970ffa 0x8140fb803916d2 0xe63ed88090452) (w 0x43c08280fd06ad 0x1ff440786390072 0x2bea01cc0cb012e 0x1ff406780390ca6)) (q (w 0x24ec01cc0cb012e 0x20641af88010cbe 0xe204bc0cb06da 0x2a4c40c40cf81e6) (w 0xc0416c880106c6 0x1ff40658039019e 0x33ac3ed4039812e 0x32e006834e812f)))) (q (q (q (w 0x33e1af8a951001 0x174208fc9210ff9 0x1a2c529865b087a 0x1e44298893b0a3e) (w 0xe43ff88050ee6 0x197428441359006 0xd7c40041418cb6 0x33e067813483df)) (q (w 0x20143b982451029 0x33c3fe80390ffe 0x164449240cf8fb6 0x117c29a8ad0826b) (w 0x35c081811e83ef 0x358c08fc0390ffe 0x2ddc3ed42458c6a 0xedc1cb87fc848f))) (q (q (w 0x9bc35f88011006 0x192c2cc834f1316 0x20143b984c3082a 0x3431880390ffe) (w 0x98c514434f87f2 0xe5c3fe83b71002 0x262c15286bf1006 0x12543aa81ad1a96)) (q (w 0x1ffc4028773092e 0xd3c1fc86310072 0xe1c1234263823e 0x6b434d814d1006) (w 0x206c001841504ea 0xe43ff811f04c6 0x205c40a82451022 0x1ff2123c00d0c62))))))))) (q (q (q (q (q (q (q (q (w 0x98e1028383143a 0x131c0d684971146 0x18c4123811f138a 0x1ffa123c0390ffe) (w 0x1e12131c03904c6 0x170452685ff0516 0x125c23982630b3e 0x201426084c7082a)) (q (w 0x91c40c8815023e 0x1e4440142638c6a 0xe43ff88050ee6 0x7740ca85528517) (w 0x65640a828b07aa 0x1cc04681db05a5 0x1ce01c819502b6 0x206c51481fd0535))) (q (q (w 0x12cc3aa80730006 0x1ffc2018811092e 0x18d440b811f0072 0x8ec14d407387f2) (w 0x1054001881b1452 0x1ffc2cc80730986 0x91420188110072 0x205c1238819023e)) (q (w 0x2002039c2630c6a 0x192c142826f1466 0x25dc20a80031036 0xfe40398d4b092a) (w 0x914408863504c6 0x205c01c87ff023e 0x302a039c2471032 0x8ec514411f8c3e)))) (q (q (q (w 0x20520adc29b0b32 0x193415183fd19ba 0xfa401c807309ea 0x8f435a41958cea) (w 0x283c52c83791006 0x9bc40080390ffe 0x1cc3dc828505aa 0x19d424a84ef0c6a)) (q (w 0x18d44bb84e91022 0x18d44bb81950c96 0xc043fe419587f2 0xb54066875505da) (w 0x65406b864b0c5a 0x12541fc86350cea 0xe450787fe819b 0x7c402f8332832b))) (q (q (w 0xff41a989b3081e 0x151c28884e702c2 0x1a94353810d0526 0x19044028323064e) (w 0x6544088665102e 0x200401c87ff0722 0x58616a8629059a 0x103403484730fe9)) (q (w 0x139c27483fd081e 0x4342a3881109c2 0xe444d68575032a 0x1ffc03987b905be) (w 0x312431641db8072 0x58431a81db1002 0xfe424a80cd1036 0x58603987b907d2))))) (q (q (q (q (w 0x20420edc937149d 0xb7c1c881950ca2 0x1cc3dc80390ffe 0x6540ed8800832b) (w 0x1cc3dc80390ffe 0x6560b080cd1036 0x104c2c484770e65 0x1904034847b028e)) (q (w 0x1f6c40b80390ffe 0x4644db85c30b92 0x1ffc27c86511022 0x20640b083e90072) (w 0x352c066881b032a 0x1ff2066c0730f72 0x1ffc1af8161926e 0x33440a41958072))) (q (q (w 0x76e2f1859e819b 0x654401838713f1 0x1cc3dc80390ffe 0x2c7c02881b683e3) (w 0x1ad411e87db1006 0x319c43383790522 0x1ffc08c88050ee6 0x306a0fec8150072)) (q (w 0x17943ed88150726 0x151c0cc8a1503fa 0x319c43384d30452 0x46440d86410ee6) (w 0x205c01c87ff1022 0x7f640d8677068e 0x18b2122c88f0ea9 0x414122426385ee)))) (q (q (q (w 0x33d2122c63501fa 0x9143fe828b85ae 0x18d401c87ff098e 0xe40b087fe848b) (w 0x1e440ca880282c3 0x167c0d68819102a 0x125c24a8161085e 0x1dcc0f8881b048a)) (q (w 0x1ffc03987b9100a 0x58606686350072 0x4640a280690fb5 0x167a0cac0390ffe) (w 0x35c2638497085e 0x11644088195127e 0x18d403987b91462 0x200440c865f019a))) (q (q (w 0x2b1c40140cd82c2 0x1cc3dc80cd06da 0xe43ff81611002 0x1cc5f687b8819b) (w 0x58440080cd0ffa 0x17c0328332819b 0xc9407185ae80bf 0x5860a282df13ba)) (q (w 0x11cc0cacacf0b3d 0x124c2758a72848b 0xa8e2dd85a88537 0x1ffa169c497085d) (w 0x1f6a199c039084e 0xcce19988150582 0x20021a7c3f90ea9 0x6b21a9c333149e)))))) (q (q (q (q (q (w 0x24dc3dc82470a72 0x6b601c87ff06a6 0x1a6c28989ff1011 0x20c440a81c70c62) (w 0xccc4008671035a 0xd4e08184c0835b 0xa940e38b1f0fb5 0xe43ff83871036)) (q (w 0x20143b98015035a 0x200452780390ffe 0x66a0d6c80f0666 0x45608a82570aa2) (w 0x293a0cdc1ad1029 0x200401c87ff14ee 0x16c20cdc19b0666 0x1e4440a41ad8b66))) (q (q (w 0x124c27484c284af 0x20143b982568667 0x66c40c80390ffe 0x1cc07287b88337) (w 0x248452385131012 0x200a12bc0390ffe 0x1644400819b06c6 0x206416b88050ee6)) (q (w 0xe43ff892104ae 0xe43ff82d705fe 0x1ac42398a6a84af 0x1afc32585f3102a) (w 0x144c335819b1006 0x14e42a08ad1077a 0x248407287b9048e 0x95c40d80390ffe)))) (q (q (q (w 0x25c36a42479012 0xb5c17f88050ee6 0x206401c87ff1882 0xfe41374097848e) (w 0x18d40fe84a3112e 0x1cc3dc881b0c96 0x197c40086110cae 0x36c06b8257012e)) (q (w 0x206449080730f72 0xe43ff8809048e 0x319c25f8810812f 0x29842f983790d62) (w 0x25c11e80cd0ce6 0xe43ff80730f72 0x192c404819b1006 0xd3a04bc2571036))) (q (q (w 0x18b4451888f05f2 0x195c2e086351512 0x260c343868b1002 0xbfc10280970a26) (w 0x206401c87ff05ae 0x95c40d864b048e 0x78c5074097902a 0x66c40183790746)) (q (w 0x33206dc0390ffe 0x13ec43f40cd83ee 0x20042e481e38aea 0x19e434386851036) (w 0x190440286570ce6 0x7de01c87ff102e 0x17240f181f11001 0x19044028a47136e))))) (q (q (q (q (w 0x1cc3dc80390ffe 0x66c401836d1032 0x205440b80970ffa 0x8f453041e39012) (w 0x6120f8c19b1006 0x7c406d881109d2 0x7dc0f1881b047a 0xdb440c80730f72)) (q (w 0x1ff44048815019a 0x1ce0cd8803012e 0x206c40083a303e1 0x144c3438a470cbe) (w 0x3341b6881900e6 0x25c3fe819b1006 0x28cc0f740739012 0x1ff4039819b1006))) (q (q (w 0x7044ff4073812e 0x1cc1b68818819b 0x66c40180970ffa 0x66c1b6880280e7) (w 0x6e41cc8114812f 0x25c067881881b7 0x1ff204bc073101e 0xe43ff809714ee)) (q (w 0x261201cc073101e 0x11dc30440739892 0x33e1028c16812f 0x45640e8003105d) (w 0x61646e80031091 0x192c2d481ff0509 0x306c20685e507fa 0xfe41f48b4d08e6)))) (q (q (q (w 0x21f20cdc4c710ea 0x13a41c887c1141e 0x130c0cd8967082a 0x5f20cdc2df0c62) (w 0x56c443417d8cca 0x624201817d02b7 0x10bc2cf8d4b07f2 0x18ac2498497092a)) (q (w 0x18c418b86410336 0x8dc15182028337 0x352c1fc81890806 0x125c24a842f0b3e) (w 0x6e617486230926 0x66c41e86310f46 0x66e44087e316ea 0x221c4b3864d1939))) (q (q (w 0x20f20f1c63b02fa 0x12e431681e30f46 0xc343e087890b3e 0x40c07e8105187a) (w 0x18c4238819b01ae 0x66e34a868d0d2e 0x78e3e087a50fc5 0x171435182910aa9)) (q (w 0x184c352806708da 0x179412586070c02 0x8345ba892f1ad2 0x8dc3f185a9151a) (w 0x105463687890ca6 0xe43c981e30102 0xf443887830c62 0x17142f841e39042))))))) (q (q (q (q (q (q (w 0x1d6c30386090526 0x1f8c5468b751ad2 0x208443887830072 0x259c440887508e6) (w 0x1a5c43e840303c6 0xb1c0cd888110ea 0x20f4178868d0c62 0x1f8a0f1c19b06e6)) (q (w 0x20840f181ef94ae 0x17c20cdc0390336 0x181c0868761135a 0x2dd44ee81570d1e) (w 0x6bc0da81c500b6 0x27fc20987c1005a 0x19043c18473019a 0x11c4196888110ea))) (q (q (w 0x20c401c81ef1042 0xfa446185ab0a26 0x18c434d84bd0976 0x21f2016c59d001a) (w 0x7e425188870006 0x81450e88210616 0x1a6c461802d0b3e 0xb600686311062)) (q (w 0x125431a8599098d 0x55e2ea85db15ce 0x21f408c89db0fc5 0x18b432887c110ea) (w 0x35c0068103061a 0x176c573849502ae 0x55e31a86990baa 0x16640ab828b1041)))) (q (q (q (w 0x2b9c24a86990c6a 0x20820abc5d50bb6 0x66c06b892106e2 0xb20f1c69b098e) (w 0x230c34b8a8907c6 0xe320f7c49702ae 0x8a454d86cd1af2 0x2b9c3698a8f143a)) (q (w 0x277c10d888101de 0xb64545830103ce 0x120c42b88210f12 0x66c136836906e2) (w 0x125c24a81ef0d36 0x21c43c186350c56 0x7be43a8157001a 0x19c0f8c38d1535))) (q (q (w 0x104c3f18a8d047e 0x1f0420a8d8908e6 0xfa406b80e50986 0x208444081e31242) (w 0x66c1b4837110ae 0x21c43c186350d36 0x21d40ab800d062e 0xc0ad41e383de)) (q (w 0x56e18b887d0806 0x221c1fe854718dd 0x11cc2c8840d0afa 0x2874382815b1102) (w 0x18d42cf83e90976 0xef428988710f06 0x215c16c88c310ea 0x56c1028a1c82b7))))) (q (q (q (q (w 0x9b41b483711042 0x7bc0f18697005a 0x84c17f402d82ae 0x1dc43428d070c26) (w 0xd34172816482af 0x13a46b5415b8cca 0x1234245874283c7 0x145425341ef894e)) (q (w 0x6ec0e7864283ef 0x160c27d85808377 0x7f664287f083f3 0xfda0ffc4e91281) (w 0x51a08ec6d3023a 0x2a603284110152 0x91e1ed87a107e5 0x95e1b0836f10d9))) (q (q (w 0xe20f1c49303c5 0x79c36d426f86de 0x150444b42858d22 0xa8e1b480388517) (w 0xadc163c3610071 0xd5e02e87ba869f 0xae67d802b0c85 0xd6616f83911361)) (q (w 0xa40508991048d 0x1c9c20089b30822 0xa623986930d82 0x1a0a050c5271651) (w 0x20ca1b0c5171a06 0x1f7456682b30c42 0xdce41088230eee 0x147c3a687cb0d21)))) (q (q (q (w 0xefc15c8a210d1e 0x1f3c02e88dc8573 0x197442086c68707 0xe21c9ca210e72) (w 0x4640a3421b8436 0x289c3474399839a 0x1c0c0e843d58aa2 0x14d457441d18c92)) (q (w 0x10465b987b68813 0x1efa210c3710071 0x175431244238482 0x1e8c0dc8495087b) (w 0x1efc48480388883 0x1ef43e9836706e2 0x345c31783bb0882 0x1b641058a048883))) (q (q (w 0x241c4ca83890f16 0x108a230c76b0f86 0x1eec230803906d2 0xda600687d30882) (w 0x1f5c211cca70fa5 0x1d5c3e9444186d2 0x1f5c3b587c30366 0xd943dd446186d2)) (q (w 0xe43b587c30de2 0xe043df87b70882 0x17f21c0c4610782 0x1f0c1c083898712) (w 0xe21b4c3690fae 0xdac01c438186ca 0xe2220c9cf06d7 0x18dc2cf82218442)))))) (q (q (q (q (q (w 0x74a230c5c10b96 0x9c223cc53708ba 0xdec1e08427014e 0x18c40a540a785be) (w 0x158c30286b68297 0x265448381af06f2 0x177401c42718576 0x74c277827108ff)) (q (w 0x11e434d85c10bb6 0xda448f87d90fa6 0x13fc3ec41d38f82 0x74e0e987c106d2) (w 0x144c1de8a350f99 0xaf404b41d383a6 0xaf64ea87b684e3 0x11e62af80b50909))) (q (q (w 0x1efc1b782bd0071 0x154a0e9c1d306c6 0x18bc0e942bd8902 0xda43e041d38f76) (w 0xa940a687d9091f 0x12e616f86188923 0x74c25dc36916f9 0xdc40e944cd8922)) (q (w 0x241c3e044cf8922 0xe424881d306da 0xde4268c7d3099e 0x1efc1bd84d089ab) (w 0x74c1b687c106ce 0x48c00044d78922 0x6bc36c86fb1876 0x1dac3e68987078e)))) (q (q (q (w 0xdf40ac87d50f9e 0xaec33f84d106fe 0x1ed435a84ef0a8e 0xd9c3df864b09aa) (w 0x133c01c836d0f82 0x133448f87d90fa6 0x74c26b87bd05d2 0xa4418240018922)) (q (w 0x56620880008247 0x1f041b18d210f7d 0x7d4231415982b2 0x104615b803883a7) (w 0xdbe1b7892f0071 0x17042ee84110c01 0x118e53785808823 0x20b2248c69f0071))) (q (q (w 0x177c4b144cd81fe 0xdec4cd44cf8bae 0x17340b2835089a3 0x19845cf416584e6) (w 0x321c3908d9284e7 0x24c0158b2703ee 0x152c33184170c7a 0x7ac262402b8916)) (q (w 0x65e0cc819683ef 0x3142b084490909 0x20cc04488808333 0x11262768560882f) (w 0x502245c0030865 0x238226ac5cf1a0e 0x9dc34244d7974e 0x9de0348b690492))))) (q (q (q (q (w 0x136602e836d1101 0x23f215ac0630569 0x135e47084d709b2 0x21a43fa8ae5109d) (w 0x86226cc8810072 0x15c5ea801f0626 0x192c3198a510e92 0x30cc047826905d2)) (q (w 0x13fc26c82e90676 0xd9c152800d0d32 0x67a26cc36d06e2 0xdc426c898b0032) (w 0x23fa00cc633054a 0xdb444080191a3a 0x6626b87d311c2 0xdb41b889bb1101))) (q (q (w 0x28cc434419f8032 0x358226bc35f06e3 0x21a226cc8fd06be 0x9e21b2ca9506ca) (w 0x37c0bc828d0e9e 0x351c56687191556 0x34945ef8a21140e 0x136444083650072)) (q (w 0x23f43fa88a10f4e 0xe20bcc8e1033e 0x88c01c419f859e 0xa3613683768447) (w 0xe2167c26d06e9 0x177c01c43658bc2 0xa06140803886eb 0x99a134c26d04d1)))) (q (q (q (w 0x9b4168426784da 0x89e136822685a3 0xe212dc25b0071 0x176401c43778bae) (w 0x97612e803889b3 0xe212fc25f0071 0x9b414b425984b2 0xa7614e8038852f)) (q (w 0xe227bc26d16e9 0x277c01c43e387c6 0x13f6541803889f7 0x34ea215c42b0071) (w 0x2a3c01c44ff84da 0x145e63c80388a07 0xe2293c26d161d 0x9b413245298e5e))) (q (q (w 0x114e136845284cb 0x14320a9c26d02a5 0x322c01c450d84da 0xc4613683108a5b) (w 0x76a241c4830071 0x95c01c41db84da 0x66e136819a84af 0xafa2a8cb5f0071)) (q (w 0x133c01c426d84da 0xafe25081788073 0x4c267c0490f89 0x11fc2cf45558036) (w 0x37c254455d8442 0x2f4c5c9448d891a 0x9742df455f85be 0x155600e855484bb)))))))) (q (q (q (q (q (q (w 0xf430c85b71a21 0x174459456585b2 0x17447245738f8e 0x1bac1c9457b8fae) (w 0x15fe16b884e8727 0xb222c3c1f5098d 0x27ac0a48b8300ca 0x135436a40658512)) (q (w 0x55e0ab8a211a0e 0x2fc2164c21b0921 0x2d5c32144918742 0x310407a850889ab) (w 0x24656c8bdf0122 0x3d632d85c31539 0x163656682b30c41 0x3f40828049015d))) (q (q (w 0x18f459b40498206 0x16461528830815f 0x13121d2c2bb0749 0xb4e31a810f05a6) (w 0x55e10f8cf702ad 0x80a2d7c2ed0c59 0x534418425b84b6 0x80610082648b63)) (q (w 0x1f5c4778ce710d9 0xdb45c8888684cb 0x16ce3ec88ff0842 0x108443784d11599) (w 0xd2442a87fb06ce 0x13462d9836d110e 0x281c4e182b30725 0x134442f89048727)))) (q (q (q (w 0x16ce1b5835f10de 0x22b43d9879111fd 0x134448285b3110e 0x1f6404388fe89a3) (w 0x221c26888550692 0x23fa1a4c7fb0b66 0x20e445687b30f3e 0x26c15144d18692)) (q (w 0x1b645ab829110de 0x1ecc5468b77163e 0x24141a48839115a 0xd8c43745b389a2) (w 0x9bc1a4883913aa 0x134448285b3110e 0x172c526434991fe 0x8d412c820289a3))) (q (q (w 0xd261a487fa84b3 0x1d6c1fb85f114bd 0x16de102859e8b67 0x8b44bf813f10cd) (w 0x1624618413f8412 0x1c4a0cbc03d032e 0xc3f8441b8836 0xf040d982b88b7b)) (q (w 0x24e43b142b99386 0x176631b8adc8baf 0x53c2eb45dd85d2 0xb3c11045d781f2) (w 0x176402b831502ee 0xba431b87490bae 0x175e4cb834882ef 0x17722efc9cf0fe9))))) (q (q (q (q (w 0xf041bc8331024a 0x119c1a4864f038e 0x119e1748103082a 0x34741a483bb02ed) (w 0x29520bbc4670fde 0x177c1b544678a62 0xdb43fc835f0fc2 0x2f5c3b145dd8fc6)) (q (w 0x15c3a486b501f2 0x1f7c1bc82e90c9e 0x1fd46928909077e 0x18cc265805d0f6e) (w 0x34741a482a5001a 0xd9c3f084a10bba 0x17741ca84670ff2 0x119e54a87e080af))) (q (q (w 0x15c21083810ff2 0x29541c0846680af 0x2972233c7f90a62 0x1fc4174833b02ee) (w 0x177e48487f482ef 0x1743db81770fbe 0x119c21083670fc2 0x1fe202bc5dd00ae)) (q (w 0x1fd20bbc3971466 0x1fe41bf837d0eae 0x34aa1cbc76f0fca 0x29a075c33b01d6) (w 0x105407587df0f22 0xf043db81af0206 0x1fe4167839713f2 0x1fbc31c876f0fca)))) (q (q (q (w 0x5dc1a383bb00ae 0x29c2ef8420814f 0x20419d85d881d7 0x18e45c887b70206) (w 0x15c3f787f505d2 0x1f7c053842102ee 0x34944a240a781d6 0x5de0928cd481d7)) (q (w 0x40c19d87490bb2 0x1fbc31c80eb0f6e 0x1f841c082eb00ae 0x192c1a44397814e) (w 0x1f943c887f48783 0x1f841b387f90ede 0xe5e1cb87df014e 0xf1c28f81a70e55))) (q (q (w 0x2aa15cc2b9070a 0x276406182ab0b9e 0x13ac0e3852b0fe2 0xe5c07587b7082a) (w 0x1f841b383810ff2 0x1fbc3b787e5014e 0x213a02bc5dd00ae 0x29e41e8849000e)) (q (w 0x20da055c03d16cd 0xdd400940c386e6 0xf4322881c8557 0xe16426888086e7) (w 0xe5e15984f71101 0xe1643a83851109 0x20ca233c62b024d 0x22f227bc827109a)))))) (q (q (q (q (q (w 0x30ac3fc45d988e6 0xaec4df45dd906e 0x1fbc64088e08577 0x9e01382fe8bbf) (w 0x17864108d131109 0x1766303818b0bb1 0x21f21a7c34f15f1 0x15cc43a43838706)) (q (w 0x14dc22e8ae68ae7 0x1f8c02e87ee8bc7 0x10543188d7c8bdf 0x101c49745f5877a) (w 0x17f640e87df0bf7 0x6740648333026d 0x94412987428193 0x6761c88ce6826f))) (q (q (w 0x94607380e51059 0x106a224c53f0891 0xd2c1a6825502ce 0x9562bd888482cf) (w 0x271a1a5c3910b1d 0x26121a6c63508be 0x252c288441b87ca 0x8dc281453f8a7e)) (q (w 0xb5c09a892a8af7 0xec30f8a22826b 0xcf4282815f0682 0x119c1a0403b8202) (w 0x17d2233c03b03b2 0x163e41885db0baa 0x105a301c2f1197d 0x19bc3d1460582f2)))) (q (q (q (w 0x1f3a306c639092a 0x116c06a8125025e 0x33a224ec49d0ca6 0x214a307c1250796) (w 0xcb230ac8ef0006 0x18860818415067e 0x16fa311ca5111f9 0xddc241423b8476)) (q (w 0x18ce66783408c4b 0x18dc31dc2211a55 0x40c49d88e28c93 0x2404599886b0cbe) (w 0x140632482fd0a02 0xe04435837b095d 0x220c47d850110a2 0x14d4261437b86d6))) (q (q (w 0x2c5a257c495082a 0x1b04369825305ce 0xa94118425387ee 0xae28a802a8463) (w 0xd22173c0310a41 0xa441fb44bf897e 0xa4454c80f08a03 0x14439e81b7086e)) (q (w 0xb045bb8b1f087e 0xb6454f4051816e 0x190a0dbc03d0cbe 0x2e0c14482150e0e) (w 0x27e41e38995060e 0x2dc0df80e5010e 0x228400480050f0e 0x4241b38862800b))))) (q (w 0x1bc4416400991ca 0x2644a879b0012 0x1fba084c25f0b7d 0xe2c3ab40098012) (w 0x1e6c1c487d1077e 0xeec3028009112a 0x13 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139098422247448),(1,572023679639806007),(2,36838002040857),(3,69826572361793),(4,116556756058177),(5,13540207406371123019780),(6,2072827),(9,128657491853445),(10,2435262985793991778310),(11,9334782164709875376193),(12,1139527266104901728),(13,128657491853459),(14,128657491853475),(15,89070240825456),(17,1135013221117165626),(19,954809304048091181),(20,1393950400152250771268359146093710458164068358),(21,38387859393790404322828294),(22,9335011873578899996727),(25,954809304182333485),(26,382846103521140741),(27,7969822190145161576581),(28,130306758541356),(29,65289853441460719838240901),(30,974901),(31,57430765657756865496383608),(33,108314177724565),(34,108312969625746),(36,959366237305086017),(37,5369307143),(40,34155696476248739510820889),(41,12885942392),(42,508967238280519721),(43,1482792),(44,4989950664784240738847744404258936),(46,5704785945),(47,180759195041038193900940091401),(50,2271810633897112391027837922082822),(53,9740061028098951421956),(54,9740205143287027277828),(55,20771479608897131363897835415444717593),(57,9076757466447672205490),(58,10201669764),(59,10201727113),(62,314456719542172238963349233670),(63,737846418409550579635088367650),(64,9335151496714368737376),(67,62126769381401),(68,7516725301),(69,53329870921750),(72,37783101209960075835547654),(73,4686022498754461663263),(74,38386973738387539285450758),(75,508966136420106257),(76,68727060832333),(77,508935897971236902),(78,11678236816),(80,563017031214702669),(82,180759195041033694149603393540),(83,954868686333665334),(84,328801257382920209),(85,100067638714487),(86,4169401032363879833612),(87,572023680713318447),(88,2555739608036477271283402713202694),(90,9445732885817342435424),(91,62126769250321),(92,62870636657588969543925896),(94,21103887920844689250334527205771747334),(97,1135012671293653037),(98,9445732883617782431840),(100,604181237950477097808719700064),(101,139104731414706),(102,508960090381426713),(103,6087934491217239547929),(105,2535580997877363134599282192433158),(109,572010482681241625),(117,4362444825),(120,101553938307238249435103248),(122,563012083009724501),(123,4685770268035451887622),(127,140751716917332),(131,16980598997),(132,9224444023324234178604),(133,68726725288021),(135,9002880403315805683860),(137,9297978736455878959163),(138,64684246774943251159588916),(139,106115691372688),(142,14456693229382109350876470473903882244),(143,990910679572963476),(144,10256777031044749778962),(145,311979932621640288056757059590),(147,972894631594500229),(149,869295344202227862),(153,819742003801809042),(154,38385830008724824099487750),(155,1825605051164074658084740332044292),(156,963870386419851410),(158,112710814679172),(159,247727119315263513),(160,1783494180170465346),(165,1139531116745236676),(166,141304224292960),(168,8006756227183914786969),(169,98967120666669),(171,309514329593181923465471664134),(172,16979787800),(173,21103644556690362094476323665446223876),(174,46733204037668),(176,2393487759149767946047280807804936),(177,64382421166437909583265888),(178,1360499282853097817232548791720020580497408004),(179,20272877059324789673911444252838428706),(180,14610114067294798987270),(185,68723839295543),(187,65288783485251954930770052),(188,14228562032),(190,53803250239063741176438839),(191,61576208334893),(192,116009349562500),(193,1076422439858675760),(194,64685353588594872987426900),(195,15287460736651202491602309000133214214),(196,129203489095812),(197,563012083210649645),(200,6641336832673469333552),(201,572022027821924383),(202,9002893903664763240496),(203,38387564173814434376359967),(204,9445732883614561075296),(205,77682818922113503374868525),(206,572004985391734809),(207,106114751537196),(209,619035913110464153747476111506),(211,8389238829),(212,604172472168369241218740330644),(214,531485786106380338),(219,68723973513269),(220,9003074074594470453429),(221,14462684238689358585862),(222,163424709612943488351683543044),(228,120407396073604),(232,237703832053155936910694285318),(233,619044377583566912450884427908),(234,88521357598816),(235,106114550341728),(237,76171329700784084413087789),(238,106113677860960),(239,106113677795424),(240,8634058123377505640493),(241,64987621689283748714471479),(242,32439150084116),(244,64382421166437909448949856),(245,108312768168068),(246,10773146265066383122436),(247,2150163224646783453100124716187652),(248,119685833105376105136783366),(250,117112149655684),(251,604180029024783584518598705284),(252,53332421509152),(254,7859204788742070648872),(255,9076798001594171441248),(256,105015374340141),(263,95668317397088),(267,46732801245209),(268,824256599753523363),(269,11074297900),(271,3556974611),(272,12148056108),(273,11074052140),(275,810738653508698157),(277,99516876472360),(280,42706581358979658002345703234449162336),(281,1324087980348203042),(285,9224444023324234137767),(286,141304358510688),(288,69823350923317),(290,73751706858821741607198768),(291,3911115113777477492740),(294,172879560624070758934241969925280336232452),(295,129756667748485),(296,116560312344597),(297,1360467971391464294561896375284919268213309444),(298,1135023667216056444),(299,106111194054700),(300,6752310067929642459180),(301,6899884015571516547116),(302,9224444023324233981996),(303,129205167022124),(305,9224480056517621932195),(306,76170222679938287591211063),(307,1053937981793255469),(308,1053944579064422445),(309,7933059319582954913945),(310,340321251180721301172892796558322024202285),(311,16980123692),(312,508966136420081681),(313,572022031446270014),(314,1139531116745236628),(315,37783433197298661401608217),(319,34088820228122),(320,8707655929794820931628),(321,2393487760056462351299445629517828),(322,403600492662010000414735384580),(325,9335011880730759684244),(326,138550948823085),(331,1053944579265749037),(333,999917329071677590),(334,106114751643692),(336,860285397108031651),(337,16980074540),(338,141304359002208),(341,1067481769178079276),(342,74356907723997784650727572),(346,202684525636165649),(348,37781367125939106739388422),(349,572019279445549101),(350,77379369995618929576386656),(351,12147621973),(354,508960090381156384),(355,12953542700),(356,1098998169000501292),(357,7932924209942987178080),(358,120409074065540),(359,138551351525421),(360,97318457180205),(361,65289853454977017822224532),(368,418848510717370376),(369,75566940622974765004636292),(370,571991241496305699),(371,1787970838340345877),(381,5071211541165355067697820354396340),(386,311979932621640291905047756806),(392,11879571501),(397,55315034657855527914381348),(399,34088551759894),(403,69822948237350),(405,963871487609299096),(406,7969952807730374017172),(409,9003002018100078084192),(410,8523849825),(416,869295345343078544),(420,2080894),(421,7969961829219655180343),(422,972894631594926176),(423,8818412964773169561641),(425,8117540287062857916569),(427,810731501515186228),(428,69822948237354),(429,105010944286761),(432,4686036009554417557595),(434,139104127393836),(436,83571407069208),(437,12953493548),(439,1139516812153995305),(440,102262970908769),(441,100067638763639),(442,15906480172),(443,15906725932),(445,99516070953004),(448,12550840364),(449,963886881375977558),(450,9298023757608678432809),(454,14610105065593773359110),(455,572010484828954679),(457,309514328707733705427297574918),(458,6510092333),(459,105556404969513),(460,3579060199205053341704),(461,9999654948),(462,311980235037580650697946431494),(463,171523084569998875114142967040228114767888),(466,4612194961473526931462),(471,102816619552918),(474,619044377583607465192321597618),(475,2435262984144724336646),(478,139103053717600),(480,2023550),(481,53330676531248),(482,508942495712141344),(486,314456719431473752424658894852),(487,11073396786),(490,8295819993983468025814271247327238),(492,89070240825411),(495,531472589282271257),(497,129203690422316),(498,108314177724548),(499,64986884076261718724296848),(502,815235099330445336),(503,66498890031626628634001540),(504,37783101169427679189213190),(505,1459212463857246212),(507,1783450743219552262),(509,116561924366468),(511,980486898862491283460750180358),(512,21878194247),(513,1753287),(514,35666890761363059643064389),(515,102266795630643),(516,70730314867715269238456372),(520,1139541005436829737),(522,119311307055200),(523,12886376560),(525,75566940483380771091308676),(526,62128917282833),(527,122610379333728),(528,16980025388),(529,684616970737655832),(530,62128917061649),(531,35738087776304),(532,73752592523240602864861316),(533,579422437275589595829300772908),(535,116010624786578),(537,299610809131410504217018966022),(538,1139539363417989232),(540,9002839869818506780819),(542,1139541012483932287),(543,7583834119),(544,869294242274353211),(545,609140252474319156062939545763),(548,77379370009135226016702560),(551,9003078578194030895252),(552,134154177249421),(553,1135037413930541101),(555,1139476679979532308),(556,9003002018100078477408),(557,1108019663450030235),(558,139103053652064),(559,121510330736736),(560,882805041156464749),(561,105785658232683075817701406),(562,819708462857895977),(563,7969952812678310469765),(565,4685981954812607651913),(568,139100368142394),(570,15905841277),(572,9445732885817342918752),(573,572019278774394921),(574,102816350765168),(575,16980484140),(576,114912723607648),(577,129756667355180),(578,14027423888),(581,314473343563581124912466829318),(582,6174711827),(583,105563317854232),(584,7121285486198459146389),(590,604180934612199528183181787160),(591,981902380739747986),(593,1126034061691363506),(594,141302211256416),(598,99514124288044),(599,9002997513396912554080),(600,76473782570669169008353458),(604,4501537032622733484087),(605,1139510221728636952),(607,122609975935072),(608,990910679573102740),(612,121501739556884),(614,140751716122676),(615,729666712316706881),(616,4612194978516494057517),(618,118477128664698161379540998),(619,869294242274345057),(620,139104127639596),(621,68725315903513),(623,7969822202790015131801),(626,16442687540),(628,119311441764448),(630,119311441272928),(631,140202699612256),(632,119311374647393),(634,119311374155873),(635,6641390869818663870505),(637,117111747010604),(638,139101375586348),(639,131403116503085),(640,14610105054596979359750),(641,8670771446647633502252),(642,65289853400915678338359429),(643,1108019663718801586),(644,1783483732595408962),(645,9297839124865819549716),(646,8634058123377103904813),(651,130306758828076),(652,69825498669088),(653,604179726793211598816805068946),(655,1024091),(659,475403129933503033113273770009),(660,1067472971339661356),(662,604169751974581125364906623020),(666,121510733455456),(667,139103053766752),(669,140202699120736),(670,122609976205408),(671,5071147160726861759037939098255456),(673,1135028616763637857),(676,1126034061355573411),(680,1067472970534256684),(681,9445723876418527690848),(682,1053962173263577153),(684,12913153249393756520478),(685,21102833218212929555571108649533227012),(686,1139544859298144300),(687,4353868501140803870751),(688,9445732885817342558304),(689,9445732885816805687392),(690,4501487484229195833370),(691,1004422578033639521),(693,79791760641907464358526992),(694,1144036915529629793),(695,141304291885153),(696,46733808017427),(697,116561118691400),(698,69825297080375),(699,1324083581831913481),(700,653656521952603979258330742788),(701,8670793971242840121388),(703,100063074754611),(706,69826370822199),(707,73752592523259295502073988),(708,572022027553349663),(709,572022027821924399),(710,37783101124391132622823430),(711,77380587633857332119806048),(712,9408979025752388968544),(713,572025879736844333),(714,1837537924649664558),(715,166077403320514067845426341063090956713988),(723,53330676391977),(727,9224480056517621883043),(728,9335178530960543588448),(729,8032146198092026954443742073044998),(731,134156257886245),(732,8744815141316914987162),(734,7895778487227327635496),(744,33853944816848729199362092),(745,247724370804678691),(747,842274297670189182),(748,9297667980387156361261),(750,9297969729255483219976),(751,954831846116859949),(752,9298154425228381814848),(753,9335106465118758371392),(758,121504424402989),(759,116561117773849),(760,1648386740300103726),(762,76473192148753621816909920),(764,139654017663150),(765,837769589806178345),(766,837769598329077805),(769,9076897082984795431095),(770,14228652144),(773,141304157175935),(774,1139531116543664309),(775,77682560577619534917345427),(778,76170222661910145186865249),(784,7859182269645160915040),(785,130306758639728),(786,129206911541292),(793,7121267455306000007288),(797,9002835366218141171756),(801,1765436344710070278),(820,50033483800596),(832,8117522257818525302825),(833,68726725288027),(839,1841997538375368710),(840,1837526928123854914),(841,1769972933713297474),(848,1134976933407760437),(855,1724210330679367463498384385695748),(859,1153061708313116862),(860,68727060791341),(862,1806001730732261442),(864,262470491963644309505084358662),(865,14462819345579271913478),(866,21103786612795120378584834491535310854),(868,869297544769233062),(869,1338770269389075937576639440928772),(870,163421384845592134983488684036),(871,163424709428498568361369796612),(872,14499438098204019703812),(873,14647012050793696116740),(875,119687235102965002542497798),(876,1783461189653897222),(877,15089733908562725355524),(878,64987621946024667106189460),(881,3252489),(885,15089873537195483340806),(886,1764733062343260568157081175195652),(887,46734747738132),(888,4685770268035317571590),(900,3252517),(902,3252519),(904,3219755),(906,76473634848091743106588804),(908,309507981847180723676328042502),(910,89070240825351),(913,3252549),(916,3252551),(920,508931499656159237),(922,218260172464162),(923,180759195041015678651917811721),(925,2576128490155725788161253572739078),(928,30238650343444),(929,262470491963644302907209203716),(932,1098978926540300421),(933,954862632442527802),(935,2150158270166174178968100162125830),(936,106111194562604),(937,89070240825416),(942,277330608654923735874344075280),(945,89070240825384),(947,2292174755704602402217194485432326),(948,810737003167514676),(950,73752444949314404688797843),(954,1992455546986249306128),(956,29318886388635601662541830),(958,2535563673063673692252786527436806),(964,864780198695960640),(966,1139532766214004890),(968,4612194961473527013382),(969,314472437459566279040900284422),(970,2576168112700792003365691481227330),(971,4685770268035317440518),(972,954852191243370580),(974,37782068106716408153743366),(975,4612194961472721592326),(977,1126034061355573429),(978,29140078370841),(980,824258248752439443),(1011,89070240825464),(1013,53330676506655),(1014,108307264643080),(1027,1134996176338190460),(1029,37783101124391133562347526),(1033,1153038065322328129),(1042,135255902707751),(1044,9445872513900344877152),(1045,9445732883617581105248),(1048,9445872513899808071776),(1059,102258138480660),(1062,4612194978516494032937),(1069,837758600931737658),(1072,1139539363417989240),(1075,30240126844950),(1081,247727119315181573),(1083,9224480056517957427347),(1084,9003002018649834406021),(1093,959379432719794325),(1094,572025876582506551),(1096,837769594772832323),(1099,990909029164671124),(1105,129756667871396),(1121,9335106465120168443968),(1123,7084364964907732607040),(1125,540485287773020192),(1128,959366237305086072),(1129,8389533773),(1131,68726725189652),(1133,815240603264786552),(1140,99516876472432),(1144,1134976933005123634),(1155,62126769553453),(1156,508942495980642349),(1158,62128917159968),(1161,68725986828313),(1163,8389492795),(1166,864796144299327633),(1167,16980598910),(1168,3691421716),(1169,138546988908641),(1170,3959857188),(1171,9224480056518225911955),(1172,53330676531225),(1173,3959857172),(1175,29140413947945),(1177,387348603703902224),(1178,9003074086139812552868),(1179,3691421721),(1180,101167352012950),(1181,8389607509),(1182,9003002018649833939091),(1183,15905824890),(1185,50583374045204),(1186,4362469401),(1187,35737148137497),(1192,1139545959749345461),(1194,2147688455),(1201,128657491853424),(1206,959366236768223379),(1207,53332018757652),(1209,47834460618772),(1211,9003002020299303198868),(1212,837769594772398143),(1216,68725986992148),(1217,8389361723),(1218,1126035161068748978),(1223,9076667381809868628118),(1226,62126769414176),(1230,22541666271249),(1235,9261224899483353440309),(1236,68725651185700),(1237,100059115266068),(1238,69822948237334),(1242,531476438915391510),(1243,8523849836),(1247,69823350890544),(1249,35737819275309),(1250,1139531116543770772),(1254,64874877435911),(1255,68727060521005),(1256,7932928714643804045465),(1257,508960089106333704),(1258,32439150157865),(1259,135255903486023),(1260,6510092336),(1261,328785314464317460),(1262,531457195314110505),(1264,99516876472440),(1266,134156256845861),(1267,5704687666),(1269,328785314934104084),(1270,436889299586457625),(1272,968378385771700377),(1274,75319768064036),(1276,4362584089),(1278,9002984002601855787156),(1279,508960090381426720),(1280,9076626847213796114495),(1281,436895897998401561),(1283,35737148137504),(1286,563012081197359145),(1289,414377898519330836),(1291,508960089106317320),(1292,4169401049958951755801),(1294,3691421732),(1295,67626139820052),(1296,8389484589),(1299,436889300727308305),(1303,9076653868811560337447),(1304,8389607521),(1305,8389402683),(1309,391843405828882440),(1310,14351864145614343290884),(1314,9297983254902872915992),(1315,8523849820),(1317,68725651185709),(1318,508966138030923824),(1321,68725651447876),(1323,30240126902313),(1325,50583374045252),(1328,140754603040958),(1330,572019279445549097),(1336,2576128491667288936085706539925510),(1337,999917878962176150),(1339,5704704053),(1340,14832083003),(1341,414377898519330841),(1343,46733204037657),(1348,1062971022390223012),(1349,434195),(1350,1787965339506909190),(1352,32040186972370535933067268),(1353,8389304373),(1354,8389304379),(1355,64986773395797275392901240),(1357,34088551882790),(1358,563017030879158357),(1359,67078128689202),(1365,8389304340),(1367,1130524467246309524),(1369,100063477383175),(1376,128657491853432),(1377,4169401049959085973529),(1378,1053962173263855674),(1382,35738289020969),(1389,2292174757820739162940200003551238),(1391,9297974263098257735804),(1392,116558433640501),(1394,292766415063457833),(1395,1053962173263904832),(1396,1053962173263806516),(1397,328789163828871193),(1400,139104127500408),(1402,572022030372397118),(1405,9076667383459068944550),(1406,572010484828979259),(1407,53332018872345),(1408,1053962173263822902),(1409,4990076932854822215647017906151432),(1410,10846928736112460767240),(1411,1139541012483833908),(1414,6174711875),(1416,1677885447),(1417,609123930057148783290159931400),(1422,99517816152184),(1423,62126769381408),(1426,572022027821768727),(1430,53330676416537),(1431,508960088569225241),(1432,128657491853352),(1434,22541666254865),(1435,572022031445876783),(1437,572022030372134943),(1439,128657491853384),(1444,1058448727910678691),(1445,9076653869361651818659),(1447,141300130111585),(1448,73752444949314401467359357),(1449,4686004451915929427988),(1450,139103993102500),(1451,35738087710761),(1456,391847256132993049),(1458,819722210310119483),(1460,328785315336847385),(1462,1135035763589218428),(1463,26391030841349),(1464,62128917061673),(1467,62126769553449),(1469,6510092350),(1473,34636696854548),(1477,16845348956),(1480,62126769414169),(1483,3557179417),(1485,26391030816776),(1486,53332153114677),(1488,38388006990269236795392049),(1489,508936997617082376),(1490,436879402505281544),(1491,8389304345),(1493,35736879570961),(1497,135255903879334),(1499,855786745887121574),(1500,7010591510956178702456),(1502,508942495980642345),(1503,572025879401341013),(1504,69827377766485),(1507,328785314866995220),(1509,9297974253752878801020),(1510,110621361583210181670862894),(1511,61026049794084),(1512,8523849813),(1513,53332488216599),(1514,9224480056518225862803),(1516,99517815881848),(1520,11953868503918561370162),(1524,14499438109751106387972),(1526,3959857177),(1528,855784545454334101),(1531,973056536625236998775969464324),(1536,1135009372893569078),(1540,4161200135),(1543,4169292959168036372505),(1545,508960090381426753),(1546,7583834129),(1547,4169292948172920094745),(1549,508967237542551600),(1555,9003002018649968648388),(1559,9002984002601856040981),(1560,508960090515644448),(1562,837760250198573100),(1567,2576145827663652890332513010057222),(1568,8389533803),(1571,4990002658265853808806547877462162),(1572,138003005087931),(1573,604180029024783564175887999026),(1579,4353724369459785146409),(1582,8389402715),(1583,74356833860430607252635710),(1585,9261364524272049627323),(1590,990910679572750469),(1594,4362412049),(1595,68727060832301),(1597,6510256181),(1598,68725651185689),(1600,563012079385419817),(1601,68725986730009),(1602,968391031162069145),(1604,563009333223923732),(1606,959366237305086064),(1607,819684822552518693),(1610,9224371956933029175443),(1612,116558433525781),(1613,109413689352324),(1618,328791912003870725),(1619,69827377897517),(1624,864791745782644800),(1627,9003002016999425630355),(1628,563012082338439193),(1632,116561924366485),(1633,9076626847213796245663),(1634,9445872506202085826686),(1637,76473192162267170082291764),(1638,9076667381809868628134),(1639,100617327509624),(1642,7969822186296669536388),(1643,864793387331919897),(1645,118779396986073316868636678),(1646,508960089106333764),(1650,69825498406943),(1651,391847256401567769),(1652,74356059205296692592320662),(1653,119988322805682997972582406),(1657,64079820677573586363383892),(1658,73752592523266994364391474),(1660,436871705521209361),(1663,990909028023566469),(1664,163424407381511107640194809860),(1666,53332622934041),(1671,98960409002033),(1676,138546988621889),(1678,8523522113),(1679,436884901003075609),(1681,9297717512833279008793),(1682,4362477613),(1683,53330676506679),(1684,29140078370836),(1685,9002835366218879410324),(1687,46734747377691),(1688,14832099453),(1692,4686004472810408919062),(1697,66498779198005707406909448),(1701,128657491927237),(1703,4169292952571235082265),(1704,9076897091780888453298),(1706,68727665000493),(1709,75566940623005555088785586),(1710,572025876582506555),(1719,4169459609948582846505),(1720,68727530553389),(1722,540494084201521177),(1723,6641336826624007897113),(1725,75566866790984467414089906),(1726,73753109063630655013429452),(1727,508966136890007597),(1728,141304157175905),(1729,62126769496111),(1730,117659824758903),(1731,864757106736898089),(1732,102266795630628),(1735,3557105699),(1738,4169459609948582699049),(1741,2292152471574858675216783537020944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc198823719e5 0x181210ac33b0e92 0xe263f783bb16e2 0x30540d98a8d0a01) (w 0x8341e38acd0486 0x1634472438b8582 0x1e6c1c584cd054a 0xe2e0048349112a)) (q (w 0x181444a879b0f21 0xba410a44378776 0xde432584371092 0xd2430287ef16ee) (w 0x20b210ac3bb0012 0x1e6c3e682150f3e 0xeec30287ef112a 0x1dd40b98862842b))) (q (q (w 0x2e6c41682910702 0x1a45d580510492 0x6341c582c1112a 0x1fbc10a8b1f16ee) (w 0x22cc1c483bb0c0a 0xa941518812842b 0x18141c5821511ca 0xeec00483490712)) (q (w 0x1e7c3f740098fde 0x18dc41688950f36 0x1814004862f11ca 0x320c41640098776) (w 0x89c5aa42158f9a 0xe2e60988268713 0x2463d8d0f13b1 0x13c433877a886f)))) (q (q (q (w 0x794435404d809a 0x140607987f7041a 0x2152c2a50691 0x1456004805d086e) (w 0xb6442c877f0ef1 0x1e5a290c0e50602 0x19265f688590efe 0x192e1a4837914c1)) (q (w 0x14842c886490691 0x14860ac847f0546 0x16461ba83770aa9 0xc0415882d90161) (w 0xf1c05b879713f2 0x2c649b81bf01ca 0x1954098853d09c1 0xac627783488263))) (q (q (w 0x1fa2259c4b31145 0x146002808900a2 0xb6c03286d302d1 0xf1c6528b830162) (w 0x6fc4fc8b110602 0x14410f800501ca 0x1cec037839e80a3 0x2dc6208b2f0132)) (q (w 0x2cb44aa82890112 0x1440e6892918ba 0x41c2904005800a 0x1fe402e80090276) (w 0x21c0df8005132a 0x1966ba80058112 0x2409d85910905 0x194028406f80ba))))) (q (q (q (q (w 0x14400288fa80a3 0x14657588ba800b 0x5da032c1f50ed9 0x64419408981f6) (w 0x2de20a83528163 0x1a6c151845d05f5 0x5a6445844e820f 0x5de3fc81730fc1)) (q (w 0x21ea0e6c5130d15 0x347400442898012 0xe7e31b874886a7 0x1d2a040c6310101) (w 0x7d41f7445d8012 0x138631a8c6287df 0x157212cc21b04b1 0x18dc2d744ef8c5e))) (q (q (w 0x42633c81088a7b 0x5a22aec67b124d 0x18fc69c41698c72 0x163e006858e8b5f) (w 0x1622215c4970855 0x1429345898c8a 0xf861f08a908a4f 0x2222b2c6670ac9)) (q (w 0x30245fb400f801e 0x25600280948113 0x12720dcc61d0371 0x8c42a9449d85ea) (w 0x154e3f586d68463 0x78a0bec64502f9 0x2c340f741e38c8a 0x5962e2816483df)))) (q (q (q (w 0xd2230ec6770691 0x19341a446458c9e 0x193633983488c93 0xd22327c6750691) (w 0xec41a446578d7e 0xea61d483488763 0xd221d1c3a30691 0x15a41a445f78bee)) (q (w 0xece1d983488ad3 0xd221d5c3ab0691 0x17cc1a443ad875a 0x8f611e83488be7) (w 0xd2229dc53b0691 0x1acc1a446618d6e 0x199e35a83488cc7 0xd22335c6b10691))) (q (q (w 0x1a742fc43498d76 0x15b634e856c8bf3 0xee2336c69d0cf9 0x1a742b743b98d3a) (w 0x165e54f85968adf 0x19ac2d484bf0805 0x1794331466f8be6 0x138c0d5856c8ce3)) (q (w 0x17942a3866a8357 0x18741d8834889c7 0x21f406b8a3a8adb 0x19d61d886628ce7) (w 0x1e7a33bc53512ed 0x221233cc8710f06 0xb6442b86790546 0x19e6183820d0602)))))) (q (q (q (q (q (w 0xb43c4857b1079 0x814106842b18da 0xb6442b442b9106 0x163c0cd82ff0546) (w 0x10ac20a82751106 0x18c41de84c3023e 0x105433c80d70102 0x19f63cf88848af7)) (q (w 0x15ee43887830af6 0x1a3643887830cf9 0x215c34d819b0545 0x10ac6a589250baa) (w 0x24f4261811f0982 0x3413a86311106 0x9fc12f885684eb 0xa5414785bf041a))) (q (q (w 0xabc60d85e5179e 0x10740da817107ee 0x230c2ea887513fe 0x35c00682750a26) (w 0x1e0c546868d0cf2 0x285a12fc57b10e2 0x20f2012c031004a 0x32c6588275805a)) (q (w 0x83423f84b30906 0x8ca215c883040a 0xe5c04d8c1b179e 0x249450e88570546) (w 0x1b441e0870b0856 0x21d401280dd0f26 0x97c2758d8f10fa 0x21c43c1857b0d1a)))) (q (q (q (w 0xa22119c679007a 0x220433c823301e6 0x1f0429388808467 0x220212fc8750466) (w 0x1e0c12f847f0cfa 0x2a4c442442b90e2 0x29fc10688570546 0x8cc3e08289042e)) (q (w 0x194c0fa8072842f 0x20f416a89391146 0x2484180810d040a 0x120c0728145060e) (w 0x21d4034825f19ae 0x8cc1a287c1042e 0x29ca039c42b05fa 0x85e24984e9097e))) (q (q (w 0xee2119c5bb0bf1 0x97e1978cc30542 0x2072150c6530c05 0x2424a82a10576) (w 0xa86419862f000e 0xaee32283a90ccd 0x2b9a215c6370f45 0xeac04e44b38aaa)) (q (w 0x40c19643ab875a 0x6040fb4527882a 0x18e4009801d0036 0x60629a84150206) (w 0x19d22aac3c10cc5 0x19240ff457b8c8a 0x192433541ff897e 0x102426645bb897e))))) (q (q (q (q (w 0x2602e80088813 0x1cc3f1467586d2 0x12f625e8cc080e7 0x5240a181e700bd) (w 0x5b202fc0d70092 0x36520a4c35d011a 0x291414d45e98bd2 0xd0214dc7d711de)) (q (w 0xfdc04f80671a86 0x2c7c34685090bd2 0x22a43d787f9151a 0x20dc486847303f2) (w 0x27fc29288e50a26 0x124443641f9917a 0x2c7c346892b100e 0x1fe406b810101f6))) (q (q (w 0x239414d854f03f2 0x27fc2c085250a8e 0x20dc3eb88bd08e6 0x24ac0b8827e83f3) (w 0xa3c04d82c710da 0xabc3038293052a 0x22143fc8a8d07ee 0x7e40da81c5038e)) (q (w 0x22f423988a90f5e 0x27c44774171906e 0x7e631e863f0752 0x33a40928237100d) (w 0x191417483a915f6 0x16a4119820284ff 0xd0411b821d011e 0x4b440384030ca6)))) (q (q (q (w 0x8ce1cf82e9024a 0xb9436885570c85 0x201c1bc80bb0d4e 0xd0449c8ce9013e) (w 0xcf445487af0ca6 0x352147c665015e 0x3e424d849d02de 0x27c41d38939100e)) (q (w 0x21b401a828f11de 0xba419e813b06be 0x9fc11982fd09ca 0x3563fc81f9073e) (w 0x8a44ea86c910d9 0x35441b820d0486 0x3563fc833d056e 0x3e61d4823d07ad))) (q (q (w 0x29145ce846711c9 0x4ec09581dd02a2 0x201c1748837022e 0x4ae1a082f305ea) (w 0x198c1eb85f705a1 0x3cc16a830082a3 0xd04174883711ca 0x10540b888fc83f3)) (q (w 0x4ec09581f90076 0xbcc17a880705d2 0xe7c403412b8682 0x33a45a581f9824a) (w 0x194c19e8afd06f2 0x116c0b7423385d2 0x1b7411988ee8487 0xba431c8103062a))))))) (q (q (q (q (q (q (w 0x1fe419e89d5106e 0x67c0b880f88467 0x4ec19e812b03b2 0x4640b0886c82e3) (w 0x104c477835f08ee 0x10c40b483f30926 0x28f438f81db1146 0x1ebc05285d301b2)) (q (w 0x18e403484a11152 0x20dc11280210022 0x4615b86410f4a 0x103a13fc64d1a95) (w 0xa3e1f4806907fa 0x17cc326823b0b51 0xbdc3b4429b8782 0x21c3ee42d185f2))) (q (q (w 0xbde00283bb082e 0x33fa17cc173109d 0xeec02e82890092 0x4ec17682ef099e) (w 0x44c43643f385ee 0x21b469388528227 0x1bc27785351226 0xfcc17482eb07f2)) (q (w 0x4ec17682ef099e 0xeec02e828905ee 0xbe617c886885ef 0x199a17bc0eb05ed) (w 0xbbc56f43f3897e 0x17342e286928827 0x2bc20e86c50c86 0x74c1f1447799ca)))) (q (q (q (w 0x106a0e9c21b0906 0x198a1f1c4b507f2 0x2ba220dc3a90c8a 0x13fc1974491892a) (w 0x19141d883308937 0x12d615882ba893b 0x133e29b81dd0891 0xd2a272c3a30cc5)) (q (w 0x1aba2abc49309d6 0x2bfc5098a1f0126 0x39401e848b0a4a 0x7540b5408b8116) (w 0x17dc10740938ac2 0x16061d88bb68917 0x15ea2f4c3790ce1 0x1934337457b8c3a))) (q (q (w 0x43eb46398782 0x19be201829a8c7f 0x1420b8c0f104d 0xec424d835c8ce3) (w 0xd76322861d0af6 0x186c30e8d2b0225 0x60224dc3790cc6 0xe0417c418188be)) (q (w 0x105404080928c37 0x17cc3354093877a 0xac4049878c8cf3 0xd9426c82a30bea) (w 0x24e48f82a51062 0x2b021b2c37b0fa9 0x3242b044d98c9a 0x28ea064c4bf042e))))) (q (q (q (q (w 0x322170c11905c2 0x17cc2dd45f589d2 0x117c29a8ac10c9a 0x23b233ec4e90192) (w 0x1a560868119042e 0x10543268181155d 0xeac0a841818206 0x4940b641518782)) (q (w 0xbc44c7835d096a 0x191414683110c3a 0x77419e83a907ae 0xac4574428d847a) (w 0x19342f986628623 0x18a415d435d8782 0x322322c3410a76 0x1442064c4e908be))) (q (q (w 0x125433b8c9502d6 0xfca288c64f0a6a 0x140447143f38c92 0x1e9441a4501906a) (w 0x17dc2aa46978fee 0x1a3634687e28aab 0x1a665bb83810225 0x280234ec4931765)) (q (w 0x2c4c5b4469f824a 0x149450946a380d2 0x17cc08446a581e6 0x2f4c2a789b48213) (w 0x1a9e1e0862c8a9f 0x271444b8d7b098d 0x1440e46318c62 0x5d41a846a98f7a)))) (q (q (q (w 0xe74044864282eb 0xa0e39882828113 0xd462b384ff0ad9 0x5521cec61d09c9) (w 0x1443ea41398272 0xf041a7839c80a3 0x3ec0808768869f 0x193c2b48666873b)) (q (w 0x193c26c44e58c92 0x13ac69c88ec89b3 0x16142da815a89ff 0x56e16f839106b2) (w 0x2bea1acc6650971 0x11b422244b9846e 0x8dc46344458a5e 0xcec17482cb13a2))) (q (q (w 0x6740f1887c8597 0xe440f182648b6b 0x6ac26e426590da 0x12602487888357) (w 0x137641e85b510ad 0x16d626e897913f1 0x187c08f8043184d 0x99613288528087)) (q (w 0x3ee07d812502c5 0x214c034847b0379 0x4720b1c8a9117a 0xb0c04b411d8236) (w 0x2cd45a986c0812f 0x187e0bc8832837b 0x2bea0b3c22d02cd 0xba408b83e7046a)))))) (q (q (q (q (q (w 0x8bc54d41178caa 0x384181422f8d86 0xb0c58240e185ba 0x18e385864300c6) (w 0x146a11ac36b106d 0x13ac096800f1272 0x138425143e7867a 0xdaa28dc63509d2)) (q (w 0x197c3f0464998ee 0x172c1af86558d0a 0x1aae3fa87dd06d6 0x1ca40e5874508c5) (w 0x146a0e5c4011266 0x78c43c881f05a2 0x118e31a84e90926 0x1ab629580cd104d))) (q (q (w 0x2ba46a8862505a1 0x118c1a6881f0a6a 0x13a424981e30ca2 0xb8452341e38c6a) (w 0x118c2f681e28d5f 0x209c03486af105e 0x1544084881e83c7 0x14d420480a902c2)) (q (w 0x17d406483fd021a 0x18d425081ff042e 0x1026034881d0276 0x51c07181b10111) (w 0x46451d899d02c2 0x17b4204408980d2 0x2e8c044882f0bea 0x78c11e882700d2)))) (q (q (q (w 0x207405588330d5a 0x4ec1dd86350eee 0xbac30e84a281c7 0x192426b41e38c6a) (w 0x118e03486ae8813 0x1d0226bc8b911d6 0x132c199855901ae 0x1e5435e874709ae)) (q (w 0x288428f85130a66 0x196431a836b148e 0x135e42784090c7a 0xff408680a902c1) (w 0x22447581ff042e 0x21a4320806913ba 0xd7c42787a71172 0x22620483bb09ae))) (q (q (w 0x21743a180d90149 0x174c469851f0efe 0xadc4e787311442 0x20ea054c35f06d6) (w 0x2241af80a90882 0x22ea044c6ab01c6 0x23ec2e582b7149a 0x22ec65c88fa8153)) (q (w 0x38e46588ba81b3 0x18d419985131ae1 0xc4c186817c82c3 0x674476816111a2) (w 0xdac1af886b01b2 0x27fc45d40d990a2 0x114a0b0c52b0382 0x131a10bc41f0cf2))))) (q (q (q (q (w 0x167426c844188be 0x278458e84970c5a 0x80c2fb826888a7 0x8a431c84d79766) (w 0x2344192821d05da 0x352c0b488a28ab3 0x18d4316864f09b2 0x199c2a384d282d3)) (q (w 0xd740b484870c4e 0xf0431a83150792 0x5a6323823d0d2a 0x33fc1968217049d) (w 0xf043148bd90612 0x352c22788a28613 0x18d4353864f09b2 0x9a42d18202865b))) (q (q (w 0xcb431386630aaa 0xc540b483c906ba 0xdac1e086350612 0x2144229823d06be) (w 0x8f433e88ed0782 0x191c2ac86350276 0x1a5411e867d11da 0xd7c43582df02c2)) (q (w 0x3641e088fb06d6 0x18d4044883510a2 0x223440e40898276 0x13ec25940d99042) (w 0x1bc2c887690212 0x18743168497092a 0x5cc40f80d90782 0x208440e80c305ee)))) (q (q (q (w 0x16d2061c13b0c6a 0x1f7a06cc381066a 0x2b320b0c7e3111a 0x118c43e416992f2) (w 0x20f2184c88d10ea 0xbac28d8309128e 0xcd434385130b6a 0x30c32c80d902c2)) (q (w 0x273c44040d98112 0x27fc43a416190ae 0x220448981c10a56 0xa3c0ff43099226) (w 0x1a1c23082e110fa 0x215c034865f0d0a 0xc2441e88751102 0x6fc58f861a83ff))) (q (q (w 0xa3e02b838103fe 0x1f7c3b781bf0571 0x19cc18a42b98fc6 0x7fc31a82eb03c6) (w 0x7fe41e887500d2 0x7fc102839715d5 0xae41a1894710ea 0x4ec06180d9051e)) (q (w 0x209412440898112 0x17640348ac30bca 0x23f4061c2b7117a 0x214c00188ef0ca2) (w 0xd7c13240d98ff2 0x30a06cc0d90276 0x12541da40c38782 0x18d432782b10a6a)))))))) (q (q (q (q (q (q (q (w 0x155429d80b883ff 0x44313856300ea 0x117c45184c70896 0xd745b68d4b08a2) (w 0xc541e883c907a6 0x8f409d87f90c6a 0x461e081ff117a 0x8a41bc8b6111dd)) (q (w 0x193431c835d0946 0x8a426b40758c6a 0x3244778119064a 0x3f4403807516da) (w 0x18d40ff8011020a 0x4ec11e88fd0c82 0xf041af886d05be 0x85c262401190a6))) (q (q (w 0xfe408288a3112e 0x44314862b0826 0x4611e83c10c6a 0x1d407e844116d9) (w 0x104c40381f503fe 0x44112821d0b3a 0xf0447e80c3047a 0x18d411a87f901b2)) (q (w 0x14b2008c83710a6 0x6fc45e83c500be 0x4ec31a822111fa 0x17e44282f710a6) (w 0x221402f8b9111f9 0x22441b89010022 0xb241ce84c48023 0xb44251867b1892)))) (q (q (q (w 0x13ac093834b103e 0x18d4001882f0926 0x17240b3405f906a 0x26dc16f8391064e) (w 0x352c2d582c7103e 0x196431a85510b3e 0x1d640e87dd08f6 0x5f4044c2c7103d)) (q (w 0x18d403a8677073a 0x1d640e8833082a 0x88c1ce81f516a1 0x2e620a86350436) (w 0xc9c2e485c302cd 0xb4440f89b70722 0x1d416a862b024e 0x1054419847b0172))) (q (q (w 0x207432c87dd00be 0x1d6519808880bf 0xa6c044c5a50c71 0x2e631a859f1a96) (w 0x18b41a6864d0035 0x2e410d81f50ed2 0x18d40ff85510906 0x86c05c401b8782)) (q (w 0x47c2b0839d0562 0x245c4c185c10a26 0x18ac09382d1103e 0x10540ee823d0036) (w 0x20ca00dc05f00ea 0x1f7202fc01b194e 0xd3c40f407589ee 0x1f7441985cb122e))))) (q (q (q (q (w 0x6c02f8075047a 0x20843c884168037 0x1ddc3dd881d0036 0x7d44fe401b8022) (w 0x149c20a8225043a 0x108c081833f066a 0x6c008863506d6 0x245c1af87be80bf)) (q (w 0x30e1b587d30b96 0x8740fa830b0c59 0x149c0c080c9844a 0xf04061833f0812) (w 0x6c008863500be 0xe040b987be80bf 0x16343e940c38f82 0x1ef43b580c30f6e))) (q (q (w 0x357441d40c38f82 0x5dc3f140d9907a 0xb7c1c881668233 0x27741938c4111a6) (w 0x464446888110ae 0x196400d838101b2 0x36602f80530c7a 0x223408fcca71101)) (q (w 0x20f43bd83a482cf 0x3640b38173909e 0x2dc443440d980be 0x46608c8a3310ae) (w 0x46441e84650fbd 0x97428983ee8233 0x167c6a585f31306 0x18d429488570906)))) (q (q (q (w 0x10fc3c841678442 0x20ea0b3c16705f2 0x1dec3ef884f1016 0x10542578167107a) (w 0x18d41c081190302 0x4402f80c30206 0x1e9a08cc0d90036 0x15c1c28393087e)) (q (w 0xa5408e416782e6 0x184c5b78321064a 0x179434e86850452 0x62c04b862d10fa) (w 0x215c17581e30ba6 0x220443a85cb122e 0x19041e086350f06 0x69c38c4177872e))) (q (q (w 0x10fc2c6417d8f4e 0x15c0bb89c302fa 0x59e0b3818102e6 0x2dc6a585990535) (w 0x172c0f18403039a 0x5ce0818635095e 0x21340b98bbd10d5 0x214445d87f711f6)) (q (w 0x36408c81671106 0x4400d805f0186 0x13ac4fe826a8037 0x18d400188ef0926) (w 0x8144fa405f8206 0x40c02f862103d2 0x2a02fc33f0ff2 0x201c03085f10176)))))) (q (q (q (q (q (w 0x81410e824b179e 0x17141278413062a 0x174c60d86090b82 0xadc3d7863508e6) (w 0x60406486208017 0xadc02f83c10016 0x18d411a833f11fa 0x22f43fc810310a6)) (q (w 0x29943fc400b906e 0x2dda02fc88511fa 0x169c08182210936 0x23f46c08d6f0bca) (w 0x44c5bb40c3910a 0x167c14d8d4a8193 0x129405b40d98c6a 0x179433183490b32))) (q (q (w 0xde406c85c10c02 0x100c24b842f16ee 0xb0417581e30c5a 0x12bc1e087f911fa) (w 0x3240c081030c6a 0x23f402f83c10186 0x1fe445e800b110a 0x214c41b89010fae)) (q (w 0x180a005c0110036 0x51a008c635092a 0x1a4c0bd8063164a 0x147c29985c3037a) (w 0x6e59b8983122e 0x209c03482c7103e 0x20cc3ee8777062e 0x17e41a863d0f76)))) (q (q (q (w 0x2134114851b1765 0x1794178882704ee 0x164c0c5881f0a26 0x196402f82b7139e) (w 0x1eec41987dd0ca6 0x8f432784b480bf 0x1704241858680c7 0x2de53c8635122e)) (q (w 0x2bac0d885c30ecd 0x8144f589170a3e 0x154421888a301ae 0x2ba46a584fb016e) (w 0x8f41ae882700c6 0x1ddc163881f1466 0xea43dd88330fba 0x31dc11e40b780be))) (q (q (w 0x62c40f85e50af6 0x17c05b82b7139e 0x16a202fc7dd1066 0x8dc12c85030bf2) (w 0x1da410d82f3016f 0x77407d803b0806 0x20dc3298a33082a 0xf9c163881f067a)) (q (w 0x137c14e40c38c6a 0x10540ee80f90193 0xb1c40f80c31466 0x317a061c33d106e) (w 0xbcc11b832f06f2 0x77407d803b0ed2 0x194c32c8075082a 0x18d41f38d85067a))))) (q (q (q (q (w 0xadc0c84075906a 0xa342e581138fba 0x17c06180751066 0x7d202fc8370016) (w 0x8a4624898504b6 0x1a410282490b3e 0x164468788270ce2 0x207c00887dd00de)) (q (w 0xbdc32986351aba 0x1eea037c8210f76 0x1d641084171aee 0x352c20785f313ad) (w 0x9242cf822907d2 0x343c3388069040a 0x7fc41385910fba 0x194c31a806f00ea))) (q (q (w 0x1be41087bb05ee 0x1bc20b858d0fb9 0x2c7a037c8210eee 0xd842f586930376) (w 0x2845268d6f0b86 0x7203ac63d0cb2 0x86c11b84fb1692 0x1054698893d0ed2)) (q (w 0x1544241882700ea 0x343c6ae881f0022 0x1ddc3298635082e 0x208403787dd106a) (w 0x1da427d8ae880df 0x154424b84830212 0xbc430e80110c5a 0x207a03ac6530c6a)))) (q (q (q (w 0x1bc20b80751016 0x208441b87dd0eee 0x105a037c00b00be 0x20843ee806f0b1a) (w 0x17e3bb883700be 0x4bc4b683a70485 0xd7c11289e1152e 0xba431a88d1021e)) (q (w 0xde45d0406f8672 0x1a41148b0315f6 0x26dc2e588b904ee 0xce41b586530c6a) (w 0x1d602b863d0cb2 0x45c1af808f04d1 0x87411b82030886 0xdac03a84228187))) (q (q (w 0x124c061806e80eb 0xce41b586530c6a 0x17b4263406f85d2 0x43c11281f50b3a) (w 0x23ec037832b11a2 0xce41b5863500ea 0x1d6092896c80df 0x30e1cf850f0392)) (q (w 0x19b40b780750311 0x8740fa842b0186 0xd04087835f011a 0x18d40378103073e) (w 0x1be005805f05d2 0x1a8c63b85cf0eb9 0x1a2c2c1820519f2 0x35c32e865b021e))))))) (q (q (q (q (q (q (w 0xdac0e081430d0e 0xce41748331021a 0x1ae43e940758a56 0x1d61b5852b00ea) (w 0x43c22f8cb711d1 0x352c31a8c8d12c6 0x1a44e7885c8187 0x273c3df41179606)) (q (w 0xd7415380c3022e 0x18c1af81d707ae 0xdac31a8075047a 0xce4174833100ae) (w 0xea457d82370472 0x150c0c040c38ca6 0xb8c0e4813d0852 0x30c081839f024a))) (q (q (w 0xea457d8331046e 0xce4329863500de 0x1be005805f05d2 0x21b4403823301f5) (w 0x30e087835f043a 0x30a08bc0691605 0x45c3eb8103073e 0x18d447e82b7117a)) (q (w 0x15c19c836b0ca6 0x18d408b87d68187 0x22f402b88fd056e 0x7e419c836b0ca6) (w 0xea457d8331046e 0x194c19c806f0186 0x1be005805f05d2 0x23c14c80830501)))) (q (q (q (w 0xca42d485f9053e 0x194c259845b12da 0x18d42cf83f505d2 0x1a400d40838442) (w 0x21c3c1885710ea 0x100c04185ab0ba2 0x144c29984290666 0x1a14523851f0b82)) (q (w 0x196418b86350702 0x123c02980570c7a 0x12607e80488037 0x18d4024801b0629) (w 0x120a00dc22105d2 0x1964184801b127e 0x329c434401b891e 0x47a041c1611aba))) (q (q (w 0x6e247801b01d6 0x13a409880b50139 0x2ecc34e85350a0e 0x140c18485f9003a) (w 0x194c31a84fb04b2 0x874247860b05d2 0x17e45d940b5846e 0x2d24130851b0187)) (q (w 0xcd452380830a26 0x87411b8203016a 0x6e17486530036 0x7d42ce8d31098d) (w 0x40c1cf8d2b043a 0x228a00dc6350036 0x20e6a584b306ea 0x2d632681b91309))))) (q (q (q (q (w 0xc240ff808306ee 0x3f617486530442 0x18d4215827f098d 0x99c0a48076822f) (w 0x9b422a83af008e 0x14ec0b640478966 0x11c2f985b90ada 0x125c0dc81f507f2)) (q (w 0x18740f183b10f46 0x194c0ff8635059e 0x414024404785d2 0x193422f84b28093) (w 0x8940fa842b022e 0x3f418481ff008e 0x11e02482e90ca6 0xe941c0880b0f7d))) (q (q (w 0x15c3b587d30f82 0x20a023c01b008e 0x1e8a024c591016a 0x1de31a864f092a) (w 0x2202041c5030105 0x2ecc2f280eb0316 0x15c167839703c6 0xba410e80770106)) (q (w 0x1f0205ac653046e 0x2d43b587d3074a 0x1dc10e82370106 0x11e00d804705d2) (w 0x7d4215861d059d 0xe7c6958221043a 0x18d400d80470206 0x221404387d68037)))) (q (q (q (w 0x40c69540478ff2 0x18d411080470107 0x201c34f8b76808f 0xe7c19d8d2b043a) (w 0x2e4424780878206 0x18d447e87f9008e 0x11e44282e90ca6 0x20c11082e90091)) (q (w 0x1f5a024c6350442 0x1dc02488fd1722 0x21c3298885008e 0x6c44288fd0ff2) (w 0x194c02f82e900de 0x228a005c6350016 0x24dc3e9401b88ea 0x24dc3ef4047909e))) (q (q (w 0x14cc02383f10f6e 0x21a2024c04d148e 0x17e026884f026a 0x98a024c0490015) (w 0x21cc0b1406f8cf6 0x23f407287f9027e 0x124429800b0fae 0x1fd42bf892e8093)) (q (w 0x7d42d5828480ef 0x147c6258d4b0a66 0x374257804d148e 0xfe449080d701de) (w 0xb5c32c86350036 0x295c3fa401b882a 0xcd41e7801a8107 0x6e024800b05ae)))))) (q (q (q (q (q (w 0x213c3bd879f0fbd 0x6e005801b010f 0x2d649580bd1249 0x2c3d7813504ad) (w 0x295c3fc40bd90a6 0x2f407ec85301d7 0x1f7a05ec00b0036 0x3dc44241058de2)) (q (w 0x2f400d88530f5e 0x124c337401b8016 0x13042618d4b0b32 0x1e7c3db40bd8c6a) (w 0x11f430e862c81ef 0x14441411790d2 0x31740ab41198faa 0x346068816a823f))) (q (q (w 0x2484072876b01ed 0x2c043800b008e 0x1a43f240478cfe 0xf6c1ee8889081e) (w 0x11e02380878f86 0x1eec4138a191065 0x9bc01640f78fba 0x108407b8521005b)) (q (w 0x213a097c00d07d2 0x1ef43ef88431432 0x18d42cf83e9025e 0xa8c2da412f88fe) (w 0x3409780010b62 0x1d44029412f88fe 0x4be023812f0263 0x20cc14382c31b35)))) (q (q (q (w 0xc06d8b6915d6 0x4f640e87dd104e 0x4fe016826f1079 0x4f6006813d0a42) (w 0x4f43de83690059 0xb60978221040a 0x143548d0f137d 0x42d882a309ba)) (q (w 0x88423f800d005a 0xb60238131025e 0x1f741f482b70489 0x4be07b88271066) (w 0x323c3ef8c171085 0x4f649b8131909e 0x1240168635025e 0x33fc5aa84348287))) (q (q (w 0x14f400f8c8d07f2 0x194424984a310ee 0x51e006863511d6 0xad4056807b0e9d) (w 0xf3457a82730222 0x254442e8391135a 0x22d439886510926 0x156a03dc78f0fd2)) (q (w 0xe442c582e50042 0x14f416a87e10ec6 0x124c251887712a2 0x3431a87f10ca2) (w 0xadc1f481948043 0x84056c4731432 0x51c03d84730096 0x8631e86350006))))) (q (q (q (q (w 0x1f7c42180ad109d 0xb431a81430042 0x24bc09740218092 0x1f3c251836d05aa) (w 0x1ef424787b70006 0xb400686350042 0x1e9441940218092 0x1a4c117404b8fea)) (q (w 0x243456d87e9104e 0x160c02580cd083a 0x16ac06d89cd0a32 0x2714289850d0382) (w 0x114020828b112e 0x18f416a81fb044e 0x2874417404182a6 0x3431a80410946))) (q (q (w 0x1eea020c003040a 0x1061028041143a 0x1f7c4218c17109d 0xb402087bd008b) (w 0x1060248021040a 0x1d4c45a82ef0945 0x305c21a407b8c6a 0xc3c11581890852)) (q (w 0x18d432884a310ee 0x89410e8205001a 0x1fc460b88ea819b 0x34001807b019a) (w 0x114112821d040a 0x10425d8205005a 0x14fa010c0490042 0x20ba020c49509d2)))) (q (q (q (w 0xd8c4104045926e 0x16c40cd407b903e 0xbdc6a585d50d36 0x18d425184590082) (w 0x10600083bd001a 0x3363fa8a571065 0x1f7403d82b7137d 0x334022819d126e)) (q (w 0x114098881c808b 0x10601680010082 0x15c1cb894504e9 0x84000804106da) (w 0x142010c049005a 0x23ec3fb820d056e 0x84024802d106a 0x1141b68052808b))) (q (q (w 0x214a010c0210092 0x2c02387d7126e 0x1261378416808b 0x28ec0fa84f5185d) (w 0x2e8c0e584fd0996 0x1a456183e9174a 0x209c3ee80f708e6 0x1242418635103a)) (q (w 0x4fa024c47f0842 0x20ca024c049000a 0x169c440405186da 0x20c3fa804900a2) (w 0x4ba066c049109e 0x18d441387dd019e 0x21d2067c0cd0092 0x18d41b687e3015a))))))))) (q (q (q (q (q (q (q (q (w 0xbdc43a40ad9722 0x7d415b80cb15d6 0x81410e822500ae 0xf04067836d015a) (w 0x12409e80cd0092 0x1f042d387b68093 0x1243dd836d0842 0x9bc29087c0815b)) (q (w 0xb5c3db892f001a 0x12602487bd015a 0x188c44082f703fd 0xa9441883c100a2) (w 0x69406840ad801a 0x199c3c68355019b 0x20c458382b103fe 0x9d2067c00d054a))) (q (q (w 0x2b4067836d1722 0xa94418847f0782 0x3343c640ad801a 0xbec15881ff0cce) (w 0xbf4002827506c6 0x20c42ed85d5015a 0x340248001054a 0xf040238635008a)) (q (w 0xdb448040018042 0x2bc41528830808b 0x32c47684950732 0x11444182f70946) (w 0x20d445d87f700d2 0x214401083c10c6a 0x4480800d0faa 0x1a5c1374021808e)))) (q (q (q (w 0x1f5401082fd0232 0x602380011202 0xf744448cdd1141 0x21c2010c00107b6) (w 0x1041b688a11722 0x11c454802d0042 0x8600087c3114a 0xa942fa83df1131)) (q (w 0x19040108049077a 0x229445487c3107e 0x631a80470002 0x8661a82051249) (w 0xbd41f282f10b3e 0x167c05b81ea805b 0x353c47e40418ca6 0x24d2022c7f9117a))) (q (q (w 0x21a410285ab0022 0x147c18385330a12 0x31f40728a8d17da 0x18d432987f50f4e) (w 0x1e7c16387e0808f 0x11c0728bed1622 0x14000807308ea 0x2fb412b40478016)) (q (w 0x2c0238005110a 0xaa40748d00808f 0x8346c78aeb060e 0x22e43fa87a704ee) (w 0x196418b8ca7043e 0x2c0008047008a 0x1dac3cf87d2808f 0x11c3eb80498f6e))))) (q (q (q (q (w 0xbd406540478016 0x108432981f50ed2 0x1522056c47f0906 0x8dc10d85030922) (w 0x18d405684fb05e6 0x1f8a056c421001a 0x74c59f40b784de 0x15041f189ed0b3e)) (q (w 0x11fc00686350a72 0x3465a7869a819b 0x18d405b80cd04de 0x14006847f0ca6) (w 0x16c403940b7815a 0x11fc0568005016e 0x16dc60b40b7801a 0x209c07b883307d2))) (q (q (w 0x3360ac836d0fba 0x36e00681b90855 0x36c3ee8d1f1041 0x56405b8635019a) (w 0x183459840cd8002 0x3a62ea85db0fba 0x207c59b8b3b0d89 0x2c1c15b84f90022)) (q (w 0x170431e87771066 0xba43068d5a8223 0x176c2ea80e90222 0x2dc0068635019a) (w 0x4023865302b2 0x20845c88832819b 0x3405b80db0b62 0x92404b87748223)))) (q (q (q (w 0x81c16a858b0326 0x12540348c170196 0x20cc5838827056e 0xc5c1dd836d00f6) (w 0x3a42e0863d0ca6 0x32c17b8820812f 0x3a625984950c1a 0x4442ed85d5012e)) (q (w 0x194c0ac80b7019a 0x25204bc001008e 0x342d880e51622 0x3940088846812b) (w 0x194c3d280cd9662 0x1cc04a85d50bb6 0x56405b8097000a 0x9ba04ac001008e))) (q (q (w 0x14c1b688350f4a 0x11c0ac80950fee 0x443f04047810e 0xdd41bb89171662) (w 0x140c00e40958b82 0x7d427d82370436 0x269c3f0401d892a 0x1934327861d1a96)) (q (w 0x120c016801d0c5a 0x194c31a87f9012a 0x2546418d22812b 0x1e7a04bc001008e) (w 0x18b430e87e10efe 0x7d4492802d022e 0x167c10282c90906 0x28ba05bcd4b0c6a)))))) (q (q (q (q (q (w 0x2da422f82f5196e 0x1fe445e8b6d100e 0x120c2cf8205016e 0x352c164800b0ca6) (w 0x1c743cf40b78c6a 0x145c598801316da 0xb2405b83750072 0x18c11e835d1a96)) (q (w 0x431a83a9012e 0x14039800b008e 0x2da43c740978016 0x47c027876f041a) (w 0x13e04b800b008a 0x106c29d85a3188d 0x35c26386270576 0x117c16a8459060e))) (q (q (w 0x8140a9850d05fe 0x18d417e86530b3e 0xea411e835d1a96 0x2de000804700c6) (w 0x17043428613172d 0x44628681da81cb 0x13c02280e5016d 0x1403980970016)) (q (w 0x12400540458016 0x11604380450fae 0xadc2f28c1b104d 0x195c02887dd0836) (w 0x126056800d06da 0x20cc1f485b7181d 0x209c07b87dd1042 0x564024863501b6)))) (q (q (q (w 0x13e0008047008a 0x13c2ed85d501d1 0x1140ac86530092 0x356a024c001008e) (w 0x1834027c5db0baa 0xa94067883105d2 0x12400686530c6a 0x1260008047008a)) (q (w 0x18d434d85131a09 0x1540664087801a 0x21c2e085db0096 0x198c33385e50a8e) (w 0xea432b826f06ba 0x12400682fd0ca6 0x4023804502b2 0x176c3d28b308097))) (q (q (w 0x9bc0068831096a 0x1cc32b83a906ba 0x14039804b000a 0x11c02281590092) (w 0xd7c41140018002 0x20fc44888f105ae 0x2b341c040058c7a 0x20fc1c3863d1122)) (q (w 0x11462b8822808b 0x1443883870fca 0x6c452883f0c7a 0x28c407d83d8800b) (w 0xe7c32c810f043a 0x2c41188a90206 0x6e31a8001067a 0xcd407d80210081))))) (q (q (q (q (w 0xb1c00d833d005a 0x18d41f384030906 0x8623a80050002 0x1e52020cca70fe9) (w 0x15342e385cf18ba 0x320445088eb136e 0x18d400083e70082 0x21a2020c6590c7a)) (q (w 0x7c4ea8237199a 0x194c4db85cb0fea 0x77401d833d01f6 0x840208001082a) (w 0xffa00fc0050036 0x23f405782d9151a 0x1ebc31e82c710da 0x1fe4095809f1152))) (q (q (w 0x1400d8001003e 0x16bc30b892e8043 0x8cc436898f021a 0xf9c477833d0ca6) (w 0x6c00087f90c6a 0x33344ea886c8083 0x3ec2828807046e 0x7640108041082a)) (q (w 0x6c00f812b0ff2 0x4002833d0ca6 0x30a00fc9230037 0x23c11b821b0a06) (w 0xec66786330fce 0x7c20a80fb03ba 0x141f3833d0ca6 0x7e00d86350002)))) (q (q (q (w 0x240400f86591aa9 0x40c31d401b8036 0x208c005401f8c6a 0x1f8410887428043) (w 0xb6c16e830710b2 0x312c06b82410a3e 0x7431684c309c2 0x120c016843f1a62)) (q (w 0x26dc2e085c90b86 0xcd420a841700e6 0x6c32986350cb2 0x4002801f0042) (w 0x221437887f8805b 0x8401687af1152 0x6c0028001003e 0x87418d83d8805b))) (q (q (w 0xe7c1598d2b040a 0x84438810300ae 0xee00086350016 0xec17e8ca7082d) (w 0xb401d80730d42 0x2d92002c0050036 0xe0432088590cbe 0x84452883f1152)) (q (w 0x28c5e6401b8016 0x1d6450b806b010a 0xbc34982470dc2 0x248462e8c410132) (w 0x409d84a1143a 0x1fa43fa802d88e6 0x1e7a020c7df0fca 0x165c32f804590b2))))))) (q (q (q (q (q (q (w 0x8241b88c410132 0x101c6c483010422 0xf40268c5d058e 0x81405c40418082) (w 0x1704023c4af124a 0x197c180868501ae 0x101c00086350fc2 0xc0406b80468093)) (q (w 0x21a420380010c6a 0xac429a8560808f 0xe601c80468097 0x1343cf81b710b1) (w 0xb1c024804b0072 0x10420a823d03ba 0xb43f440398002 0x2dc4016c7df0fca))) (q (q (w 0xe417e84170d1a 0x6dc3be80d28083 0x6c0028040808f 0x1bc09381c88083) (w 0x12631a84950aba 0x7d450e834d1601 0x352c2cf82c9040a 0x12431a84830212)) (q (w 0x15600083c1082a 0xdd41bb81cd1af9 0x18d402480550b82 0x1ae00084150782) (w 0x2f453c80450fc1 0x101c18080d7095e 0x105420b804d00d6 0x431a80390082)))) (q (q (q (w 0xe600d82fd000a 0x360400a85e91add 0x1fe445e82c7110a 0x1ebc00d83c10c3a) (w 0x1447e88531152 0x15dc0f840158072 0x10601e89dd00ce 0x106421d855f0b65)) (q (w 0x1c940208a1717c2 0x2a2c66d86db0e16 0xb5c17f89dd151a 0xf449080251b1e) (w 0x22a445e87f90942 0x21b447e88530f5e 0x6c01c8005002a 0xdd41bb8b6c802b))) (q (q (w 0xf040248055004b 0x201a020c001082a 0x2e410d859d00ca 0x77402580250906) (w 0x21b41db8885047a 0x214c00a84150082 0x18d401c87af1152 0x5600d80050002)) (q (w 0xb200dc4090041 0x1400d80771902 0x3ac005401b802a 0x27543fc40259152) (w 0x94429402d90da 0x228200dc0150036 0x21c4692888909a2 0xe92012c00b1152))))) (q (q (q (q (w 0x1063b780398fca 0xbf420b8c810d1a 0x6c01280fd004a 0x5cc42c401b802a) (w 0x22a445085cb122e 0x14000800b0042 0xaf2012c01b002a 0x14ec088809d08be)) (q (w 0xd7433385551a96 0x18d411e81dd0746 0xf0420a80490c3a 0x320402040558002) (w 0x154039841701fa 0x6c00a800505fa 0x172c32a401b804a 0x101c0bf80419902))) (q (q (w 0x6c012801501fa 0xd7c092885a802b 0x33a4450821d139e 0xdac1cf82e9021e) (w 0x2c01088a90206 0xea431a80010782 0x502005c015000a 0x26a43bf885919d6)) (q (w 0x14ac5198a311516 0xdc404c82c7012a 0x333c02c401b858e 0x6c0054025867a) (w 0x23f200dc015000a 0x14000801b02e2 0x6e00582fd002a 0x49409483510345)))) (q (q (q (w 0x4430e8581131e 0xf9c19e83c105e2 0x1561d486350002 0x1663fa89d510d1) (w 0x6c02a800b0082 0x1540168005002a 0x1400a800b0036 0x419e80c88017)) (q (w 0xa3408182d28037 0xd741eb8d4b0036 0x1054031823d03ba 0x419e83a90016) (w 0x120a005c015000a 0x18b400e86250556 0x18d417880110c3a 0xa540dd40118782))) (q (q (w 0x2ddc58f86931ade 0x6e3f0885910ba 0x317400d82d9008d 0x109421f8c410132) (w 0x105c010801100e6 0x1400a8001003e 0x17c46b7401b8016 0x2fc060806d0aca)) (q (w 0x33ac0178761160a 0x249437586e30e1a 0xf1c0e78b570aa6 0x1fe443682c11256) (w 0x105c00d87af1152 0x4403983170276 0x7c010800b000a 0x11200dc0150002)))))) (q (q (q (q (q (w 0x10a200ec7e10efe 0x120c28981e7127a 0x170434382ff0d9a 0x1a1406b80dd01de) (w 0x18d43f2876f1256 0x197c16c8001082a 0xf1c0bd8982805f 0x7401782c11256)) (q (w 0x6cc66d84d4803b 0xb641e380dd0386 0x1fe443682c11256 0x105c00e87af1152) (w 0x4400d802100e6 0x540028001003e 0xec00a401b8016 0xb200ec01b0016))) (q (q (w 0x7e17e84170082 0x26a010cc810071 0x843fc8c750246 0xf1c483843f031a) (w 0xc5c20b801f068e 0x7403982fd1a4a 0x1400a800b0036 0x194438a81aa800b)) (q (w 0x1f82005c00109d6 0x224402687df016a 0x9bc0024015880e 0x7615180048037) (w 0x207c0018557105d 0x9043f0401f903a 0x2ddc3ee40218fc6 0x2ddc00a402d92f2)))) (q (q (q (w 0x105c13a8979005a 0x6c1b98053003a 0x207a00ac0050842 0x208440e87dd177a) (w 0x1f8c1db87e0805f 0x1ca01cc7e50fbe 0xbc026803916e2 0x740498421082e)) (q (w 0x14000801b002a 0x1f8442c86f0802b 0x105c21f801d0482 0x2b400d80730842) (w 0x15e200ec015000a 0x243439186e317c2 0x24ac23983f701de 0x1fa41be837f05b2))) (q (q (w 0x71c5b88b7b0fc2 0x10fc00e80930022 0x4ec2508417182a 0x6c03984210002) (w 0x460028015015a 0x124c02481270015 0x2e00084eb0ca2 0x1200ac5bd0fbd)) (q (w 0xd2c40f401b86c6 0xd2c3f0401d903a 0xdb400e892f0fbe 0x13ac24984a305aa) (w 0x4400680010c6a 0x45200ec0050036 0x7400a836d0bf6 0x7600d80050022))))) (q (q (q (q (w 0x16c42c785990295 0x400e8415029a 0x16fa00ec005001a 0xbec2f9835d0402) (w 0x18d434d8cc50a82 0xf040088005001a 0x1e341d6816a805f 0x14e42b484e5127a)) (q (w 0xbc2ed85d505f6 0x13ac251836d0036 0xf0400680010c6a 0x6e002801d0cae) (w 0x1a6c662829b1995 0x11cc15b86090b82 0x14441387dd0806 0x195c008800d0c6a))) (q (q (w 0xe600e801b000a 0xbc14d85411ab5 0x3431a869b198a 0x33d201dc3c1000a) (w 0xbec24a85390b32 0x100c01d85db0baa 0x3431a8039080e 0xf0400d83630cae)) (q (w 0x141b68005003a 0x774025858e8037 0x7432b801b082a 0x8200dc0050002) (w 0x6c008801f125e 0x128c16a800b0002 0x7631a8005001a 0x40c43b82ed03ed)))) (q (q (q (w 0x124c2518127003a 0x431a84eb0ca2 0x9d200ec005001a 0x7400a839713b2) (w 0x5600d8011000a 0x761a382a100f5 0x1dec00fc83f0209 0xb2010c92100e6)) (q (w 0x35c0108821003a 0x105400886350cee 0x1400a84170002 0x29943ee401d8036) (w 0x26fc00f4021903a 0x66c6928021009a 0x4420b801d0b1e 0x1400a801b0002))) (q (q (w 0xd9c0b48056803b 0x40c257858f0336 0x431a8015003a 0x5600d8011000a) (w 0x9d200ec10119fd 0x1400d8011072a 0x7e2ea829a8037 0x32c29e8cff0391)) (q (w 0x18d424a853917aa 0x860008103001a 0x125c21785db01b1 0x3431a84c70c62) (w 0xf040108d4b0206 0x1442010c001003e 0x12c158804903aa 0x1054016c2a50b1e)))))))) (q (q (q (q (q (w 0x18d400a83c10036 0x72200ac0050002 0x152406582f5003a 0x431a84950a72) (w 0x128a00dc653001a 0x431a84eb0086 0x3421e80d08073 0x7f44ea88648077)) (q (w 0x33a408685af105e 0x121c00084030ca6 0x10e006804e8083 0x20ba022c0591065) (w 0xf2c02040478b5e 0x32c1b180430d36 0x4400680390076 0x54329801b0c6a))) (q (q (w 0x7ac67a4039800a 0xbcc17a801d0ed2 0x18d401c82d50c56 0x219201cc0150002) (w 0x333402385af124a 0x81466a8237021a 0x121c54484b70312 0x10c6ad800f08ce)) (q (w 0xe42a084b10196 0x14006801b0ca6 0x400a83e7067a 0x24bc3b4400f8c6a) (w 0x11ac413403b8ec6 0x2d5410282ff105e 0xbc4022803b0026 0x3c16a82f305ea)))) (q (q (q (w 0x44000863507ce 0xe41f185410a26 0x14006801b0ca6 0x35bc3ee400f802a) (w 0xb12009c821104e 0x144c0398b71038e 0xee01c800f082e 0x105c01d838b1041)) (q (w 0x3e01c8513001e 0x159c0d0808d02a1 0xcf41f386570576 0x4400680010c6a) (w 0x165201cc0050036 0xa546bf86eb0b8a 0x4c2398b77163e 0x20843bb88270fba))) (q (q (w 0x4c1ca80728027 0x440078039082e 0x49c64d400f802a 0x321427584930946) (w 0x36a009c0010c6a 0x194c31a82e90086 0x8c201dc0050036 0xde423483370252)) (q (w 0xf1c0d783bf0c0e 0x8dc2a4869d0bca 0x66c692801705e6 0x31b40a682a5082e) (w 0xef420a80810b1e 0x6c009803b001e 0x431a80150ca6 0x3e0088005001a))))) (q (q (q (q (w 0x5606b8d290fed 0x23b41b1838f10d5 0x2c1a5886a802f 0x1400084eb0926) (w 0x21440298017001e 0x2712005c00f000a 0x5e00285990736 0x331432b8ae51105)) (q (w 0x21ac3fb820d002e 0x14e4065801d059a 0x21440088001092a 0xf040078005106a) (w 0xd8c01740178016 0x220a00ec0050cae 0x128c00e802f8b4e 0x1fdc578800d0c6a))) (q (q (w 0x3c002800b002e 0xadc4ec401d8022 0x218434d86571106 0x1fdc00e8403003e) (w 0x23ec005801715e2 0x44002800d0c6a 0x49c5ec400b801e 0x18d427584930946)) (q (w 0x3c002800d0002 0x8400f8860802f 0xdb402980170806 0x19da00bc00f000a) (w 0x14c0a6858f002a 0x3c41a80110c6a 0x1400b800b082a 0xf0401640118002)))) (q (q (q (w 0x5c00584150022 0x2e00280010c6a 0xcc4243810d09fd 0x4042338cff098e) (w 0x1a6c1e5802507f2 0x2bc40298001067a 0x20d401e86350036 0x3400586530076)) (q (w 0x15f2008c00f000a 0x23b42a680110a26 0x3400988fb08e6 0x3c002800b1176) (w 0x4401c8d868023 0x3c00588fb0fee 0x16c402982a48023 0x6c57880110b1e))) (w 0x14006800f0016 0x18002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,213),(1,572023679639806007),(3,69826572361793),(4,14227611673),(6,2072827),(12,1139527266104901728),(15,1139539911630045310),(17,1135013221117165626),(19,954809304048091181),(20,1393950400152250771268359146093710458164068358),(21,38387859393790404322828294),(23,864757105662730281),(25,954809304182333485),(26,382846103521140741),(27,7969822190145161576581),(30,974901),(31,57430765657756865496383608),(33,9335160520961691435186),(38,12214247431),(41,12885942392),(43,1482792),(46,5704785945),(47,56221765798941816657453100),(49,986394433548173408),(57,12885426229),(58,334878394419050414016819669494316583632937),(62,314456719542172238963349233670),(63,737846418409550579635088367650),(65,61576342577197),(68,1153050710578806880),(69,21103948844833641064708749951326273540),(72,37783101209960075835547654),(77,508935897971236902),(80,563017031214702669),(82,180759195041033694149603393540),(83,954868686333665334),(84,563015930628907049),(85,100067638714487),(87,572023680713318447),(88,1139527261474258996),(98,9445732883617782431840),(101,139104731414706),(106,41874596825410655135248712360333484077),(112,46732801245203),(113,65977207980064),(120,101553938307238249435103248),(122,563012083009724501),(124,58337460022480482365063264),(127,140751716917332),(131,2854839792710608697068790641850921434328334380),(133,68726725288021),(137,6641336832673469333549),(142,1764733060227308270370662765346820),(144,10256777031044749778962),(153,819742003801809042),(154,38385830008724824099487750),(155,1825605051164074658084740332044292),(156,4340891272127942952887952855941256),(166,141304224292960),(168,633900865099112577825688764461),(169,98967120666669),(172,16979787800),(173,314459742004295228125962354692),(174,46733204037668),(178,166076572613804504823550037513444182245380),(184,5111645120290382867976659110076460),(186,4501271293853754892301),(188,14228562032),(193,1076422439858675760),(194,64685353588594872987426900),(195,15287460736651202491602309000133214214),(201,572022027821924383),(203,38387564173814434376359967),(204,9445732883614561075296),(207,106114751537196),(212,604172472168369241218740330644),(214,531485786106380338),(232,237703832053155936910694285318),(235,106114550341728),(237,76171329700784084413087789),(238,106113677860960),(239,106113677795424),(240,8634058123377505640493),(242,32439150084116),(246,10773146265066383122436),(247,262471096758640558237613604868),(263,95668317397088),(266,7822230218757049688148),(268,824256599753523363),(272,12148056108),(285,9224444023324234137767),(286,141300197212256),(294,172879560624070758934241969925280336232452),(296,116560312344597),(297,1360467971391464294561896375284919268213309444),(298,1135023667216056444),(303,40877655553599376166687263162218340479),(308,1053944579064422445),(311,16980123692),(312,508966136420081681),(313,572022031446270014),(321,19608405013539547329330336048605241360),(324,14228652116),(326,623980117222947127438556790829),(331,1053944579265749037),(334,106114751643692),(337,16980074540),(338,141304223744096),(342,74356907723997784650727572),(344,122610244370528),(349,9445858987704877244542),(351,12147621973),(355,12953542700),(357,64986847178268870487834688),(359,138551351525421),(369,75566940622974765004636292),(371,1787970838340345877),(381,5071211541165355067697820354396340),(386,311979932621640291905047756806),(392,70730388614145969666916404),(399,34088551759894),(403,69822948237350),(410,8523849825),(420,9224480053219892379774),(425,14228119617),(427,810731501515186228),(428,4686004473359829000247),(429,105010944286761),(430,140753260494974),(434,99513855737880),(437,12953493548),(439,1139516812153995305),(443,15906725932),(445,99516070953004),(448,12550840364),(449,963886881375977558),(452,76473228943144432673259565),(454,14610105065593773359110),(458,6510092333),(459,105556404969513),(463,100617461899397),(465,106115691405438),(468,106115691372670),(469,106115691053182),(470,106115691176062),(472,105015911309438),(473,105015642808446),(476,7084410014099555205247),(480,2023550),(481,53330676531248),(490,8295819993983468025814271247327238),(496,3911155618682440302596),(502,815235099330445336),(505,9445858983856384753760),(507,1783450743219552262),(509,116561924366468),(512,21878194247),(514,35666890761363059643064389),(515,102266795630643),(520,1139541005436829737),(521,1135006623913246844),(525,9445858996500970266750),(527,122610379333728),(528,16980025388),(531,35738087776304),(533,137453047832757),(535,116010624786578),(537,299610809131410504217018966022),(539,116560312934465),(540,9002839869818506780819),(543,7583834119),(546,34156139283681499872264204),(548,77379370009135226016702560),(555,1139476679979532308),(558,116560379936826),(560,882805041156464749),(568,139100368142394),(571,172883549261425459680846654676247775649798),(572,9445732885817342918752),(573,572019278774394921),(575,16980484140),(576,114912723607648),(578,14027423888),(581,1076448831896272992),(582,6174711827),(590,6899911046516069023870),(591,981902380739747986),(598,99514124288044),(604,9076667383459068944547),(606,121509726691477),(607,122609975935072),(612,121501739556884),(614,140751716122676),(615,77380587494244093061701728),(620,138002400526456),(621,68725315903513),(625,9445859000894519894111),(630,119311441272928),(631,139101375733804),(632,119311374647393),(640,954865387664506925),(643,1108019663718801586),(644,1783483732595408962),(645,9297839124865819549716),(650,1139527266038120513),(667,139103053766752),(679,4353868501142683164703),(687,4353868501140803870751),(688,9445732885817342558304),(689,9445732885816805687392),(693,79791760641907464358526992),(695,141304156643425),(696,46733808017427),(697,116561118691400),(698,69825297080375),(704,842274297670320254),(706,69826370822199),(708,69822679621663),(723,53330676391977),(733,9445858996502446194784),(745,247724370804678691),(747,842274297670189182),(748,9297667980387156361261),(750,9297969729255483219976),(751,954831846116859949),(752,9298154425228381814848),(753,9335106465118758371392),(759,116561117773849),(760,1648386740300103726),(761,16040943742),(763,16040452222),(765,837769589806178345),(766,837769598329077805),(770,14228652144),(775,77682560577619534917345427),(778,76170222661910145186865249),(782,16845856894),(783,14227996724),(796,1153050708364214368),(799,83571205996568),(801,1765436344710070278),(802,633883637537135594046783209568),(805,140753259970623),(806,16846250110),(807,16846119038),(811,141304224292990),(816,1153052361390276734),(819,9445859000900962992254),(820,50033483800596),(821,9445859000902036996222),(826,116558434132033),(832,8117522257818525302825),(833,68726725288027),(839,1841997538375368710),(840,1837526928123854914),(841,1769972933713297474),(844,623976792602903987340028772393),(850,53332018634788),(860,68727060791341),(869,1338770269389075937576639440928772),(871,163424709428498568361369796612),(872,14499438098204019703812),(873,14647012050793696116740),(876,1783461189653897222),(877,15089733908562725355524),(881,3252489),(886,1764733062343260568157081175195652),(887,46734747738132),(900,3252517),(904,3219755),(916,3252551),(920,508931499656159237),(922,218260172464162),(923,180759195041015678651917811721),(935,2150158270166174178968100162125830),(947,2292174755704602402217194485432326),(954,1992455546986249306128),(968,4612194961473527013382),(972,954852191243370580),(974,37782068106716408153743366),(975,4612194961472721592326),(978,29140078370841),(980,824258248752439443),(1014,108307264643080),(1027,1134996176338190460),(1044,9445872513900344877152),(1045,9445732883617581105248),(1059,102258138480660),(1062,4612194978516494032937),(1083,9224480056517957427347),(1096,837769594772832323),(1123,7084364964907732607040),(1131,68726725189652),(1133,815240603264786552),(1156,508942495980642349),(1166,864796144299327633),(1173,3959857172),(1175,29140413947945),(1180,101167352012950),(1181,8389607509),(1185,50583374045204),(1207,53332018757652),(1209,47834460618772),(1216,68725986992148),(1237,100059115266068),(1238,69822948237334),(1242,531476438915391510),(1243,8523849836),(1257,508960089106333704),(1258,32439150157865),(1261,328785314464317460),(1262,531457195314110505),(1266,134156256845861),(1267,5704687666),(1269,328785314934104084),(1279,508960090381426720),(1281,436895897998401561),(1283,35737148137504),(1286,563012081197359145),(1291,508960089106317320),(1299,436889300727308305),(1305,8389402683),(1317,68725651185709),(1321,68725651447876),(1325,50583374045252),(1336,2576128491667288936085706539925510),(1339,5704704053),(1341,414377898519330841),(1350,1787965339506909190),(1353,8389304373),(1354,8389304379),(1358,563017030879158357),(1365,8389304340),(1369,100063477383175),(1376,128657491853432),(1378,1053962173263855674),(1382,35738289020969),(1392,116558433640501),(1394,292766415063457833),(1395,1053962173263904832),(1396,1053962173263806516),(1405,9076667383459068944550),(1407,53332018872345),(1408,1053962173263822902),(1409,4990076932854822215647017906151432),(1411,1139541012483833908),(1414,6174711875),(1423,62126769381408),(1426,572022027821768727),(1432,128657491853352),(1434,22541666254865),(1435,572022031445876783),(1450,139103993102500),(1460,328785315336847385),(1467,62126769553449),(1477,16845348956),(1485,26391030816776),(1486,53332153114677),(1491,8389304345),(1500,7010591510956178702456),(1503,572025879401341013),(1504,69827377766485),(1507,328785314866995220),(1509,9297974253752878801020),(1511,61026049794084),(1512,8523849813),(1514,9224480056518225862803),(1524,14499438109751106387972),(1526,3959857177),(1528,855784545454334101),(1536,1135009372893569078),(1546,7583834129),(1547,4169292948172920094745),(1549,508967237542551600),(1560,508960090515644448),(1567,2576145827663652890332513010057222),(1582,8389402715),(1597,6510256181),(1604,563009333223923732),(1612,116558433525781),(1619,69827377897517),(1650,69825498406943),(1651,391847256401567769),(1652,74356059205296692592320662),(1666,53332622934041),(1671,98960409002033),(1676,138546988621889),(1684,29140078370836),(1685,9002835366218879410324),(1687,46734747377691),(1703,4169292952571235082265),(1709,75566940623005555088785586),(1727,508966136890007597),(1729,62126769496111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1eec4138a030fb9 0x2efc41b4005905a 0x172c30f400b905a 0x20cc0508028801f) (w 0x161441382930b5a 0x18f4193800b0abe 0x1ddc411881d0996 0x1964000882d0a46)) (q (w 0xa2005c81f106e 0x1f8442e819708f6 0x2122008c04d1076 0x170c00881351782) (w 0x432c80a1136e 0x4631e804d1122 0xc0c1fe823f13a5 0x4342a380f309ce))) (q (q (w 0x21b419389ad0aea 0x239442987f9117a 0x101c448805f0022 0x132c31e80010016) (w 0x2f0430a40138ca2 0x1cdc2ee4015830a 0x2c2a58574802f 0x218a005c81d103e)) (q (w 0x6e0268849026a 0x400d802b0021 0x4631e804d1122 0x1bbc1ac87350a11) (w 0x9cc116848701e6 0xac1c883270026 0x2394429886d0ff2 0x2244026805f0022)))) (q (q (q (w 0x132c31e80010016 0x2e0008015058e 0x4416800f1539 0x2f042ef400f8cb2) (w 0x5a007c001001e 0x22a415b809b032e 0x22f447e87f9106e 0x20dc3fc820d01c2)) (q (w 0x400788e510a6 0x15bc266400b8016 0x3e000800b05fa 0x3a008c5cb02f1) (w 0x1624618400f9782 0x100451383d50c86 0x142434886930e52 0x181c30485e70b9a))) (q (q (w 0xadc23d802b0027 0x22f43fc82bf08e6 0x1ebc454885306d6 0x2c000800f11ca) (w 0x2e00080150996 0x3e0008bc10511 0x3c00acd191109 0x2e000800b0512)) (q (w 0x212416b836f0fdd 0x3e000882d0002 0x4a00bcb9d1095 0x11cc23d826f056e) (w 0x20cc41387dd0056 0x31ec00188230eee 0xb6c1b74013801e 0x18420087270da2))))) (q (q (q (q (w 0xfa42b88a17081a 0x11cc265862f0b3e 0x6c10286a48037 0x213c3bd883f1086) (w 0x4c3ef881d002e 0x2072009c00b001e 0x44c419401798f6 0x3c63d847f0b82)) (q (w 0x2c1b6800b0026 0x4e0398820801f 0x4007801b886e 0x21d401a824c803b) (w 0x123467287830866 0xd4c42b88910a4a 0x18f41b3842100ae 0x3c00e80010512))) (q (q (w 0x3c05380030016 0x28cc41b40038002 0x2e1638a77103e 0xa2007c0010009) (w 0x17fc15785c918ba 0xe8c1a485e51836 0x63c519881f0c3a 0x11cc07a857d0a8e)) (q (w 0xf04265882713fe 0x1f7429187771046 0x764198001105a 0x2f3c14a81ed0dd9) (w 0x1c2460d85f1010a 0x1a4c28487670eb2 0xc4413840507d6 0x20bc4a18a5b0a9e)))) (q (q (q (w 0x2ac419801d01ea 0x1f7429187771046 0x7641b8001105a 0x184428482e7094d) (w 0x2a74644868308de 0x172c42680f5141a 0x1f74291801d1066 0x441688371046)) (q (w 0x1fbc3cf88e0803b 0x74010c8950f36 0x2a012c0030002 0x148c0268b0d0f3a) (w 0xc00e82d7004a 0x453b88e48017 0xc00e800b004b 0x214c549881c8017))) (q (q (w 0x2e000800b1092 0x11cc60d84e30af9 0xf043ee82b7104e 0x1494419826f001a) (w 0x2c000882d0cae 0x31ec01340038006 0x834352401d85ae 0x400e80028053)) (q (w 0x2122001c00b04de 0xe0008003002e 0x44728a3308b9 0x4008810a8017) (w 0x1014090831e8023 0x1be434881ef052a 0x1b3c2e685c507ee 0x182436986d10db6)))))) (q (q (q (q (q (w 0xd42e9848d0bb2 0x11cc4ff81b5038a 0x22f447e8a03056e 0x443d788a90ff2) (w 0x1904005852506d6 0x28cc1af883a8017 0xdb4001800b10a6 0x400d40038006)) (q (w 0x5e4f2896e8017 0x1812005c0030015 0xe0442b401b8d32 0x1fe200ec8851466) (w 0x7421f87910036 0x14940058605161a 0x6e00080030512 0x443fc85a71109))) (q (q (w 0x400182890036 0x2c7c0bc40118016 0x4441e87df038e 0x4600580010006) (w 0x1b4c1fb89dd08e1 0x71401a85d3091a 0x18141cb89ff036a 0x21c43c187e310ea)) (q (w 0x108400082890a4a 0x6e21083950c82 0x6c41e85a70fbd 0x4400580030842) (w 0x22943d580908007 0x240447d800111c6 0xc005c7f7106a 0x2a743f684608023)))) (q (q (q (w 0x21ac32f847300d2 0xd9447d88bb0702 0xc3fb800111c6 0x24043fb80110152) (w 0xfec1c440118006 0x194424c80ca8037 0xb653b8834803b 0xc6428800111c6)) (q (w 0x71c07140398006 0xe4292836d1106 0x400188e30022 0x461ab88208007) (w 0x41448d191041 0xee1a980728073 0x8ec31c40398072 0x1062f9864d06ee))) (q (q (w 0x44168bd1106d 0x207c35c82c6808b 0x44168531152a 0x1812023c0010c3e) (w 0x20dc02388210f22 0x440e88230eee 0x45498020808f 0x12e00080208093)) (q (w 0x244427404d94ee 0x1343bd883f0fbe 0x94429404b8096 0xfb2012c0470096) (w 0x329c0bc404781ce 0x4012836b0097 0x13e5e88288809b 0x1112026c04d0002))))) (q (q (q (q (w 0x56c03e83eb0b9a 0xd401180518722 0x1ebc1b58179117a 0x1fe400088e51152) (w 0x134472801510a6 0xdaa00ac0250002 0x8f407f85310d72 0x1ae2011c00102f2)) (q (w 0x1dfc3c8404d8a62 0x15654a885710b2 0x14c402a8c010d0d 0x414481790702) (w 0xc01280150046 0x8c14485310d72 0x94001801502f2 0xdac01240238002))) (q (q (w 0xb0421384ac80ab 0x214c3fc8055110a 0x4011802502f2 0x39c05288bc80ab) (w 0x5e447288a90e62 0x16642987f90002 0x57c21684bd03b5 0x3142b080b30a8a)) (q (w 0x12fc27681991056 0x1c409c405f8002 0x18a42098151011a 0xcfc31b8439062a) (w 0x80c14b83d680c3 0xc8c11483790c72 0x9f2032c23d064a 0x47408d8079026e)))) (q (q (q (w 0xfa42cf85c100ca 0xc3433489730dde 0x122403080d71796 0x1ebc31b805f11de) (w 0xd416f833f1152 0x7741af886d13ba 0x174c02c87d7047a 0x214c4728641117a)) (q (w 0x40bc87f9056e 0x4341c6832280bf 0x19c05d81550da6 0xc4c125880700b6) (w 0x17c102821d044a 0xb7c45e80350ba6 0xcfc0ee835f10da 0x22a43d780590fae))) (q (q (w 0x5e415b864111ca 0x16642987f90002 0x3c418c81ad0be1 0x35fa02dc6410ad6) (w 0x1a4412485c50816 0x31c28e84ab063a 0x1b4c5f4848d01be 0x1fc02d80351a5e)) (q (w 0x1b8c388873f0ec2 0x6cc36c86430d1e 0x281c5668c151b06 0x1874175862d090e) (w 0x17448485d310da 0x1fe415b8059110a 0x1ebc454885300aa 0xf040bc802311ca))))))) (q (q (q (q (q (q (w 0x40128637002a 0x1c00940238006 0x9bc012c2890c0a 0x29dc40f40558002) (w 0xce019882c80b3 0x14202dc0830c3d 0x1f744138051806a 0xb7c4488ab314ee)) (q (w 0xcc1b1805b00b2 0xd8c2fd40338156 0x4019881d0fbe 0x4012802300aa) (w 0xd7415882fa804b 0xf04006862f0cce 0x133c17d4033854a 0x474114882f0c72))) (q (q (w 0xeac1918321013e 0x34317803306f2 0x1ddc41182a50782 0x207c3ee89dd05be) (w 0x34317882880ab 0x18fc2e9805480b3 0xadc16f8283006a 0x208c3ee8827103e)) (q (w 0x19fc000882d0162 0x27c1bc826f0156 0xa9402c80330756 0x101c000802680ab) (w 0x17f402a8a7704de 0x8c012826f06c6 0xac46ad40278006 0xc4202ac66706ba)))) (q (q (q (w 0x2ddc1bc866706ba 0x16e1e087dd1042 0xa8c02d80f31355 0xa241528059001a) (w 0x41a02fc0010c0a 0x11fc020869b0a6e 0xa941e0800d0c5e 0x1f7456688208083)) (q (w 0x18420389e680c3 0x17c01983790082 0xa9402c80270512 0xc0118001004a) (w 0x215c0288420804b 0x1e0c3f1887506ce 0x6400380a710e2 0x941b680010512))) (q (q (w 0x1042013c0030046 0xac434d866b0bca 0xa94006862f0a6e 0xa9402c87e315ce) (w 0x1584245866a8067 0xf0400685370562 0x22400f4041854a 0xd6c02b401f854a)) (q (w 0xf0400682b10cce 0x14615280010032 0x2cc45808ae51589 0xd9c00f803300a2) (w 0xf04152842100b2 0x9400c836d004e 0x6600180010046 0x14c00a836d0061))))) (q (q (q (q (w 0x120456040158032 0x199c2b185f30756 0x8f41e080190cd6 0x2142011c0150006) (w 0x400c88e3005a 0x12642d084e6804b 0x21ac0998ce711da 0x199c1bc83a3075a)) (q (w 0x193c1588bd50cd6 0x1f5431b823d0782 0xc00a802510a2 0x17dc33040278032) (w 0xc60ef81d70756 0xce25f84db11d9 0x136422384611911 0x8f447d80230ac6))) (q (q (w 0x5401980e70a62 0x400c88e30006 0xc611e80308047 0x1514226846111ad) (w 0x9c01980310046 0x447187d501ce 0x54012890111f6 0x1a22011c0190006)) (q (w 0x9e2e585310cbe 0x8c1af837b10d6 0x238c48088fb004a 0xd92011c0010032) (w 0x2144298802d0d72 0x4471805d11f6 0x6448080231106 0x7e00f8ac08047)))) (q (q (q (w 0x17dc242820f0ac5 0xac4333866b123a 0x16400683c10a6e 0x1743ea801f054a) (w 0x941b683671106 0x5401182a500b2 0x4001801911c6 0x5610a88e48007)) (q (w 0x1fe453d82110115 0x14943d788370fae 0x542928b0d066a 0x8441640158002) (w 0x1b2a00ccbd10002 0x9241088209055e 0xcdc11488fd16d2 0x2cd45e38145021a))) (q (q (w 0x2fb443682f10742 0x22f43fc8c9900d2 0x1ebc45488370c7e 0x400186530032) (w 0x2f444424015802a 0x433a80150512 0x6654a881e802b 0x250c41783f30c3a)) (q (w 0x14c4128800f047a 0xea4000882d0f76 0x3e00a80490006 0x2fb443687a5058d) (w 0x3c41b87d70ff2 0x7e2f787b6801f 0x6bc340810d0bad 0x3b44f585e113b6)))))) (q (q (q (q (q (w 0x8e14480110012 0x7c011876b0121 0x15cc3028ae1068a 0x4412a80150006) (w 0x3e000800f0512 0x462ef85231495 0x1964000893b0041 0x24ac4364015808a)) (q (w 0x1fe40798d29058e 0x4022801511ca 0x20b41638018802b 0x1ae441940198002) (w 0x20b441b85310032 0x191414e40198002 0x8f40ee80f9033e 0x401080f31302))) (q (q (w 0x441464021867a 0x4600c80010042 0x23f40b880290519 0x6400888e50ff2) (w 0x3c0008003002a 0x3c0008038801f 0x181c20582488023 0x197c18282950522)) (q (w 0x294c34381c30366 0x343c41383c716ee 0x20843ee85310c0a 0xa2418b8777106e) (w 0x102c25540158002 0xa4430380f10492 0x2a34182873d052a 0x185c0e181b316ee)))) (q (q (q (w 0xb044958301078e 0x2a4c3d788a90ff2 0x3cc03984370c0a 0x3c1448011002a) (w 0x3e00183170002 0x461b580010095 0x1a458182b702f1 0x443eb87f9117a)) (q (w 0x194c000833906d6 0x2f4412a40118c6e 0x4600080110512 0xea431b889500e9) (w 0x2e9c3e18074802b 0x15c31b8001002a 0x3fa00ac6530752 0x5411e8179009a))) (q (q (w 0x56008800106d6 0x2a5435c80471555 0x54144853102f2 0x56001800f0002) (w 0xea4073850b0661 0x9543eb87f90672 0x4008801511ca 0xc00782e90ca6)) (q (w 0x1e641e584b88023 0xbf43298001099a 0x4266860f073e 0x5617482fd0ca6) (w 0x3540bc401997a2 0x541b58001117a 0x4945c582e28043 0xea457d8ce9046e))))) (q (q (q (q (w 0x5401085310032 0xe7c17486370ca6 0x66000804f002b 0x400c83531109) (w 0x12741674019802a 0x8619d82e9024a 0x35c0008aab0511 0x8e31b82211a56)) (q (w 0x14c401186b902f1 0x8e00080150512 0x201c11b8581059d 0x961cf833b0042) (w 0x34ac5e5835b17e1 0x2214012822102f2 0x5400c80570046 0x400786370022))) (q (q (w 0x353c470400f8006 0x4641688b30fde 0x3a00ac8470fb9 0x31ec002401984de) (w 0x9245cd8774800b 0xadc0348bc7015e 0x2cd40588827103e 0x141b180150f4a)) (q (w 0x1600082510022 0x4668285250021 0x1645748bed1589 0x151c008806306c6) (w 0xea432b835d0576 0x3418b8019000a 0xc00781590002 0x400785150026)))) (q (q (q (w 0x14940158476800b 0x1fbc4ea88628023 0x195c0c1841a8027 0x209c40f82b70022) (w 0x208c3bb87dd1066 0x4a008c00d105a 0x26d2008c01118f6 0x30fc4178a71164a)) (q (w 0x104413884490bce 0x147434d85c1160e 0x3431785130a5e 0x5659b87771046) (w 0x13b449c80370035 0x9ea00cc001025a 0x179c23681370e9e 0x2c1c208860909f2))) (q (q (w 0xadc3bb88230b82 0x7cc0ba82788037 0x32c16a861907c2 0x167c1028153093e) (w 0x12244a184a707d2 0x2ba42d58019105e 0x123400d869b0a6e 0x18f43328035002a)) (q (w 0x164006862f0ca6 0x2c43ee82b70eee 0x56000882d104e 0x106c2f9806315d1) (w 0xcf4006881f002a 0x440a6805903ba 0x56000836304de 0x660798d290fc1)))))))) (q (q (q (q (q (w 0x744129852f030d 0x82c109816504e2 0x64c59b81e50cd2 0x1f943b787e90fea) (w 0x199416c80f3007a 0x4c00c82d9125e 0x782009c3bb0276 0x4c20d85f300c6)) (q (w 0x440a68059002a 0x3c006836304de 0x1600180050002 0x14dc5bb864b15d1) (w 0x1c15280590d36 0x20843ee84370162 0x4144800d0c5e 0x5c352400788fe))) (q (q (w 0x46000828901e6 0x1a6a009c0010075 0x4400982a50992 0x18bc23f800701e6) (w 0x14144800f001a 0x10dc03940078002 0x16a008c001000a 0xd4c05882a500b2)) (q (w 0x340008821086e 0x641d880548027 0xc04495805905aa 0x440398353054a) (w 0xa24003801301e6 0xc3298001000a 0x16007800d0c5e 0x34ac1568125085d)))) (q (q (q (w 0x4611b825e800f 0x4e1448aff02b1 0x1c217887709e1 0x10ac24380131a56) (w 0x18bc002836d001a 0x40018653001e 0x4c06b84a88027 0x3421584870a4a)) (q (w 0x14000836d0512 0x167a009c003001e 0x14741028c3f0822 0x2f1c59a84a9182e) (w 0x12ac1f483eb09de 0x11e200ac0e70c5e 0x10c00e850709e6 0xa9402c82e90d36))) (q (q (w 0x244388783002a 0x194c0ac801f0ae6 0x10ac24382fd0162 0x18bc1b68289001a) (w 0x3c00280010006 0x16ec1c140178026 0x144c2f189430be6 0x1e0c00a82a5002e)) (q (w 0x15cc00480e710e2 0xdb41448159003e 0x2c4006842b090e 0x3c00982fd0002) (w 0x231a004c003000a 0xba43298d2b0022 0x6a41dc40118676 0x1ea409282390662))))) (q (q (q (q (w 0xd4c008842f0626 0xba419d86530002 0x24e40a780408023 0x34ac21c88c7093e) (w 0xcec006842b0002 0x56317836d0596 0x1a6c2d1841f0cd5 0xc4c2cd87a9000e)) (q (w 0x342158653085e 0x10a003c2a50c5e 0x1c2cf801500a2 0x44152805907f6) (w 0x4c004839f06ce 0x141b682e90856 0x4007862f001a 0x2c002c0030ca6))) (q (q (w 0x238c07984568013 0x240008005106a 0xd8c0ae886a8017 0x834004800111c6) (w 0x1441a87f70016 0x143fb802f001f 0xac456040118016 0x1641d8835d0cce)) (q (w 0x3c02982a50a02 0x24006800b0022 0xc00286530002 0x23ea005c35f0013) (w 0xdac005886b004e 0x2404004800111c6 0xec45dc400b800a 0xcec1cf8021059e)))) (q (q (q (w 0x220c02e87d506ca 0x14471800b00a6 0x2e00180090002 0xcc2006c2690431) (w 0xcec1748653007e 0x220c02e87d5073e 0x4471800b06da 0x3e0018009000a)) (q (w 0xd943fb82b30785 0x2c1b6888300ba 0x14004800111c6 0x236a008c00f06f2) (w 0x1c6958b55001a 0x44152805907f6 0xe7c1b3800f0766 0x220c02e87d506ca))) (q (w 0xba4005836d00a6 0x1447180090c6e 0x10006 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h64 h84 h94 h100 h116 h120 h124 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z854 65),(R Z1791 u51 51),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z270 u5 5),(R Z4075 u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1125,Z2052,Z3166⟩,⟨⟨Z481,(R Z4165 u124 124),Z481,Z481⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3446⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z35,Z4019,Z35,Z35⟩,(R u114 Z908 114),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z339 7),(R Z4095 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2117,Z3231⟩,⟨Z515,(R (R Z1363 u28 28) u155 155),Z2340,Z3633⟩,⟨(R u71 Z740 71),Z1580,(R u116 (R u115 Z2626 115) 116),Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u37 Z1913 37),(R u57 Z3003 57)⟩,⟨⟨(R u1 Z396 1),Z4114,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1200,Z2165,Z3300⟩,⟨Z551,(R (R Z1442 u84 84) u124 124),Z2372,Z3750⟩,⟨(R u14 Z771 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2753,Z3945⟩⟩,⟨⟨⟨Z157,Z4055,Z157,Z157⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨⟨Z450,(R Z4136 u120 120),Z450,Z450⟩,(R u57 Z1250 57),Z2219,Z3352⟩,⟨Z599,(R u94 Z1528 94),Z2411,Z3825⟩,⟨(R Z807 u78 78),(R u37 (R u1 Z1678 1) 37),Z2799,(R Z3983 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4005 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z866,Z1825,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4079 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R u57 Z2067 57),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z488 u78 78),(R u94 Z1315 94),(R u101 Z2316 101),Z3491⟩,⟨(R u7 Z707 7),Z1562,Z2482,Z3912⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),Z4099,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z525,Z1375,(R u14 Z2344 14),Z3645⟩,⟨(R u71 Z748 71),Z1586,(R u115 (R Z2646 u113 113) 115),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R Z3024 u51 51)⟩,⟨⟨(R u65 Z415 65),Z4118,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1205,Z2169,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1468 u30 30) u157 157),Z2383,Z3756⟩,⟨Z775,(R u94 Z1633 94),Z2767,Z3949⟩⟩,⟨⟨⟨Z161,(R Z4061 u120 120),Z161,Z161⟩,(R Z1073 u69 69),Z2011,(R u57 Z3124 57)⟩,⟨⟨Z454,Z4140,Z454,Z454⟩,(R u121 Z1265 121),Z2250,Z3373⟩,⟨(R Z625 u5 5),(R u94 Z1535 94),Z2420,Z3868⟩,⟨(R u1 Z814 1),Z1712,Z2810,(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z322 71),Z4083,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u94 Z3193 94)⟩,⟨Z496,(R u94 Z1326 94),Z2325,Z3519⟩,⟨(R u7 Z716 7),Z1566,Z2486,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u51 51),Z1905,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z366 71),(R Z4103 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2144,Z3258⟩,⟨Z538,Z1390,(R u14 Z2348 14),Z3665⟩,⟨(R u14 Z759 14),Z1592,(R u37 Z2712 37),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4047 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R u101 Z1938 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u65 Z430 65),(R Z4126 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2191 u44 44) u171 171),Z3319⟩,⟨Z579,(R (R Z1472 u30 30) u157 157),Z2392,Z3773⟩,⟨Z783,(R u94 Z1643 94),(R Z2776 u50 50),Z3953⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,Z1080,Z2026,(R u121 Z3138 121)⟩,⟨⟨(R u14 Z458 14),Z4146,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1274 121),(R (R Z2270 u100 100) u124 124),Z3386⟩,⟨(R u14 Z653 14),(R u94 Z1544 94),Z2433,(R Z3900 u84 84)⟩,⟨(R u1 Z823 1),(R Z1735 u50 50),(R Z2832 u51 51),(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1165 71),(R u121 Z2102 121),(R u94 Z3204 94)⟩,⟨Z503,Z1352,(R u14 Z2333 14),Z3609⟩,⟨(R u7 Z725 7),Z1572,(R u116 (R u114 Z2579 114) 116),Z3920⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z961 115),(R u37 Z1909 37),(R u121 Z2982 121)⟩,⟨⟨Z386,(R (R Z4110 u100 100) u120 120),Z386,Z386⟩,Z1196,Z2152,Z3262⟩,⟨Z545,Z1421,Z2361,Z3689⟩,⟨Z765,Z1603,(R u101 Z2736 101),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4051,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z441 14),Z4130,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u57 Z1242 57),Z2207,Z3325⟩,⟨Z595,(R u94 Z1476 94),Z2404,Z3820⟩,⟨Z801,Z1659,Z2788,Z3959⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4069,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1097 u30 30) u150 150),Z2031,(R u121 Z3149 121)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R u121 Z1280 121),Z2276,Z3424⟩,⟨(R u14 Z663 14),Z1553,Z2444,Z3904⟩,⟨(R u65 Z843 65),(R u114 Z1758 114),(R Z2856 u120 120),(R Z3997 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z859 u113 113),(R Z1813 u100 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4076 u124 124),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1129,(R (R Z2058 u100 100) u120 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z482,(R Z4166 u124 124),Z482,Z482⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3472⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u114 Z909 114),(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z340 7),(R Z4096 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),Z2124,(R (R Z3232 u64 64) u191 191)⟩,⟨Z519,(R (R Z1364 u28 28) u155 155),Z2341,Z3635⟩,⟨(R u71 Z742 71),Z1583,(R u116 (R u115 Z2627 115) 116),Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4038 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1201,Z2166,Z3306⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1445 u84 84) u124 124),(R Z2379 u78 78),Z3752⟩,⟨(R u14 Z772 14),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2755,Z3946⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u14 Z451 14),(R Z4137 u124 124),(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1251 57),Z2220,Z3353⟩,⟨(R u14 Z602 14),(R u94 Z1530 94),Z2414,Z3852⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1692 65) 101),(R Z2803 u120 120),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,Z1831,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z319 71),(R Z4080 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z490,(R u94 Z1319 94),(R u101 Z2317 101),Z3500⟩,⟨(R u7 Z710 7),Z1563,Z2483,Z3913⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,Z918,(R u101 Z1899 101),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z526,Z1381,(R u14 Z2345 14),Z3651⟩,⟨(R u71 Z749 71),Z1588,Z2700,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u65 Z418 65),Z4119,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1206,Z2170,(R (R Z3316 u120 120) u124 124)⟩,⟨Z573,(R (R Z1469 u30 30) u157 157),Z2385,Z3757⟩,⟨Z776,(R u94 Z1636 94),Z2768,Z3950⟩⟩,⟨⟨⟨Z162,(R Z4062 u124 124),Z162,Z162⟩,(R Z1075 u69 69),Z2022,(R u121 Z3132 121)⟩,⟨⟨Z455,(R Z4143 u120 120),Z455,Z455⟩,(R u121 Z1268 121),Z2253,Z3382⟩,⟨(R (R Z646 u69 69) u78 78),(R u94 Z1537 94),Z2427,Z3895⟩,⟨(R u1 Z817 1),Z1723,Z2815,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z327 71),Z4084,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R u94 Z3194 94)⟩,⟨Z497,(R u94 Z1331 94),Z2329,Z3524⟩,⟨(R u7 Z720 7),Z1568,Z2487,Z3917⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z943 u51 51),(R u37 Z1906 37),(R u121 Z2979 121)⟩,⟨⟨(R u71 Z367 71),(R Z4105 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,Z2145,Z3259⟩,⟨Z540,Z1391,(R u14 Z2349 14),Z3666⟩,⟨(R u14 Z761 14),Z1597,(R u37 Z2714 37),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4048,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u101 Z1939 101),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u65 Z431 65),(R Z4127 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1233 u84 84) u120 120),(R (R Z2193 u44 44) u171 171),Z3321⟩,⟨Z588,(R Z1473 u157 157),Z2394,Z3774⟩,⟨Z790,(R u94 Z1644 94),(R Z2778 u50 50),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4066,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1083,Z2028,(R u121 Z3142 121)⟩,⟨⟨(R u14 Z459 14),(R Z4149 u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,(R u121 Z1276 121),(R (R Z2273 u100 100) u124 124),Z3388⟩,⟨(R u14 Z656 14),(R u94 (R Z1547 u78 78) 94),Z2434,Z3901⟩,⟨(R u1 Z830 1),(R Z1737 u50 50),(R u115 Z2843 115),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z897 114),(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1167 71),(R u121 Z2106 121),Z3205⟩,⟨Z509,Z1353,Z2335,Z3610⟩,⟨(R Z728 u143 143),Z1574,(R u116 (R u114 Z2580 114) 116),Z3921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z964 u84 84),(R u37 Z1910 37),Z2999⟩,⟨⟨Z387,(R (R Z4111 u100 100) u124 124),Z387,Z387⟩,Z1197,Z2154,Z3263⟩,⟨Z546,Z1423,Z2366,Z3690⟩,⟨Z768,Z1606,(R u101 Z2742 101),Z3942⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,Z1054,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57)⟩,⟨⟨Z443,Z4131,Z443,Z443⟩,(R u57 Z1244 57),Z2209,Z3327⟩,⟨Z596,(R u94 Z1483 94),Z2406,Z3821⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z263,Z4070,Z263,Z263⟩,(R (R Z1098 u30 30) u150 150),Z2033,(R u121 Z3150 121)⟩,⟨⟨Z470,(R (R Z4162 u120 120) u124 124),Z470,Z470⟩,Z1282,(R u37 Z2278 37),Z3425⟩,⟨(R u14 Z665 14),Z1554,Z2450,Z3905⟩,⟨(R u65 Z845 65),(R Z1760 u100 100),Z2862,(R Z3998 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4003,(R u1 Z7 1),(R u1 Z7 1)⟩,Z864,Z1819,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z305 7),Z4077,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R (R Z2060 u100 100) u120 120),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2310 101),Z3488⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1559,Z2462,Z3910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z910 114),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),(R Z4097 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2135,(R (R Z3233 u64 64) u191 191)⟩,⟨Z522,(R (R Z1365 u28 28) u155 155),(R u14 Z2342 14),Z3641⟩,⟨(R u71 Z745 71),Z1584,(R u116 (R u115 Z2630 115) 116),Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z993 u52 52) u148 148),(R Z1931 u166 166),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z401 1),Z4116,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1202,Z2167,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1446 u84 84) u124 124),(R Z2380 u78 78),Z3753⟩,⟨(R u14 Z773 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2757,Z3947⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R Z1070 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u14 Z452 14),Z4138,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1253 57),Z2221,Z3359⟩,⟨(R u14 Z605 14),(R u94 Z1531 94),Z2415,Z3854⟩,⟨(R Z810 u78 78),(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z320 71),Z4081,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R u57 Z2074 57),(R u94 Z3188 94)⟩,⟨Z493,(R u94 Z1320 94),(R u101 Z2320 101),Z3501⟩,⟨(R u7 Z713 7),Z1564,Z2484,Z3914⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4025,(R u1 Z41 1),(R u1 Z41 1)⟩,Z919,(R u101 Z1901 101),(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R Z360 u136 136),Z4101,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1187,(R (R Z2142 u58 58) u170 170),Z3240⟩,⟨Z529,Z1388,Z2346,Z3661⟩,⟨(R u71 Z751 71),Z1589,(R u37 Z2703 37),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u101 Z1936 101),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),(R Z4124 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1210,Z2185,Z3317⟩,⟨Z575,(R (R Z1470 u30 30) u157 157),Z2388,Z3767⟩,⟨Z777,Z1641,Z2769,Z3951⟩⟩,⟨⟨⟨Z163,Z4063,Z163,Z163⟩,Z1076,Z2023,(R u121 Z3136 121)⟩,⟨⟨Z456,(R Z4144 u124 124),Z456,Z456⟩,(R u121 Z1270 121),Z2256,Z3384⟩,⟨(R (R Z647 u69 69) u78 78),(R u94 Z1539 94),Z2430,Z3896⟩,⟨(R u1 Z819 1),Z1725,Z2821,(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4013 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z887 u50 50),(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z328 71),Z4085,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R u94 Z3199 94)⟩,⟨Z499,Z1338,Z2330,Z3525⟩,⟨(R u7 Z722 7),Z1569,(R u57 Z2506 57),Z3918⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4031 u124 124),(R Z61 u130 130),(R Z61 u130 130)⟩,Z954,(R u37 Z1907 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u71 Z369 71),(R Z4106 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,Z2148,Z3260⟩,⟨Z541,Z1392,Z2356,Z3668⟩,⟨(R u14 Z762 14),Z1598,(R u37 Z2716 37),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨⟨Z436,Z4128,Z436,Z436⟩,Z1235,(R (R Z2194 u44 44) u171 171),Z3322⟩,⟨Z593,(R u94 Z1474 94),Z2395,Z3811⟩,⟨Z791,(R u94 Z1645 94),(R u114 Z2784 114),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4067 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1088,Z2029,(R u121 Z3143 121)⟩,⟨⟨Z460,(R Z4150 u124 124),Z460,Z460⟩,(R u121 Z1277 121),(R (R Z2274 u100 100) u124 124),Z3390⟩,⟨(R u14 Z657 14),(R u94 (R Z1550 u78 78) 94),Z2435,Z3902⟩,⟨(R Z833 u145 145),(R u114 Z1755 114),Z2847,(R (R Z3995 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4017,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z899 114),(R u101 Z1889 101),(R u121 Z2933 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4089,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),(R u121 Z2109 121),Z3211⟩,⟨Z512,Z1358,(R u14 Z2336 14),Z3613⟩,⟨(R u71 Z736 71),Z1577,(R u116 (R u114 Z2583 114) 116),Z3922⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u37 Z1911 37),(R u57 Z3000 57)⟩,⟨⟨(R u1 Z389 1),(R Z4112 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1198,Z2161,Z3293⟩,⟨Z547,Z1426,Z2367,Z3691⟩,⟨(R u14 Z769 14),Z1614,(R u101 Z2746 101),Z3943⟩⟩,⟨⟨⟨Z155,(R Z4053 u100 100),Z155,Z155⟩,Z1056,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R u14 Z446 14),Z4132,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u57 Z1245 57),Z2217,Z3328⟩,⟨Z597,Z1499,Z2408,Z3823⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4071,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1100 u30 30) u150 150),Z2034,Z3155⟩,⟨⟨Z476,(R Z4163 u120 120),Z476,Z476⟩,Z1288,(R u37 Z2285 37),Z3427⟩,⟨(R u14 Z670 14),Z1555,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u65 Z849 65),Z1765,Z2863,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,Z865,Z1822,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),Z2064,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z487 u78 78),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3489⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1560,Z2464,Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z911 u84 84),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),(R Z4098 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨Z523,(R (R Z1366 u28 28) u155 155),Z2343,Z3644⟩,⟨(R u71 Z746 71),Z1585,(R u115 Z2639 115),(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨⟨(R Z410 u137 137),Z4117,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1203,Z2168,(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1447,Z2382,Z3754⟩,⟨(R u14 Z774 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2762,(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z160,Z4058,Z160,Z160⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R u14 Z453 14),Z4139,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1254 57),Z2222,Z3372⟩,⟨(R u14 Z609 14),(R u94 Z1533 94),Z2418,Z3866⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),Z2808,(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R u57 Z2076 57),Z3192⟩,⟨Z494,Z1322,(R u101 Z2322 101),Z3505⟩,⟨(R u7 Z714 7),Z1565,Z2485,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u71 Z365 71),Z4102,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3253⟩,⟨Z535,Z1389,(R u14 Z2347 14),Z3663⟩,⟨Z758,Z1590,(R u37 Z2706 37),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z424 65),(R Z4125 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,Z2188,Z3318⟩,⟨Z576,(R (R Z1471 u30 30) u157 157),Z2389,Z3769⟩,⟨Z778,Z1642,Z2773,Z3952⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,Z1077,Z2025,(R u121 Z3137 121)⟩,⟨⟨(R u14 Z457 14),Z4145,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u121 Z1271 121),Z2262,Z3385⟩,⟨(R (R Z649 u69 69) u78 78),(R u94 Z1541 94),Z2432,(R Z3899 u84 84)⟩,⟨(R u1 Z821 1),Z1727,(R Z2829 u51 51),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z889 u50 50),(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u94 Z3200 94)⟩,⟨Z500,Z1341,Z2332,Z3545⟩,⟨(R u7 Z723 7),Z1571,(R (R Z2511 u50 50) u51 51),Z3919⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u115 Z958 115),(R u37 Z1908 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u71 Z370 71),(R Z4107 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1195,Z2150,Z3261⟩,⟨Z544,Z1393,Z2358,Z3670⟩,⟨Z764,Z1600,(R u37 Z2719 37),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4050,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),Z1958,Z3105⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,(R u57 Z1239 57),(R (R Z2195 u44 44) u171 171),Z3324⟩,⟨Z594,(R u94 Z1475 94),Z2401,Z3816⟩,⟨Z794,Z1657,(R u114 Z2786 114),Z3958⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4068,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1089,Z2030,(R u121 Z3144 121)⟩,⟨⟨Z464,Z4151,Z464,Z464⟩,(R u121 Z1279 121),(R (R Z2275 u100 100) u124 124),Z3413⟩,⟨(R u14 Z661 14),(R u94 (R Z1551 u78 78) 94),Z2439,Z3903⟩,⟨(R u65 Z840 65),(R u114 Z1757 114),(R u115 Z2850 115),(R (R Z3996 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z907,(R u101 Z1890 101),(R u121 Z2934 121)⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,(R u71 Z1171 71),Z2112,Z3229⟩,⟨Z514,(R (R Z1362 u28 28) u155 155),(R u14 Z2339 14),Z3632⟩,⟨(R u71 Z739 71),Z1579,(R u114 (R Z2592 u113 113) 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,(R u37 Z1912 37),(R u57 Z3002 57)⟩,⟨⟨(R u1 Z392 1),(R Z4113 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1199,Z2164,Z3294⟩,⟨Z548,Z1432,Z2369,Z3696⟩,⟨(R u14 Z770 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2748 u113 113),Z3944⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57)⟩,⟨⟨(R u14 Z447 14),Z4133,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1248 57),Z2218,Z3351⟩,⟨Z598,(R u94 Z1527 94),Z2409,Z3824⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R u114 Z2798 114),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4072,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R Z1101 u30 30) u150 150),Z2035,Z3158⟩,⟨⟨Z480,(R Z4164 u120 120),Z480,Z480⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3443⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u65 Z851 65),(R Z1788 u51 51),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
