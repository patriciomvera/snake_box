import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 136903762043093) (lf 3375385)) (node (lf 7674638256168252833928) (lf 93694038668630720082395158) (lf 123709890896033) (lf 3375461)) (node (lf 120409073885339) (lf 105015911309487) (lf 128108608430249) (lf 1867876)) (node (lf 55528357404707) (lf 1794253) (lf 16712130775) (lf 55528357404707))) (node (node (lf 13221798021) (lf 91277957943850287122169894) (lf 8265118743802991411352) (lf 3457321)) (node (lf 46731190509573) (lf 66524279136281) (lf 15504007331) (lf 3506547)) (node (lf 6375858207) (lf 106115691421857) (lf 1941613) (lf 6375858207)) (node (lf 15369281669) (lf 53331750395977) (lf 1040507) (lf 15369281669))) (node (node (lf 756688309946753156) (lf 106114751783081) (lf 53332555767837) (lf 3277119)) (node (lf 47832446984211) (lf 4362575931) (lf 1892455) (lf 3473789)) (node (lf 35736342732825) (lf 125908377215173) (lf 140203773452463) (lf 35736342732825)) (node (lf 127005875298467) (lf 14698602707) (lf 140204310257855) (lf 127005875298467))) (node (node (lf 1433759) (lf 12282388627) (lf 69825498701911) (lf 3424597)) (node (lf 10330428900450345598984) (lf 864795044787617948) (lf 1908841) (lf 102266124582956)) (node (lf 123708011454609) (lf 15436792007) (lf 2056403) (lf 123708011454609)) (node (lf 128104447402121) (lf 990909030104334484) (lf 3252619) (lf 128104447402121)))) (node (node (node (lf 10872832132) (lf 130303739125925) (lf 136903762043081) (lf 3490073)) (node (lf 10403094675) (lf 93696104730989123407757334) (lf 1013431976446263456) (lf 3539301)) (node (lf 85837127663781805736280084) (lf 140200551833775) (lf 136904835670185) (lf 2080894)) (node (lf 55528357404677) (lf 1679437) (lf 17114783927) (lf 55528357404677))) (node (node (lf 40134925950981) (lf 16040468655) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 14295408787) (lf 1531963) (lf 59930162274341) (lf 3408249)) (node (lf 14966595743) (lf 869299194305052832) (lf 7315693645) (lf 14966595743)) (node (lf 56627600613411) (lf 123709085524113) (lf 17114816747) (lf 56627600613411))) (node (node (lf 900812294652559497) (lf 797232803100295312) (lf 6241820701) (lf 3211591)) (node (lf 100615985504407) (lf 4362575917) (lf 108203214755541699262988326) (lf 117657945423896)) (node (lf 87046201075363972919820304) (lf 125907840311429) (lf 974899) (lf 87046201075363972919820304)) (node (lf 1035927981531660455) (lf 1744981) (lf 1148555359906676926) (lf 1035927981531660455))) (node (node (lf 5435957257) (lf 12685041813) (lf 140202833862871) (lf 3359063)) (node (lf 88520954912905) (lf 34638576148511) (lf 66527500755017) (lf 1490998)) (node (lf 6644080675) (lf 12101532530700077023240) (lf 1728691) (lf 6644080675)) (node (lf 1044931881915941000) (lf 12618104422856248672278) (lf 3482023) (lf 1044931881915941000)))) (node (node (node (lf 2483200005) (lf 8707709976289488486540) (lf 123709622493337) (lf 3440927)) (node (lf 14161240211) (lf 1107989974220161190) (lf 7181475939) (lf 3506535)) (node (lf 8117414157133615939732) (lf 1581121) (lf 7181459499) (lf 8117414157133615939732)) (node (lf 11611185315) (lf 14027432077) (lf 2039929) (lf 11611185315))) (node (node (lf 40134926082057) (lf 16040452263) (lf 14967070875) (lf 3473719)) (node (lf 10537312389) (lf 105016045559979) (lf 13134568226422339960868) (lf 3506553)) (node (lf 12819095703) (lf 46734412161093) (lf 130307497500845) (lf 12819095703)) (node (lf 56628540137507) (lf 5839167571) (lf 16846119099) (lf 56628540137507))) (node (node (lf 95118293082253) (lf 3691405331) (lf 123709890928797) (lf 3490121)) (node (lf 963857191877664914) (lf 106115557187757) (lf 131407277777063) (lf 94568469331996)) (node (lf 123708011454623) (lf 1026937276964839556) (lf 811059) (lf 123708011454623)) (node (lf 89464347826477860678582308) (lf 1531274456545656852) (lf 1040481) (lf 89464347826477860678582308))) (node (node (lf 10805715085) (lf 11946721428) (lf 140202699579551) (lf 3490135)) (node (lf 972861642219094152) (lf 106115691405487) (lf 66527500738601) (lf 1638472)) (node (lf 11476967587) (lf 128107668906181) (lf 8121147447) (lf 11476967587)) (node (lf 58827831877675) (lf 9076798002144061571270) (lf 3162383) (lf 58827831877675)))) (node (node (node (lf 11074084997) (lf 7449485359) (lf 136904298930377) (lf 3178789)) (node (lf 46731190509587) (lf 9076653868811560468630) (lf 15504023779) (lf 3482023)) (node (lf 6375612447) (lf 4362592305) (lf 15906726059) (lf 6375612447)) (node (lf 15369314469) (lf 14832738445) (lf 16712122584) (lf 15369314469))) (node (node (lf 92919001391241) (lf 35737416605737) (lf 1810525) (lf 3391803)) (node (lf 1237015) (lf 9224227824150619963546) (lf 1062977070778040484) (lf 3375485)) (node (lf 18144022470681) (lf 55530236715013) (lf 1957999) (lf 18144022470681)) (node (lf 127004935774371) (lf 5839151123) (lf 8523735135) (lf 127004935774371))) (node (node (lf 918820095555379332) (lf 1466531) (lf 995415378645057692) (lf 3342667)) (node (lf 13745439023113) (lf 12953559213) (lf 8781695141208057757862) (lf 109962437656616)) (node (lf 123708011454621) (lf 179227241021511) (lf 2023651) (lf 123708011454621)) (node (lf 92919941079177) (lf 121510330671253) (lf 794689) (lf 92919941079177))) (node (node (lf 14026940553) (lf 34638441930791) (lf 123710025212065) (lf 3162463)) (node (lf 32437673631771) (lf 106115691372703) (lf 128108608659657) (lf 1753174)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 7986798647) (lf 8338730055520019054755)) (node (lf 129204361715875) (lf 9076798002144061472918) (lf 3293455) (lf 129204361715875))))) (node (node (node (node (lf 1204357) (lf 59926672416811) (lf 123709622509769) (lf 3408153)) (node (lf 1204243) (lf 93696104730989123407855654) (lf 1013431976714764496) (lf 3391845)) (node (lf 981871590655615122) (lf 140200551866551) (lf 136904835899593) (lf 1884262)) (node (lf 24741763391493) (lf 1925325) (lf 16712130743) (lf 24741763391493))) (node (node (lf 7231862348606289805445) (lf 11879702699) (lf 9150562459341049888920) (lf 3506473)) (node (lf 10268876947) (lf 35737953443865) (lf 15772442787) (lf 3539315)) (node (lf 86441664369572614550798358) (lf 106115557105825) (lf 7315742821) (lf 86441664369572614550798358)) (node (lf 8412490009117514285188) (lf 53331750363153) (lf 1007675) (lf 8412490009117514285188))) (node (node (lf 900803498022609028) (lf 106114751766697) (lf 6510321693) (lf 3350935)) (node (lf 47832447049751) (lf 33539064438813) (lf 56631493189671) (lf 3383707)) (node (lf 53328528777241) (lf 117111478853765) (lf 131407344877742) (lf 53328528777241)) (node (lf 127005875364007) (lf 14430134419) (lf 1148555360443678942) (lf 127005875364007))) (node (node (lf 11678236816) (lf 12550824099) (lf 53332690001951) (lf 3473749)) (node (lf 10330428900450345582600) (lf 1564735) (lf 66527500755045) (lf 1409068)) (node (lf 8264866511433774596240) (lf 1646665) (lf 2056371) (lf 8264866511433774596240)) (node (lf 792726454291169416) (lf 990910679573102740) (lf 3326211) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 97318390243469) (lf 136903762043033) (lf 3522841)) (node (lf 14161191059) (lf 93696104730988573316399126) (lf 1013430876934635680) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 140200551833759) (lf 1049465172316979368) (lf 85837127663781805736230924)) (node (lf 10773348923200854310916) (lf 6241755205) (lf 16577781975) (lf 10773348923200854310916))) (node (node (lf 22541666230281) (lf 12819226795) (lf 14967087323) (lf 3309873)) (node (lf 10537345173) (lf 94905178124558541550665770) (lf 13134568226422340206660) (lf 3424633)) (node (lf 10671579287) (lf 106115624206496) (lf 7315693613) (lf 10671579287)) (node (lf 30239724216359) (lf 114912656949392) (lf 17114816731) (lf 30239724216359))) (node (node (lf 24740957921293) (lf 1466419) (lf 123709890978005) (lf 3227975)) (node (lf 118208171548823) (lf 4362575901) (lf 108203214782563847118569510) (lf 125354526933016)) (node (lf 106113677910173) (lf 125908377182341) (lf 1007715) (lf 106113677910173)) (node (lf 1035927981531652258) (lf 1531274456545771588) (lf 1148553160883421374) (lf 1035927981531652258))) (node (node (lf 3288604689) (lf 12684927125) (lf 140202833862815) (lf 3408215)) (node (lf 119307817394325) (lf 69823216705591) (lf 66527500754985) (lf 139650191573046)) (node (lf 6644129827) (lf 12101532530700077006856) (lf 1126035161941164210) (lf 6644129827)) (node (lf 1400875) (lf 12618104419007622332438) (lf 3514795) (lf 1400875)))) (node (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 136903762026697) (lf 3178785)) (node (lf 1220629) (lf 1107989974220161174) (lf 6778806307) (lf 3539307)) (node (lf 8117414155484147122316) (lf 4362592317) (lf 109412288176133265261609002) (lf 8117414155484147122316)) (node (lf 15369281699) (lf 14832738501) (lf 1693419988264484920) (lf 15369281699))) (node (node (lf 92918464454789) (lf 16040583343) (lf 14698569883) (lf 3506487)) (node (lf 14295474325) (lf 7010609527555859234970) (lf 128108474425509) (lf 3539321)) (node (lf 14966579351) (lf 55530505183301) (lf 130307833233580) (lf 14966579351)) (node (lf 56628540203047) (lf 6107603027) (lf 8255283293) (lf 56628540203047))) (node (node (lf 112711552868493) (lf 3959840803) (lf 123709890863261) (lf 3539273)) (node (lf 963870386419851410) (lf 12685107373) (lf 131407143297191) (lf 102265050841116)) (node (lf 106113677893785) (lf 1630279) (lf 679987) (lf 106113677893785)) (node (lf 89464347826474012186542088) (lf 121510330785941) (lf 1040449) (lf 89464347826474012186542088))) (node (node (lf 14026940557) (lf 103366039732372) (lf 1008928926708973726) (lf 3539287)) (node (lf 972865490711134344) (lf 106115691405471) (lf 57731139051561) (lf 1736788)) (node (lf 12013838499) (lf 128106595131529) (lf 8523800663) (lf 12013838499)) (node (lf 102816082665643) (lf 8191327264458147414166) (lf 3211535) (lf 102816082665643)))) (node (node (node (lf 13221568645) (lf 4228243495) (lf 123709622395033) (lf 3375401)) (node (lf 15944596496389) (lf 35737953558553) (lf 15772459235) (lf 3359091)) (node (lf 6375596059) (lf 4362592289) (lf 16846282987) (lf 6375596059)) (node (lf 125905424130181) (lf 15906480269) (lf 136905708339416) (lf 125905424130181))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 6241869909) (lf 3440955)) (node (lf 30238247673875) (lf 9224218816401005428890) (lf 1044961022799544484) (lf 3391869)) (node (lf 53328528793629) (lf 55531042021381) (lf 69826438324327) (lf 53328528793629)) (node (lf 100617059377319) (lf 14430150867) (lf 8523735103) (lf 100617059377319))) (node (node (lf 148437157003280) (lf 1466515) (lf 1008927826794610844) (lf 3178833)) (node (lf 18143619751945) (lf 12953559197) (lf 9076843046387410583718) (lf 117659019165736)) (node (lf 106113677861009) (lf 127008023060679) (lf 2023635) (lf 106113677861009)) (node (lf 128104447402149) (lf 990910679573217476) (lf 3162371) (lf 128104447402149))) (node (node (lf 11879587985) (lf 31339772698647) (lf 123710025179345) (lf 3211615)) (node (lf 32437539397651) (lf 140200686117047) (lf 128108608659625) (lf 136353804124246)) (node (lf 1351717) (lf 8560262138234951729288) (lf 7986667575) (lf 1351717)) (node (lf 837765199746654370) (lf 9076798001593970114710) (lf 3326223) (lf 837765199746654370))))) (node (node (node (node (lf 1335429) (lf 59926403964965) (lf 136904298930391) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 93696104730989123407855638) (lf 1013431976714764448) (lf 3424613)) (node (lf 981886983952621714) (lf 140200551866543) (lf 136904835899561) (lf 136354877866086)) (node (lf 55528357437477) (lf 1925339) (lf 17114783975) (lf 55528357437477))) (node (node (lf 22541666164741) (lf 11879702695) (lf 6376104027) (lf 3522857)) (node (lf 117108257235091) (lf 66524816023577) (lf 1053968771944571042) (lf 3252619)) (node (lf 10805829783) (lf 106115624304816) (lf 59930565189677) (lf 10805829783)) (node (lf 1368103) (lf 1513262256791060496) (lf 8523833403) (lf 1368103))) (node (node (lf 900812294115631236) (lf 106114751766673) (lf 6241820749) (lf 3440961)) (node (lf 10256777031044749778962) (lf 4094124077) (lf 108203214782563847118798918) (lf 100065759117336)) (node (lf 35736342700049) (lf 125907571875973) (lf 974947) (lf 35736342700049)) (node (lf 819750800968704162) (lf 14698569875) (lf 1148555360443678910) (lf 819750800968704162))) (node (node (lf 1187857) (lf 12550824083) (lf 12913288357932669026334) (lf 3490133)) (node (lf 119307280507029) (lf 35738356244535) (lf 57731273498697) (lf 117659958689846)) (node (lf 1335331) (lf 12101532530700077023300) (lf 1859795) (lf 1335331)) (node (lf 1044931881915957412) (lf 1761367) (lf 3350935) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 130304812916909) (lf 123709622493385) (lf 3440925)) (node (lf 10403111059) (lf 105015642742935) (lf 1859683) (lf 3408231)) (node (lf 121506840682645) (lf 7084410014100092207262) (lf 1117020816129196200) (lf 121506840682645)) (node (lf 11342749859) (lf 14832771277) (lf 16577781943) (lf 11342749859))) (node (node (lf 40133852274697) (lf 16040452267) (lf 14832853147) (lf 3359031)) (node (lf 10268876933) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 3449251)) (node (lf 12819095707) (lf 106115489988768) (lf 7315497005) (lf 12819095707)) (node (lf 56628003282983) (lf 123159329734800) (lf 17114816699) (lf 56628003282983))) (node (node (lf 24740957888517) (lf 3959873587) (lf 123709890977949) (lf 3342663)) (node (lf 118209782161559) (lf 4094009373) (lf 131407277777123) (lf 1245208)) (node (lf 106113677910169) (lf 954875284611965060) (lf 1007699) (lf 106113677910169)) (node (lf 1384489) (lf 1531274456545771540) (lf 9408965512754617893054) (lf 1384489))) (node (node (lf 5436088337) (lf 12617924772) (lf 140202699612375) (lf 3424599)) (node (lf 720660063086346376) (lf 96114251527134608856825886) (lf 57731273269289) (lf 1523770)) (node (lf 87650737709102135901454371) (lf 119310502125765) (lf 8121147495) (lf 87650737709102135901454371)) (node (lf 32438747504683) (lf 12618104422856248573974) (lf 3522821) (lf 32438747504683)))) (node (node (node (lf 78582687194285503361908741) (lf 1433647) (lf 119311307448473) (lf 3359011)) (node (lf 15944596496403) (lf 1107986125593821334) (lf 7181492323) (lf 3285391)) (node (lf 8117414157133615890572) (lf 4362592313) (lf 16040960235) (lf 8117414157133615890572)) (node (lf 11611218085) (lf 15906480325) (lf 136905708339416) (lf 11611218085))) (node (node (lf 92919001325701) (lf 1450033) (lf 16846119067) (lf 3522871)) (node (lf 14295408773) (lf 9224227824150620029098) (lf 128108474179749) (lf 3187075)) (node (lf 14966841503) (lf 55531042054213) (lf 130307833036972) (lf 14966841503)) (node (lf 96218610196643) (lf 5704933395) (lf 1711434935858593852) (lf 96218610196643))) (node (node (lf 112711552966797) (lf 1499315) (lf 121510330736797) (lf 3195211)) (node (lf 1253401) (lf 12685107357) (lf 9076870068535266394310) (lf 1277980)) (node (lf 106113677893777) (lf 56630687899719) (lf 13651140118577370775602) (lf 106113677893777)) (node (lf 89464347826477860678582280) (lf 121510599237781) (lf 991329) (lf 89464347826477860678582280))) (node (node (lf 10805715081) (lf 12617810068) (lf 1843297) (lf 3359067)) (node (lf 972865490711117960) (lf 140200686117051) (lf 66527500509225) (lf 139652204838996)) (node (lf 15235063971) (lf 128107132035209) (lf 8523800631) (lf 15235063971)) (node (lf 102815948431523) (lf 9076798002144061571222) (lf 3244303) (lf 102815948431523)))) (node (node (node (lf 11074183301) (lf 7449468967) (lf 136904298930329) (lf 3408169)) (node (lf 46731190542357) (lf 31339772715033) (lf 15369789603) (lf 3391859)) (node (lf 4228112407) (lf 96716463925156082222497824) (lf 16040943787) (lf 4228112407)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 16712007896) (lf 11611185285))) (node (node (lf 110512261177481) (lf 11215908654132681342992) (lf 51133398294557) (lf 3522875)) (node (lf 30238650343447) (lf 9224227823600260169882) (lf 1062975421309026468) (lf 3416479)) (node (lf 35736342749209) (lf 117111747322053) (lf 1648386740300103726) (lf 35736342749209)) (node (lf 127005338443943) (lf 14698586323) (lf 69826438225983) (lf 127005338443943))) (node (node (lf 1302673) (lf 12550856883) (lf 1826911) (lf 3375445)) (node (lf 10330428900450345598996) (lf 106115557073053) (lf 9076870068535266164902) (lf 125355600674856)) (node (lf 123705863905425) (lf 14362935495) (lf 2023603) (lf 123705863905425)) (node (lf 97318121824393) (lf 990910679573217428) (lf 3195139) (lf 97318121824393))) (node (node (lf 14027071633) (lf 30239992635415) (lf 123710025179297) (lf 3318163)) (node (lf 50031738724379) (lf 140200686117039) (lf 136904835915977) (lf 139652339056726)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 17114800375) (lf 24741763391523)) (node (lf 1053937981860438178) (lf 123709622509781) (lf 3522835) (lf 1053937981860438178))))) (node (node (node (node (lf 1335443) (lf 97318390292645) (lf 123709622509721) (lf 3473689)) (node (lf 10134659219) (lf 93696104703966975552176150) (lf 1013431976714698912) (lf 3457381)) (node (lf 1286173) (lf 140200551866527) (lf 128108474212521) (lf 2031736)) (node (lf 55528088969221) (lf 15705260236) (lf 17114783959) (lf 55528088969221))) (node (node (lf 40133852209157) (lf 12819243183) (lf 6376087579) (lf 3359023)) (node (lf 10537312403) (lf 66524279021593) (lf 1876069) (lf 3375481)) (node (lf 12819112095) (lf 106115624304800) (lf 7315742765) (lf 12819112095)) (node (lf 30239321546787) (lf 123709085556937) (lf 8255135803) (lf 30239321546787))) (node (node (lf 900812294652502148) (lf 106114751733905) (lf 51132995575837) (lf 3547567)) (node (lf 100615582834835) (lf 4094124061) (lf 108203214782563847118798886) (lf 109961363914776)) (node (lf 53328528744465) (lf 125908377247941) (lf 974931) (lf 53328528744465)) (node (lf 1035923583082487970) (lf 981902380739747986) (lf 1148555360443547838) (lf 1035923583082487970))) (node (node (lf 3288473609) (lf 12685041829) (lf 140202833862875) (lf 3539285)) (node (lf 88520954929289) (lf 34638576148527) (lf 57731273498665) (lf 126456051843126)) (node (lf 2617548835) (lf 12101532526851584983048) (lf 1859763) (lf 2617548835)) (node (lf 1044928033423917192) (lf 12618104422856248672326) (lf 3391749) (lf 1044928033423917192)))) (node (node (node (lf 2483101701) (lf 8707709976289488486564) (lf 136904298930389) (lf 3522845)) (node (lf 12013723795) (lf 855784546461073558) (lf 6913040483) (lf 3457383)) (node (lf 6936696433977169445004) (lf 9371806279240076607646) (lf 1117020815994978472) (lf 6936696433977169445004)) (node (lf 125905424130211) (lf 15906513101) (lf 16577650871) (lf 125905424130211))) (node (node (lf 40134926016521) (lf 12819226791) (lf 14967070931) (lf 3408183)) (node (lf 14295441557) (lf 94905178115550791936065562) (lf 13134550210374361710628) (lf 3473785)) (node (lf 14966579355) (lf 1613893) (lf 130307900350637) (lf 14966579355)) (node (lf 56628540153895) (lf 1728595) (lf 16846250171) (lf 56628540153895))) (node (node (lf 86321394720901) (lf 3691405347) (lf 123709890928845) (lf 3457353)) (node (lf 819742003801809042) (lf 12953559227) (lf 131407277777095) (lf 139648178307096)) (node (lf 123705863954585) (lf 1026932878649892996) (lf 811091) (lf 123705863954585)) (node (lf 89462576903014139050622984) (lf 1531270608053633044) (lf 1040505) (lf 89462576903014139050622984))) (node (node (lf 5436219409) (lf 12617924756) (lf 140202699612319) (lf 3473751)) (node (lf 972865490711134356) (lf 106115691405495) (lf 66527500738633) (lf 1572928)) (node (lf 11208532131) (lf 128107668906183) (lf 8121147479) (lf 11208532131)) (node (lf 32438613270563) (lf 122610110881943) (lf 3547567) (lf 32438613270563)))) (node (node (node (lf 10000343173) (lf 4228259887) (lf 136903762026649) (lf 3391779)) (node (lf 46730922074131) (lf 1107989974220062870) (lf 6913024035) (lf 3309935)) (node (lf 4228128799) (lf 35738356162593) (lf 16846266603) (lf 4228128799)) (node (lf 11342749829) (lf 15906611405) (lf 16712122600) (lf 11342749829))) (node (node (lf 110512261111941) (lf 26941189365801) (lf 9224371956933029675162) (lf 3359035)) (node (lf 7822122132367603810436) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 3219847)) (node (lf 1318945) (lf 46734143692805) (lf 130307430383788) (lf 1318945)) (node (lf 100616656707747) (lf 6107619411) (lf 2089087) (lf 100616656707747))) (node (node (lf 774704907479523460) (lf 1532083) (lf 1008927827197329564) (lf 3244363)) (node (lf 18143619768341) (lf 103916399599773) (lf 9076870068535266394278) (lf 100066832859176)) (node (lf 123705863938193) (lf 179226167279687) (lf 2056439) (lf 123705863938193)) (node (lf 89464347826477860678565896) (lf 119311307415701) (lf 991297) (lf 89464347826477860678565896))) (node (node (lf 11879456905) (lf 1499191) (lf 6510338141) (lf 3391835)) (node (lf 1269787) (lf 106115691372719) (lf 136904835916005) (lf 126458199326806)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 7986798679) (lf 15235113123)) (node (lf 129205167038635) (lf 9076770979996205891734) (lf 3260687) (lf 129205167038635)))) (node (node (node (lf 13221666949) (lf 7449600047) (lf 136903761928345) (lf 3424553)) (node (lf 46730922074117) (lf 66524279136297) (lf 15772475619) (lf 3424627)) (node (lf 6375596055) (lf 106115691421873) (lf 9224444023324234498218) (lf 6375596055)) (node (lf 15369347237) (lf 1712209) (lf 2056315) (lf 15369347237))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 6510321749) (lf 3211583)) (node (lf 47832447000599) (lf 1548349) (lf 1062977070777794724) (lf 3441021)) (node (lf 18143888220177) (lf 125907840344261) (lf 140203773485287) (lf 18143888220177)) (node (lf 127005875314855) (lf 14295916691) (lf 140204578824415) (lf 127005875314855))) (node (node (lf 1433745) (lf 12282388643) (lf 53332690034775) (lf 3391829)) (node (lf 10330428896601853558792) (lf 12684992669) (lf 9076870067985174806694) (lf 1376296)) (node (lf 123708011454617) (lf 15436677319) (lf 2056419) (lf 123708011454617)) (node (lf 128104984289447) (lf 972894631594852500) (lf 3227907) (lf 128104984289447))) (node (node (lf 14027202705) (lf 34638307581975) (lf 123709890961569) (lf 3514795)) (node (lf 102814874558611) (lf 140200686117023) (lf 136904835915945) (lf 1835104)) (node (lf 55528088969251) (lf 181426532859980) (lf 16712130791) (lf 55528088969251)) (node (lf 1053944579064430763) (lf 119311441764553) (lf 3326231) (lf 1053944579064430763))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e38084e30e05 0xfaa386c34107b5 0x1c462bd870f817e 0x634389c1970011) (w 0x16a42d583868e2b 0x1c6635e86a88e2f 0x195a38dc38508b1 0x41bf85df0d4a)) (q (w 0x1c7e35e865e8e3b 0x1a1a1e0c3c107f5 0x17842ef47218d32 0x1adc2f945df8002) (w 0x1786000805b0bba 0x68a0bac1750949 0xa520d1c003000e 0x129600481c7010e))) (q (q (w 0x1a2a391c6c30c59 0x131c340868b8d86 0x123c0c281af095a 0x1c8c35347258af2) (w 0x1ca620b85988e4f 0x199235dc6bd0d75 0xcbc1e746658bd6 0x5440b080628e57)) (q (w 0x5340ad80628e5b 0x16c2f285fa829b 0x131c2a882868bf7 0x1a6c2aa472f8af2) (w 0x1cc61ca834c8d37 0x180a399c4bb0972 0xeec1f847358d7a 0x1ce60d784c68e6f)))) (q (q (q (w 0x19b239dc3bd0ad5 0xeec1fa466d8d5a 0x1cfe0d080088e7b 0x23406747418326) (w 0x96400447438256 0x1a2c353474584b6 0x1aae35686aa8e8f 0x18d23a4c2550525)) (q (w 0x2a400446358bde 0x96c054826e8e97 0x1d3e1dd83f68e9b 0x1d462bf84f70b2d) (w 0x3423a9c57d0b2d 0x1d5614882950262 0xdfc2f986b70ca9 0x1b0c300475780b6))) (q (q (w 0x10042cc462d8c5a 0x4bc08147598b02 0x1d76391861a8eb7 0x16723afc5670975) (w 0x13dc2ca47618a0a 0x160c2cc47638afe 0x141c0cc81e68ecb 0x1a1635686848ecf)) (q (w 0x9b23b4c41f0b39 0x1c7c354476b84ae 0x1dbe281859a8edb 0x1dc637182430ddd) (w 0x1dce12d80a304dd 0xf3a3bac58707e9 0x96413647778762 0x106e20d86fe8ef3))))) (q (q (q (q (w 0x634136477b81e6 0x1dfe35e86828efb 0x1a0a3c0c24100c5 0x17bc30746838e32) (w 0x1c6617b828e8c1f 0x1c6417b855d052d 0x198a38cc1bb052f 0x18a3c1c6870d32)) (q (w 0x16242e242f385e6 0x6d40f1478585f6 0x1e261a084ba8f0f 0xd82360c6990d81) (w 0xf7a3c5c57f0b02 0x1714384478d877e 0x1e462f486ae8f1f 0x12da3c9c19104e5))) (q (q (w 0x8ac03147958932 0xbf417f80628f2f 0x1d1438a826c8f33 0x1e76053826e8f37) (w 0xa4a3b4c5090ed1 0x49c3cb479f8606 0x1e8615b82bb0f2f 0x1962178c2f105e5)) (q (w 0xbce2ff837f0bca 0x179623485870b8d 0xa4a2ffc1a502f1 0x66413847a38b12) (w 0x195632a837e8f4b 0x12da3d3c49d0971 0xbac14247a98682 0x1ab433047ab8aea)))) (q (q (q (w 0xaaa3d6c6bf0cc3 0x1a41b247af8b4a 0xec41f4406986ce 0xd84280835c8f63) (w 0x1ed624784ac8f67 0x12ea3dbc2fb0b89 0x12ea3dcc19b0696 0x1eee24c834109f2)) (q (w 0x18a3dec34707b5 0x1efe094807b80f6 0x19023e0c19b03cd 0x1daa2fbc5f70d2a) (w 0x91c1954641859e 0x1b0c334469582b6 0x139c0d781d08cd3 0x914187832a8f87))) (q (q (w 0x6bc14147c580be 0x13e426d47c78af2 0x1f2624c858b06b6 0x12ec1ca801b0699) (w 0x66c1a6c1e70972 0x152c25647cb8f72 0xd1425d454b8b6a 0x1f3633f8608868b)) (q (w 0x1f3e0d582e70505 0x75a3e8c1a50991 0x39c0f147d38306 0x1f56274859281cf) (w 0x13ec25c47d78ada 0x1f6e01880e28fb3 0x102c2cc47dd8286 0x33606682928fbf)))))) (q (q (q (q (q (w 0x1dda3f0c33507a1 0x153c1e747e3866a 0x11043f047e5895e 0x1fa624784aa8fcf) (w 0x197a3f5c77f0c39 0x1a64303465f8e6a 0x15c42c947358c42 0x195e32b837e8fdb)) (q (w 0x18240ea85eb0c45 0x182604e87dc8bd7 0x187a3eec19f04e5 0x1db41e6461f8d5a) (w 0x1db62b783b10b26 0x129414a822f0525 0x158c2ab8007010e 0x1fbe3938592894b))) (q (q (w 0x18822f4c5e90c41 0x13f42ca46218f22 0x1fc609781048f23 0x9ba3f9c0b304dd) (w 0x17cc02d47f5815e 0x17be2f7860a8be7 0x9b2302c6ad0c09 0x1b04343460b85b2)) (q (w 0x91411f80628d0f 0x1b061aa84c8847f 0x1fde05f857b0509 0xf323fcc4050b31) (w 0x1fa23d6c5b50f5a 0x69414a47e9866a 0x2f405d85e08ff7 0x15362a683cc8ffb)))) (q (q (q (w 0x1ffe24a84970e39 0xcd41e787830955 0xdcc02148018762 0xb6c13a48038036) (w 0x9c42b483de900b 0x202612a828e900f 0x202e1ef856904e5 0x76614781d904e1)) (q (w 0x12b2147c55b07b5 0x123c27387c30fd6 0x1fae0fe82bc8f87 0x203612b82d304e5) (w 0xdfa3a4c5830e91 0x3a4021437f8cb2 0x1baa32cc075002e 0x102375c6fd0af6))) (q (q (w 0x3a603a801701d2 0x1bf62c284a10ad5 0xfaa407c0bb01bd 0x2fc06f48118172) (w 0x1ad42ed80009027 0xedc22f83e68bb7 0x205e28e81fc902b 0x115a3e0c0370f81)) (q (w 0x1c0222bc45b0702 0xec41f5445b8a56 0x206e12380629033 0x172238dc3830e35) (w 0x1a9a2e4c5cb0aae 0x6fc2a145cb8cd2 0x171c2b1851b0522 0x1e020dfc5890b92))))) (q (q (q (q (w 0xbdc031451b848e 0xe341bb42f785f2 0x57c22b47818726 0xec41e6415382a6) (w 0x207e2d186ec903b 0x20862b785710dc9 0xace15c85630565 0xae617685f700b5)) (q (w 0xfce1f9855b07f1 0xc3a1fcc53f0b89 0x184a187c05f00ba 0x17de02d85f10d6a) (w 0x164a411c55d0569 0x208c2e2482589de 0x208e2d785150a32 0x209e2d781f70569))) (q (q (w 0x1c22414c03f01e9 0xe64108482b8b9e 0x158c2e34399872e 0x20be2d782b4905b) (w 0x1a6a0fac1f50569 0x13d42c9469b8d86 0x20ce24e81789063 0x18f231bc6c30c6d)) (q (w 0x1c84258463d8c8e 0x13c438046af8d5e 0x20de0d781d2906b 0x241cc03303c5) (w 0x2fc1f445dd8bba 0xbec195483b8762 0x20fe24784c6907b 0x1d9a40bc22d102d)))) (q (q (q (w 0x9343d54767807e 0x138e27187b48f57 0x1f12392c4e70e49 0x178c00047b580ba) (w 0x178e2f380148003 0x16a00ac5ed0029 0x17c402d45e78bea 0x16e2fc805a8bdb)) (q (w 0x48a042c5fd0109 0x185c0b641238c22 0x5b630a816c8be3 0x10a2110c6270441) (w 0x19d421445f58cee 0x144e34985128853 0x15522fcc69d0aa9 0x1a8c2aa45fd8d3e))) (q (q (w 0x155635085548c23 0x8820b6c6c302d9 0x1b0c21442218d86 0x185634c864e8853) (w 0x194230bc6990d1d 0x19fc33846278cfe 0x18e635e86388c9f 0x17c22f1c6bd0bc5)) (q (w 0x1af42fa45f18d7a 0x17e635e85f88beb 0x18922fec6ad0bf9 0x191c00a46258c8e) (w 0x2163238084802b 0x17b2323c6b50cf1 0x1adc2ee45ed8d6a 0x194635b86548bbb))))))) (q (q (q (q (q (q (w 0x16a325c6a50c95 0x190c000405b8cfa 0x190e2bd883a8003 0x136626c855909b9) (w 0xf8226ec5ad0569 0x15aa32ac397072a 0x162c1af46718936 0xe1a33ac3f307ea)) (q (w 0x147a33bc265104e 0xf7228fc53f093e 0x6140eb46798ac2 0x19fe02e82488cfb) (w 0x1a3e27b84990e65 0x1a4e0d3817d03a5 0x1ff40d5823703a9 0x1a7619b83d08d33))) (q (q (w 0x171a34fc1a70ff9 0x1fdc32182e308ba 0x1a7a351c6690d43 0x60c2f1469f8356) (w 0x28402683370052 0x178e2bf87908143 0x24352c25b0f39 0x1ad630a86068d5b)) (q (w 0x96435bc19104d9 0x13f420485948d7b 0x1e7605380088d87 0x189432947c58162) (w 0x20ee1da83cc904f 0x139c420c48f0991 0xd62421c579035e 0x184a422c5e70c96)))) (q (q (q (w 0x4640a484650c8e 0x37432184250056 0x1f3432783cd01be 0xa7431786330e3e) (w 0x150a309c0bf0762 0x95413642298452 0x1c00280b68c8f 0x212604380d0908f)) (q (w 0x212e14882950262 0xa5404980b901bd 0x7540bd81a504e2 0x12b2426c25503ae) (w 0x17bc426484f830a 0x1c7c3f048518c4a 0x1a2425747e18c06 0x11043f0860890a7))) (q (q (w 0x160c2cb4441813a 0xc9c17c823e90ab 0x11741f44857865a 0xcfc27c84b690b3) (w 0x217609980d090b7 0x1e423b7c4190edd 0xc442647918832 0x1fe62c087f8909b)) (q (w 0xf320a4c5f70291 0x742212c3b3084a 0x109421445f7846a 0x10961d980fd087a) (w 0x19441e6838b079d 0x217e12a826e8853 0x22430c4970991 0x3c0ea48638162))))) (q (q (q (q (w 0x5fc256400f83a2 0xfa405c829290cb 0x1ec62b787b090cf 0x21a6015813f01c5) (w 0x12f2435c0b90ff5 0xbec148486d865e 0x21c62c4886f84aa 0x752439c2e90509)) (q (w 0x75a0b3c1d702ce 0x12f243ac025030e 0xbec1934877893a 0x62e30c818a90f3) (w 0x1866141869f0509 0x21ee0be81a703a1 0x21ec2ef80250fa5 0x1cae049872a8fa7))) (q (q (w 0x21ee24c84f90971 0x1b42432c49310c9 0x67c0c98009014e 0x95442f826d0342) (w 0xb6c16c86d090fb 0x1e8e17d87a28da3 0x29c05887790011 0xb7c371487f84ea)) (q (w 0xecc1e548818daa 0x221603580e29107 0x8f23a2c74504e5 0x1b52315c05b0c56) (w 0x61c3f2488785b6 0x1f963bf871f0676 0x752305c19f0c15 0x124c2ef427f84fe)))) (q (q (q (w 0x176c0c546578cae 0x176e2a784c88317 0x21ce12680bd10e5 0x1c0a3e7c24d0f9d) (w 0x1f2637886f90f92 0x742444c4910955 0x37a445c21d0432 0x9143cc488d804a)) (q (w 0x213a447c327065a 0x126438148918922 0x225605381149127 0x217a44bc0930eed) (w 0x19841e848998126 0x96c2b5489b8d7e 0xb9c2f343c5878a 0x6443ce42e785d2))) (q (q (w 0x1e76323826f033a 0x227607c81390211 0x1dba44fc25504e1 0x12942b5476f8afa) (w 0x217c0d084b3016e 0x9542c184f70c8e 0x96c12c873e894b 0x18ca259c26f04ea)) (q (w 0xb64447473f8c9e 0x2740a087da911f 0x153c1e548a18546 0x197c06f48a38956) (w 0x10142ca48a5879e 0x8c40e248a78b02 0x15fc26d84d51153 0x22b6295884e9157)))))) (q (q (q (q (q (w 0x1e7612a82df0f39 0x21fc0ce81910d59 0xb2416586e10da6 0x15841f846ad857e) (w 0x1b8600f80088da7 0xd0425d856507bd 0x22c60c287c2915f 0x22ce12782510bb9)) (q (w 0x22d61db83b90e39 0x38a292c5251121 0x18c2448c0250136 0x1f1c26588b78c2e) (w 0xb4c13648b9835e 0x190a45dc19504ae 0xada39fc7f70e7e 0x7d245ec26501fe))) (q (q (w 0x19241ab41f584c6 0xed426488bf8bba 0x1712460c5470762 0x1cda461c22f0462) (w 0x1ab2462c5810802 0x17f435f46ad8582 0x231e1a580088bfb 0xf72464c19904e9)) (q (w 0x96446348cb8ad2 0x231e138880704b6 0x1cd60eb873501c1 0x165a466c6450639) (w 0x66428282710aba 0x23463278690919f 0x22469c40f0b31 0x235e05488d5816a)))) (q (q (q (w 0xf3432fc65f01b9 0x1e0c1e548d98282 0x18ce33286328f07 0x37a46dc71f0cd5) (w 0x1fda316c2870c5a 0x1dfc17184ad0aa2 0x186c30e83270e46 0xa7439a81d7026e)) (q (w 0x13fc2cb461b817e 0x151c30c461d8afe 0x127c2b545478aa6 0x23762a784c48e6b) (w 0x1fea46fc3bb07b5 0x10241af47fb8496 0x8fc19248e186c2 0x239646883ec91c7))) (q (q (w 0xa4a473c17b04e5 0xb64323482d905a 0x5c00e81e691d3 0x23b6209859a91d7) (w 0xcbc1f048ef8a12 0x1a2c3e8829491e3 0x23ce1f782928fa3 0x160c47ac5050b2d)) (q (w 0x494094882c91ef 0x17242688542905b 0x16a42d5829108e6 0x198a47cc5830ac6) (w 0x15f439448fb8c2e 0x23fe334881891fb 0x382480c57d0b31 0xa742f7862504fe))))) (q (q (q (q (w 0x25c04f85dc84ff 0x12aa482c0df1207 0xd5440c49078efe 0x1c72484c579017e) (w 0xfaa485c52302fe 0x22cc2f9490d8aa6 0x151e14e8546921f 0xf0c06781310b8d)) (q (w 0x11a41f883f30ac2 0xa1c2a884c89223 0x19cc33786350c2e 0x22dc264466f8af2) (w 0xfac2a9854f050e 0x15e405f83550cde 0x19be09980ce8aa7 0x1782478c43911e1))) (q (q (w 0x150a2f0c1ab034e 0x171c2e485a90c3a 0x15f43cc83270f7e 0xd7a3dfc2470482) (w 0xae227fc4ff0a12 0x10042cd4913842e 0x245e0e581e2922b 0xc9412c865905fa)) (q (w 0x65416c826d04ea 0x142430e8243111e 0x1d1c26549198ea6 0x1f5e35387d69237) (w 0x131a48ec6830b25 0x247e3e381af0aa2 0x52e0aa814b00c5 0x3c607a812501e1)))) (q (q (q (w 0x5562a082fd0b89 0x164a341c6830959 0x552310c1d10c42 0x124432b41558b0a) (w 0x195e0d281e28923 0x15242a886830b25 0xf3c2a784aa8d07 0x248e16182ac9243)) (q (w 0x22492c1930ef1 0x1dc0f349278042 0x112440e492983ca 0x3bc00b80f29257) (w 0x24be02280f2925b 0x7a2095c12b01a1 0xbac1454931807a 0x58c1954933849a))) (q (q (w 0x24d62be870882c7 0x1e6419581290b8d 0xbbc192412980c6 0x1d2e3a583dc926f) (w 0x165a49cc2db10bd 0x1bfa49dc509126a 0x167420c893d8ba2 0x9d249fc93b0a12)) (q (w 0x1df24a0c0b1032e 0x25043cd477d84b2 0x66c0f4479b8d4a 0x236046812a9283) (w 0xfaa095c521096d 0x21c1f045db8bb6 0xc241484943877e 0xe4c1a749458376)))))))) (q (q (q (q (q (q (q (w 0x9c21c9c3df07ba 0x251e1df87150ad2 0x1afc33086851145 0xfbc3a448a38b6a) (w 0x1edc2a1838508e6 0x20b40df861d0b32 0x1ede2be82fb0656 0x1edc2b188f311f1)) (q (w 0x16642cb832b105a 0x1ede17d81bf0afa 0x77c03181331011 0x6fc3db882d848e) (w 0x1ede17d857d0b2e 0x17c030824102c5 0x20f20b1c2fb0f6e 0x6fc23e846b1036))) (q (q (w 0x98406847b785f6 0x1edc0308719128a 0x1ede2be85990ff2 0x9842e383ef01a1) (w 0x18438c89450ac6 0x20b4195481b85f6 0x165c3db81630296 0x15f42cc881b037e)) (q (w 0x4cc424416385f6 0x9544a28749037e 0x11ec04047b78afa 0x2743d6408188fa) (w 0x52a23dc3b10892 0x206e196832505fa 0x1e64416c7bf0649 0xfac327855491e7)))) (q (q (q (w 0x13242f8868c91f3 0x15e40d881ef0302 0x20b22f8c24d091e 0x245a416c2cf05ea) (w 0x23cc196805f00ea 0x1efe30e877d0f7e 0xa5434080b911fd 0x13840bd81db095e)) (q (w 0x197442487d091e7 0x24c3db87770616 0xcd412a88f3113e 0x123c2bb83550dd2) (w 0x1c0c37c829b0de6 0x1bbc37884e1081e 0x165c2cc861d0ff2 0x23d43668701127e))) (q (q (w 0x14ac483429b8afa 0x242437183350cd6 0x1ba448c86f3091e 0x138420787030df2) (w 0x1fe40b186f10e02 0xa6c2cb89010c3a 0x1b342be88f5127e 0xfb423b85b48537)) (q (w 0x1a0434286690d7e 0xaac13c84c88617 0x16d435c86370d16 0x7c416d86d50886) (w 0xce40bd88b50f7e 0xc2c25584ad0666 0xd5405f88f90be2 0x15e4247859709c2))))) (q (q (q (q (w 0x9342d1861d0e06 0x23d4380852b0dd2 0x246437182c50afa 0x228a13cc82d0dda) (w 0x1bcc21f830b866a 0xb1413c86f90802 0x1bb437185a30a56 0x1c04270882d1232)) (q (w 0x24040b186ff0de2 0x15f447a893f0b2e 0x1bfa0b1c29b0d9a 0x58c37782798bb2) (w 0xcd425741638536 0xccc19c871c8537 0x9ee13d84c88667 0x11de272848f0d81))) (q (q (w 0x17c616b80ff0225 0x2452360c4e51081 0x2743f347778b02 0x89424c81ca8f6f) (w 0x23ac00f81e90976 0x14d23dfc005002e 0x1cc2106c20d0a2a 0x1efc25d84b907ae)) (q (w 0x23d40cc88cf0ab2 0x7a2398c5050ec2 0x79a019c2470066 0x12da021c9290086) (w 0x141c3e047bf8a0e 0xfec1b783f48f83 0xfd6123883886df 0xfaa3e8c2471261)))) (q (q (q (w 0x1f9e334868b11ba 0x20b624784e50959 0x122424181570e35 0x55e2a1835f0752) (w 0x154a319c6330fed 0x16d241cc1af09da 0x7dc15d46878d0e 0xaee35a80e083ef)) (q (w 0xe8e1d1814706d2 0x1ad6056819704e1 0xf3a420c69b0d01 0xd5419a84c911f6) (w 0x23621e7c48f0762 0x18d430848cf8892 0x9448748d98fee 0xb6c3cd48dd8056))) (q (q (w 0x147e2d4851e91e7 0x1b0a3c8c57f0f21 0x126442d46c38b02 0x23ee2c4894490b7) (w 0x1fa247fc5751265 0xa7441c47e989ca 0x1cc647b87309073 0x1f9a3e0c7c10f95)) (q (w 0x169c21247cb8aee 0x169e2bc88b8884b 0x18623f3c579123d 0xa743e94619853a) (w 0x129628284a48fa7 0x14da45cc54f1181 0xe8a299c5330706 0x27446743a3805a)))))) (q (q (q (q (q (w 0x55e02f81568a6f 0x23062ae80ab04dd 0xaf2467c03901d9 0x19f2483c5af0a32) (w 0x187c466467d89e6 0x123c48e884e919b 0x1e140aa81c4909f 0x136426a855f0942)) (q (w 0x146441744d98b0a 0x16c408082b6905f 0xc2e295830a8203 0x1a5a484c41d0b39) (w 0xac070405b80b6 0x24820a3c1470d2f 0xbd426e490f866a 0x20ee04b883a89bb))) (q (q (w 0x9ba48ac09f0fc9 0x13cc378491784ae 0x139c38149198e02 0xe1a48ec6df0e02) (w 0xd8248fc52f0a62 0x24861be837909fa 0x15162a885450505 0x1c22387c3b10e1d)) (q (w 0x15241404931927a 0x175c38342818512 0x24ce41c86f08513 0x1c2449ec5d30ddd) (w 0xb5c13186b6928b 0x94405d828685af 0x1f7e2c087de8d6f 0x164a488c5871221)))) (q (q (q (w 0x9d2357c3350d5e 0x6bc1404949832a 0x25360bd86209297 0x12d40108371069d) (w 0x3321a7c3e107ba 0x2b413a40cd8b1e 0x163e1df800886e3 0xa1a4a7c1930342)) (q (w 0xd541f349518bc2 0x2556000864c92a7 0xf8a4abc2a10fed 0xcbc09549598682) (w 0x256e03a80408257 0x25761ed801f07b9 0x43c08a842d0209 0x19be33783f0820b))) (q (q (w 0x1be24afc5770dc9 0x1bda4b0c6e90af6 0x257a373c6e70af6 0x15dc37c495f8af2) (w 0x1b9a4b2c70312c7 0x15e437446e792be 0xf0623683c092bf 0x18a236c11d01c1)) (q (w 0x13d4378415782ae 0xf8e1a183e292cf 0x1d522fbc1a50bed 0x9743cf49698382) (w 0xd1c29884be8f3f 0x25ae24e856a897f 0x1bc21a3c347070d 0x1c124b6c70109de))))) (q (q (q (q (w 0x1bda37dc6fb0aee 0x1bde37d856d0ade 0x127e29f849f09bd 0x1bee26f87b309ad) (w 0x1bac2ba85730dc9 0x1b9601d80628aeb 0x14e4375c45d0b91 0x19c41a3470585c6)) (q (w 0x1bee2a086fa8f67 0x25be36b857b0db5 0x3d41ef801b0725 0x1c242b986f892e3) (w 0x25d62d688bc92e7 0xfe24bbc47100c5 0x14bc25e43f98b52 0x25de4bb85c692f3))) (q (q (w 0xe4a4b4c00712d1 0x224bdc271032e 0x25fe0c8897d833a 0x16340e183010531) (w 0xc0605680088533 0x43a4c0c0190089 0x12ba082c105025a 0x1e0e24783350f06)) (q (w 0x22b24c1c16f0011 0x224c2c48f09ce 0x64c1a089878f1a 0x64c4c349898342) (w 0x7ac0bc49878342 0x11dc1aa88e49317 0xd04283837a91cb 0xe4c01083de931b)))) (q (q (q (w 0xe4e19d84ae8043 0x136c002816f0d1d 0x12ba347c4991156 0x5bc45448ab82f6) (w 0xd62454c4db09aa 0x13dc347495592aa 0x245c356468f8afe 0x67413946ad857e)) (q (w 0x61e0c38392922f 0xe1a1c9c1af107d 0x7de13280ff03ee 0xfca132c35d0d1d) (w 0xed406240cb8196 0x16bc0fb40c58762 0xcbc44b41f7870e 0x1a3e4be827487e7))) (q (q (w 0x20fe138819912f5 0x1c4e3a6877d0e25 0x20fa44bc199118d 0x25ee2ae855b0ed2) (w 0x25f612d80a304e1 0x17e447c868d04f5 0x9ee1aa84e5091e 0xd6247cc56704e1)) (q (w 0xbc2f0498f8c92 0x263e4c78818805f 0x202e1a089871015 0x26461a089870f75) (w 0x9d21b8c3710011 0x264e00480ad0342 0x1a6a4cac49b0971 0x940714997876a))))))) (q (q (q (q (q (q (w 0x86e10d84c69333 0x1784140875d039d 0x27c04b80db01ae 0x73e2ea870681b7) (w 0x266e01884f503ad 0x2662152c2a50e0d 0xb5436a4999813e 0x9bc49287c4933b)) (q (w 0x64c3d3499f85aa 0x206446884ca8f4f 0x13941e748d186aa 0x26861d88952879f) (w 0x1a6a4d1c7630e05 0x1a2c24786c10ff6 0x1fee15186de8d83 0x214a475c8eb0085))) (q (q (w 0x1340c48027002a 0x13612b899e802b 0x1136226845303ed 0x1443d085b103ed) (w 0x11342f8811100aa 0x20340ce800901fe 0xc40ea40518f8a 0xb5416b805081ff)) (q (w 0x10143b1405184ae 0x204436041f784ca 0x1974226c3550cd2 0x227a2d8c3b10fc6) (w 0x113404986811156 0xcd42c1848f0b62 0x197c3f1444d8762 0x1f020a0c141013a)))) (q (q (q (w 0x66402188eb11f2 0x14437145b18a0a 0x17c605c881880a3 0x230232fc8b30509) (w 0xb644a446c185b6 0x127e2c2849e8ec7 0x1e7a1fcc58507f1 0x97414c479f8b12)) (q (w 0x56e0ad88ce84bb 0x268214cc57708ed 0x15dc1e744778aee 0x1e8612f8968879f) (w 0x23921c9c4e70725 0x15dc46847c18aee 0x139e273884e901b 0x236200ac3390029))) (q (q (w 0x15dc13d48118af6 0x1e862c687a084f7 0x139a1c9c5790725 0x13bc35744e78ada) (w 0x1e0e27287828d5f 0xd9a00ac09b0029 0x17bc4504827904e 0x214e29484aa909f)) (q (w 0x22ae05681a104e1 0x25ea460c7510e05 0x1ca420b88cf815e 0xbe014802e91a3) (w 0x1fda46cc95d0e95 0x23963918669121a 0x2132462c8c50df1 0x181637886050c3e))))) (q (q (q (q (w 0xe9230fc0bf11c9 0x19f21d2c5ed0cb6 0x1d222f6c239119a 0x212c030822f1092) (w 0x22ba117c58304aa 0x1e40208019002e 0x5e1a0837b06ee 0x6600481910dc5)) (q (w 0xf6c020c33d070d 0x104c2818016867b 0x954352875487b7 0x954066465b8b06) (w 0x6743b98018819b 0x213621d88828eab 0x1244257890b0955 0x7bc3d74491909a))) (q (q (w 0x16b4384425384a6 0x205c0bb856a909b 0x22f42e282b5078e 0x1b8a080c5ad0202) (w 0x2c448b42c98592 0x22be2f286fe9107 0xf2438389350202 0x22080c25705aa)) (q (w 0x22f408081f51106 0x95c17185d305aa 0x106402380808203 0x5d426685950dfe) (w 0x9cc2b58053040e 0x19dc45d80630fba 0x7f400180890122 0x8b428e8103000e)))) (q (q (q (w 0x171c2e28431025e 0xadc15a8707126a 0x1d6a023c25701aa 0x22bc1e340538862) (w 0x205c0bb856b085e 0x24d412b8053057a 0x1bfc2f286f880a7 0x4243068661103a)) (q (w 0x3dc4ce809d0892 0x14c0038817057a 0x1c1c49a85c70b8a 0xf24080804705a6) (w 0x175c12b82e30ba6 0x251418d83130bb2 0x11e2e9884d0622 0x1d92029c1db038d))) (q (q (w 0x2063a485c707de 0x230c44f800700a5 0xa44268884901a2 0x1d2442a80810266) (w 0x171c2e286e904aa 0x174c06a8707126a 0x11c37682e505c6 0x14c2e9870880a7)) (q (w 0x212444f40538bae 0x21540df81db08d6 0x1fe414886df11f6 0x2442040c6e90e92) (w 0x17ac07040f7880a 0x10640d286f10062 0x1d9405c829109c2 0x204374874910aa)))))) (q (q (q (q (q (w 0x1bfc2ab856301aa 0xc5418d83190e0e 0xb8c37682e50bb2 0x1c242eb8053008e) (w 0x236c23b40478ba6 0xecc1e640538fc6 0x4060be816c8103 0x42628e822d0a85)) (q (w 0xad42e385c90b0a 0x240c214412f8b5a 0x14440b584650cf6 0xab415584270236) (w 0x204431786390e3e 0x5ae24e886c8237 0x1c0a0b6c2310521 0x133c0ab41758a82))) (q (q (w 0x3dc18383050b86 0x1794453840508d2 0x1fe414441578b5a 0x176437f81778df2) (w 0x8b63cd86de83eb 0x934142811b0e7d 0x1ba408dc3b1017e 0xf942e9861d0dce)) (q (w 0xab602385a30bb2 0xab436b896f0235 0xb5437685a30bb2 0x174c0fa83e5045a) (w 0x1be20fac289008e 0x8b62ec86ff0ff2 0x1a9432d80b11305 0x1132156c64710be)))) (q (q (q (w 0x1c04378870312ca 0x187447a82d387ca 0x138416a86ed0b46 0x1d9420c86df10aa) (w 0x8b41f280d5055a 0x176437f85d3126a 0x46a0fac28903ea 0x7d436a411b8b46)) (q (w 0x1dbc0fb835e83eb 0xab615d8366845b 0xc419a88270cf9 0x22c438186c30de2) (w 0xaee380823908b6 0xb563e388b71085 0x15405388810225 0x1b8c3a18131019e))) (q (q (w 0x1c5c15d877508a6 0x133c2e185c90ac2 0x1c0412682d50e06 0x13841a9822d0dd2) (w 0x229c23480f70dda 0xf2406a8157080a 0x7342e98935008e 0x9e437c828903ea)) (q (w 0x1dbc38040558daa 0x1dfc02886f1130a 0x1c0c41c894b0c5e 0x15ec08d40cf817e) (w 0x4f40a280da8227 0xcd42f68185114a 0xc402887010472 0x1bc405f83b1008e))))) (q (q (q (q (w 0x1bb40e683c903ee 0x174c02384750226 0x44c37680cf0f22 0x1ba423a80470ba6) (w 0x9e402a81f50512 0x8bc0e340518daa 0x217c32d819100ab 0x121a067c2df0c8e)) (q (w 0x35c1cf881d0872 0x11dc1f5836908ba 0x4dc1d8857706aa 0xc7432986670ce6) (w 0x1b8c018823910a2 0x36e02386f10e06 0x181411c888110f9 0x142c06780db0c8a))) (q (q (w 0x1d9420c81cd01aa 0x24d437c885509c2 0x1a2425840cf8ba6 0x116c19a818510a2) (w 0x1b8c38080310472 0x174c49a879d0de2 0x106427080cf0ea2 0x9e43fc876510aa)) (q (w 0xa240fa80510daa 0x33e2bd861e80a3 0x88206dc38f0755 0xa94028411383da) (w 0x46c0b186de8237 0x14602882a301aa 0x46e1d880bf0a6d 0x4f61fd836f06bd)))) (q (q (q (w 0x1bc437c80bf0281 0x14243fc86e90e02 0x174c49a85970a0a 0x1c0412682d48283) (w 0x55c1a9822d0dda 0x22820a2c6e901ee 0x1c043c886f10fc2 0x3dc0a2822d0e06)) (q (w 0x1124374811b0df2 0x174c49a83c901aa 0x27414481410dbe 0x227a023c04700a2) (w 0x1c002816f016e 0x1d2414a8309038e 0x168c169400584aa 0x1e7c00286ed11ee))) (q (q (w 0xf2406a85370172 0x174c49a8051020e 0xec4144885509c2 0xa243b2841902ee) (w 0x213c3334005808e 0x1b7c224881d0de2 0x1430e86f9013a 0x1443b287f90832)) (q (w 0x24aa002c0470512 0x1413c4047813a 0x3540b187fa800b 0x164a002c289000a) (w 0x1438440518e8e 0x180c07040058ba6 0x46e164800481ef 0x1416b87c50d59))))))))) (q (q (q (q (q (q (q (q (w 0x1416586d50236 0x1600282c10dda 0x255a08dc8630d1d 0x1bfa0a0c5930e4e) (w 0x24d4379814591a6 0xaaa0abc0050b6e 0x55c383417783da 0x1437941578bb2)) (q (w 0xce401382ac83db 0x7d63fb86f8804f 0x14f20fbc52f1329 0x45c236405b80b6) (w 0x88612a8290822f 0x15bc1aa84e90991 0x2bc20880f4845b 0x8e62d48734845f))) (q (q (w 0x1eea13cc12501a1 0x6f437d42958e82 0xf9c0608954837b 0x7ea151c3b10f62) (w 0xfe40b882b10456 0x1436741fb8a3e 0x212a152c5d30dea 0x15612a858300aa)) (q (w 0x412156c2550f49 0xc17a8799009e 0xaac0d2898a8007 0x93431e86350506) (w 0xac623083ec809f 0x17120ffc1ff02f1 0x4262d682b50212 0x41215ac5fd0b69)))) (q (q (q (w 0x9643c94105824e 0x1f2c38283ec824f 0x33e05f8669019e 0xaee3088635050d) (w 0x1ffa07fc4ed01fd 0x1aec2da85f90a5a 0xb2604f869c8583 0xb2e126887312a1)) (q (w 0xd6401589050c91 0x6bc0d58121108a 0x1c8c14387f7034e 0xfac32186b30bde) (w 0x2fc1d886a70cd2 0xfb4336812285a7 0x1a6a07cc46301f2 0x6bc15d41238b46))) (q (q (w 0x2a441f42bb891e 0x234437942d584b6 0xb7e05780ee85af 0x2bc1ef84b5118d) (w 0x16742ad857f0a16 0xf7a172c4170e52 0x156c057822f06e6 0x1bfc469815f1212)) (q (w 0x1d5413a422f882e 0x1c22182c6e305b2 0x8bc47e83078ba2 0x1a1a117c6f305ca) (w 0x24b449742e58a56 0x8be16b822e8613 0xa4a16bc2e51309 0x332172c2fb018e))))) (q (q (q (q (w 0x66c01940cd85f6 0x66e21887f08067 0xc4e0be81830e39 0x79a18ac4990fb1) (w 0x8e20f3c03f0a02 0x23c425842398b0a 0x1dfc35d854a8633 0x13a41aa80ce8637)) (q (w 0x1a62067c2a10ada 0x24d42e3431d8d26 0xc9c17c851a8673 0x88c0fe436f865a) (w 0x2d413a4373840e 0x1d343be8009032e 0x1af44bf8370832f 0x235413a43718ee6))) (q (q (w 0xf1e3a6897f0d7a 0xf9e05e813901b9 0x13721fcc13f0d2d 0xd44a043fb84ae) (w 0x161c3cc8976884f 0xc9c12282f08853 0x8fc1964245865a 0x24cc374442f8e5a)) (q (w 0x10c636686df0df2 0x11360cf849b12f1 0x74a231c031106d 0xeaa033c62100ce) (w 0x10ec04043918722 0x11b606787d688cb 0x130428644998542 0xd7e260835e896b)))) (q (q (q (w 0x1c0a1b0c4c106c1 0x130438544cd899a 0x135626a8702899f 0x1c0a26dc4db0e05) (w 0x137c38144d789ae 0x72e26081ca89bf 0x71a280c4c10a85 0x13040e441c78982)) (q (w 0x13e627c87028393 0x1c0a27ec4fd0e05 0x13ec38145058b1a 0x14362bf870289f7) (w 0x1c0a288c58b0e05 0x13dc381451f8b0a 0x142e260850a89ef 0x1c0a250c4a10e05))) (q (q (w 0x134438145378a7e 0xd6e1ad870289a3 0x1c0a0e0c1c10e05 0x134c38141b98372) (w 0x70e0e1870289a7 0x1c0a29ec7bb0e05 0x21ec381453f8dfa 0x150e42d87028a83)) (q (w 0x23822a5c61d0e05 0x55438145578982 0x136626c870282ab 0x1c0a2bfc4c11239) (w 0x1e54381449f893e 0x162e26086f68b0b 0x1c0a2c6c7a10e05 0x994381425d84ba)))))) (q (q (q (q (q (w 0x1656454870284cb 0x1c0a2f2c9910e05 0x130409e45e38bc6 0x7ee0fd8702827b) (w 0x1c0a14ac2950e05 0x130408441e783ce 0x15626080548213 0x1c0a11cc2390e05)) (q (w 0x6f43814315862a 0x8a62608228837b 0xfda260c54d0b69 0x643bc43f78cde) (w 0xb7405880a70f8a 0xc7406f40198dc6 0x18942f788690062 0x2c61ab8860814f))) (q (q (w 0xb7644984f70975 0xc7614f81850d5d 0x153637682cf0ddd 0xc9a2f5c5d50dfd) (w 0x88c19245ed8e5a 0xbd41fd85eb0bda 0x11bc47145eb8dde 0x16dc19c8535070e)) (q (w 0x11be17a88230b5a 0x14cc40b817105b9 0xb74104826c85bb 0xe5412b84dd0212) (w 0x1c1c49a85c508de 0xbd42d685b70bd6 0x426376854d0dde 0x826383822f0d99)))) (q (q (q (w 0xb761dd85110ad5 0x1bfa237c4870dfd 0x1be2217c6ef085e 0x121e1a9835b0e1e) (w 0xc9c112812500f5 0xbbe1778937024b 0x118622e84611189 0x1376334868b0bb5)) (q (w 0x10043bb84ff0e9d 0x233c36644018b02 0x16642c186e9017e 0x1bcc05c84010df2) (w 0x24c417d874889ff 0x15362fa866a8a23 0x1b3405f85110dd1 0x100420b840f0df2))) (q (q (w 0x10061e480b909fe 0x171a20bc0c91011 0xbdc19544ff8f32 0x37c09f87fc8a23) (w 0x954455413f81c6 0xa5405485e48bb7 0x9d40bd861a852b 0x17ae224830a8bcb)) (q (w 0x17140b88207102d 0xbd41fd8171864a 0x168c37682cf0ed6 0x16b40b842078b3e) (w 0x5c63b582f507f6 0xfee2e485a90451 0x20b22cfc93511e9 0x3b22f6c48f1082))))) (q (q (q (q (w 0x56c0a682f703b2 0x9c20adc2550e32 0x63413841d991ae 0x704437418d84b2) (w 0xac2f342f78a3e 0x13022fac7d303aa 0x1aec38f82cd0892 0x90c16c83248bf3)) (q (w 0x6ec07387188bfb 0x172c3ea40e7829a 0x22dc14345cb92a6 0x106437f46058996) (w 0x103620686fe8833 0x1bfa0acc1590dfd 0x101437f440f881e 0x107620e86fe880b))) (q (q (w 0x1bfa208c4110dfd 0xe9c37f445188a2 0x114e22986fe874f 0x1bfa227c44f0dfd) (w 0x119c37f446988d2 0x11ae23586fe88cf 0x1bfa23cc4790dfd 0x120437f43a98752)) (q (w 0x100e20186fe8903 0x1bfa203c4070dfd 0x11f437f43fd87fa 0x57e0af86fe88fb) (w 0x1bfa23fc47f0dfd 0x54437f444b8896 0x53e0a786fe82a3 0x1bfa0b0c1610dfd)))) (q (q (q (w 0x122c37f415d82ba 0x120e24186fe8917 0x1bfa242c4850dfd 0x11d422b44898912) (w 0x11ce23a847288af 0x10821d6c4750759 0x16dc19c442188ea 0xac62b982b08673)) (q (w 0x118a23ac5770fa9 0x15dc2e5446389da 0x3e609d80f88ae7 0xa8a09dc5790575) (w 0xa7416542a38af6 0xb2e14e82d28577 0xb4e2c084050b31 0x1f6242807d0905))) (q (q (w 0x160627c88930f51 0x1f6a14ac40d0529 0x57c07745cb854e 0x18460cc897c8c1b) (w 0x122230ec46b0b91 0x1b5230fc3a902c2 0x24c04e8621900a 0x11c41fd84288c8b)) (q (w 0x10a6123851b0482 0xf641eb85d50915 0x63424e84bb0e66 0x7a40e5807500f2) (w 0xbf417d80331252 0xce0cc8799048e 0x13e2c9804f0d65 0x17e41e8852102d5))))))) (q (q (q (q (q (q (w 0xa1a03ac4490e3e 0x2fc34d83eb0986 0x19a439185710762 0x10cc21a856a82d7) (w 0xf661d4837883d3 0x9f62a8827d0991 0x1db2219c0610cfd 0xcfc3df44358542)) (q (w 0x130e0b781c688e3 0x1662329c8690ead 0x112c1c3465b883a 0x14142b5466f889e) (w 0xb6c352467784aa 0xef4225870c8cf7 0x19fe0e182208cfb 0x1a1e1dd80af12e1))) (q (q (w 0xa0a344c39708dd 0x93414e84630eba 0x97c0e34697835e 0x8ec3fe425f9012) (w 0x3fc3498183046e 0x1a660d7803108c6 0x66427d87670699 0x584031434d9126)) (q (w 0x1c43cb469d82a2 0x1c61968213041e 0xc92107c46907e1 0x5440b0823f0f32) (w 0x13561ae84d48427 0x21e417d867f0295 0xc9c0a8851a8cff 0x3f438e46a5864a)))) (q (q (q (w 0x58419640fd81f6 0x1ab617f87990a36 0x2e413586570515 0xc8418f80f301ea) (w 0xbd4352432185c6 0xc430d4657859e 0x1abe20c859c8c37 0xf0c05b45098a12)) (q (w 0x249425281a100aa 0xf0e27b864710be 0x8c441e847d0b91 0x264a252c2fb044a) (w 0x1ea27bc9250ee6 0xd3407a80f1044a 0x12ec00d801f084e 0x6e44984fb0332))) (q (q (w 0x7e114861d0a35 0x1ee05180c702b5 0xd8c01085d50821 0x47c10e83a48043) (w 0x47e22483d081e3 0x421e844706fd 0x124c00880990796 0x243c25888890a9e)) (q (w 0x627783350956 0xfda0adc5070f11 0x116210ec56904b6 0x7cc1cc82b3085a) (w 0x58411f82f100c6 0x7ce168845702a2 0x1772114c14d01e9 0x197c14180bb034e))))) (q (q (q (q (w 0x4e42f042d19166 0x4fc34f809501c2 0x192c058413f834e 0x2fc05e85e70ffa) (w 0x223c07583048163 0x16bc1b940eb8402 0xace15b83250566 0x12e2178c4fb0dbd)) (q (w 0x9040a643059126 0xee406083e8829b 0xdfe20d882886e7 0x1b321d2c48f0e01) (w 0x106c1d541ed83da 0x18a1fbc46f090a 0x53c03143a98752 0xe4288414f82ba))) (q (q (w 0x1c52216c1e301ce 0x10ac239443d80f6 0x39e0a680e68857 0x324146869500c5) (w 0x146c18f8416829b 0xa36073836f085a 0x53614681bb0299 0x14420ddc03f0ef5)) (q (w 0xa34073803903ba 0x1bcc1e7870083bb 0x1ec180436f8de2 0x5340ee80ed036e) (w 0xa6a03dc0e7051a 0x1ea073c48f09ca 0x104407a407b887a 0x162432d40ed82be)))) (q (q (q (w 0x6de29c880c829b 0xf6407983530be1 0x57603186e502ba 0x7fa0eec35d09bd) (w 0x10da0ffc4a1093e 0x14ac23d41e983d2 0xa6e34e832a851b 0x1724180c5ab08e5)) (q (w 0x1eba1e7c2fb0f0a 0x14ec0f885130c7a 0x12ac1c585b483e3 0x18ec31b86850d72) (w 0xf66208860c8717 0x1c7220bc4190bc5 0x125c24a83a10052 0x1324060836506ce))) (q (q (w 0x1a2c26e8615102a 0xf2c32e86630cd2 0xd540d7857b0762 0x3043ff402989da) (w 0x1a2c26e88150992 0x1402060c57b0cd2 0x17242b185a902da 0x1d920b6c2fb0672)) (q (w 0x103c1324367881e 0xf941b188391346 0x140c4764265839a 0xf9622783868743) (w 0x1faa216c49d02b5 0x236068808d00c2 0xa6a21bc3fd11bd 0x494192443d8a36)))))) (q (q (q (q (q (w 0x57439580f4824b 0xec420d805f0076 0x11660ac832c888f 0x1ce2249c251132d) (w 0x14424fc57109d6 0x752028c57109d6 0x124c24844ed846a 0x123c25581870b66)) (q (w 0x440e94187888a 0x214c248400d801a 0x15ca008c54f076a 0xef41a7444588ba) (w 0x98c2b5434f8702 0x26c09f4263893a 0x21cc3e782870292 0x37c3538723049a))) (q (q (w 0x4fe35985ef01c2 0x19f20a4c51d09bd 0xff41ee4493881a 0x11ac1d444ab8776) (w 0xea634e84850916 0xd0e1a180b507bd 0xee057803b0451 0x5fc14380670161)) (q (w 0xb442ee88b3043e 0x210c35b83570c92 0xa842b881af0726 0x187c3cc417f89e2) (w 0x8a62018469115e 0x2362168c3a7070d 0x104c19e44df8ab6 0x63e0c7842c867b)))) (q (q (q (w 0x12d40e081491065 0xd041a5800906ba 0x1d0425c84bd068e 0x156c1dd83bf077a) (w 0x3f20a4c2550aca 0xb0c2d2892304a6 0x86e10f821a84a7 0xf2c1da83b30e39)) (q (w 0xed61fe87368587 0xb41b4806d01c1 0x1ac431386b30bde 0x4c41138062805b) (w 0x1b6193832d061e 0x1b8a098c61f09fd 0x11ac28d4369930a 0x172418085c489df))) (q (q (w 0x16b417a85c48603 0x4cc12f87a289ff 0x34212fc2fb00c2 0x230c14b8291011e) (w 0x97c23983850a02 0x15f417d816d0b7e 0xa5e1cf846e811f 0xf2a1c2c46b0879)) (q (w 0x1c7c3bf89150022 0x12ba008c4f3066a 0x153c1db85250666 0x17a41b983e90d26) (w 0x180c30386690efe 0xcce0c284f30c02 0xdce12682eb0f5d 0x171a1cfc15f0655))))) (q (q (q (q (w 0x215a1dbc29b09de 0x10f616c876508fe 0xc2424483750b39 0x4d4366841d01e6) (w 0xcb41218327047e 0x914447806d0f6a 0x82c13a406d85b2 0x1af433d87c5020a)) (q (w 0x1b2082c23f05b2 0xcb4122810508ae 0x11a036c2d9064e 0x1b7c37c829d0c66) (w 0x416376824d0daa 0x43e13a820b021d 0x41409ac67b0235 0xb8c12282d30dd2))) (q (q (w 0x1af41968243064e 0xb6442b806d0de6 0x19ec431810e80db 0x4b435e806d08ae) (w 0xb64193832d047e 0xf1a036c2d9078e 0x434347410585b2 0x43616c86bd0cf6)) (q (w 0x1e0a087c6970de1 0x1b6c36c86dd0762 0x4b408786e8825b 0xec412685ec821f) (w 0x1b2436286cb0d8e 0x24841088521021e 0x674074835100b2 0x16941cc817b032a)))) (q (q (q (w 0x8ac136860b04de 0x1574286893505c6 0x15d411f8599064a 0x1a74240847f0dda) (w 0xb4c109815102c2 0x43422b81f3087a 0x1b408286f302a6 0x2202cc2d90872)) (q (w 0x119c098406d8942 0x11ac37240e98b56 0xbd419c41058912 0x4141be410d8b5a) (w 0x106c0a7833f074e 0x56416d8894820b 0x14342708596821f 0x1d02096c707035e))) (q (q (w 0x1c0436a86450cf6 0x13d43e44131813a 0x20d40d281af025a 0x240c4c7414f825a) (w 0x67c3714151817e 0x5862ea829482a7 0x150c49383c5070d 0x224c3d383050b0a)) (q (w 0xdb43a084ba832b 0x1b520f9c0e9078a 0x1b343a08047021e 0xe541cd81050976) (w 0x6540f98387072e 0x1a22087c51f1126 0x16fc38b8543071e 0x14dc335871f021e)))))))) (q (q (q (q (q (q (q (w 0xe1a087c1750d3a 0x1b34082841b01d2 0x147c377810f090e 0x135c2ea81750a6e) (w 0x15c4415851f09b6 0x259c0b086f31126 0x53c0d281af09c2 0x41609685d7025a)) (q (w 0x43e203815f0d0d 0x4b620184690c3d 0x246048808907c1 0x1c320a7c44d0dc5) (w 0x13e41a24161881a 0x1ab435241958342 0x14614f805083e7 0x3413f82170ff9))) (q (q (w 0x35e31280d901ae 0x36607f800f117d 0x1fb2105c3a500a1 0x62a108c68b0d4e) (w 0x84e03585cb001a 0x35c31583170b95 0xa7c23186990426 0x18942f781af09d6)) (q (w 0x221206bc217017a 0x17742fd8025001a 0x35c1ab86490c9a 0x36410b80bd0bde) (w 0xa7c27581af0c4a 0x127c26587e7092e 0x1c8c34586b70e5e 0xa7c2b886a70d66)))) (q (q (q (w 0x82c25381af09d6 0xa7c2b885930d9a 0x1fbc397400d89d6 0xa7c2b880bf0422) (w 0x1b3400681af09d6 0x19c10b862a801b 0x1d0440340d783a2 0x246c23a420b815e)) (q (w 0x223c1b4421186aa 0xe4c346882b0efe 0x342ea815f0e02 0x2bc4c488c68427) (w 0x2ac49586d4842f 0xa1c05c80ef0126 0x1aa42a887230e3e 0x1bcc2c980510d4e))) (q (q (w 0x844378841b042e 0x15c414f84eb035e 0x84c00685d502be 0x175c37740518df2) (w 0xa6a028c0510157 0x84603082ff0866 0x3d6079808701e9 0x1c5c45782f50dd9)) (q (w 0x57c2448485071a 0x11a400684070dde 0x84e2ea80511056 0x16d4102820303a1) (w 0x18e435d85e90556 0x6bc3e3862f0c62 0x85e16285a3049a 0xb8c45783fb073d))))) (q (q (q (q (w 0x12143718439042e 0x11a4203815f111e 0x2e41a986048457 0x90e2c3877507e2) (w 0x169c18683530195 0x22bc2e182e30466 0x93411582430ac2 0x101c0d782770552)) (q (w 0x84a065c4690b0e 0xa7c2b880cb0bae 0x144415800d09d6 0xbcc062400d8baa) (w 0x7e40bc40518766 0x1be2062c4a3036a 0x1c22065c7df103a 0x17fc46b41f982da))) (q (q (w 0x20fc38a87010532 0x156c16a87610de2 0x14242a585590aba 0x17440f58145081e) (w 0x18c431c861706e6 0x84e3ac86f90c5e 0x540f8838b1169 0x7ac37182ab0a56)) (q (w 0x235c136817905b2 0x123c272883f0e2a 0x156c16a827b0362 0x103c2a585590aba) (w 0x16c438085d1028a 0x23fc49f81a50de2 0x8bc16382130fee 0x164417585a50412)))) (q (q (q (w 0x1bcc3ac86f90802 0x5647986d5049a 0x3e617380f90bcd 0xee404286730e21) (w 0x3e42ef80fb012a 0xe8c0d981b1004e 0x1b341aa85530286 0x58c38086f109c2)) (q (w 0x23bc2cb87290a96 0x24d4384859f028a 0x23cc4b086d5002a 0x1be42008277049a) (w 0x7e200ac6f30eb2 0x160c1f682b108ba 0x2164388306804f 0x374049889f03b6))) (q (q (w 0x50c01386730bde 0x1b342008855028a 0x152c1aa896300f6 0x1be42c188ef0de2) (w 0x23cc36a40278eb2 0x6940424027804e 0x51438084610f82 0xd74200854b11ee)) (q (w 0x1be42c188ef0de2 0x1ec01381630e12 0x1bcc00a87590dd2 0x19041678712802b) (w 0x5637980150dda 0x1c2013c5d11275 0x1b8c3b885fd05b2 0x1fa40bd852108b6)))))) (q (q (q (q (q (w 0x1edc331872101ce 0x152c18880270de2 0x129c00a88f30daa 0x1a40788364804f) (w 0x185429483eb098a 0x198c40086690d16 0xd5419a84e50cba 0xec440e836f00a6)) (q (w 0x142437c89630de2 0x123c224802705a6 0x152c04e83c9094e 0x9e00a88f30daa) (w 0x9c380893f0e61 0xfac13e8122804f 0x1904334868b0dda 0x1e0c1e5817b0cba))) (q (q (w 0xd54247833509ca 0x1cc437c87010762 0x1da43ef895f0de2 0x1b3403d86e90a96) (w 0x9c47986d50892 0x176420e4015802a 0x55c366857d0b32 0x543778591128a)) (q (w 0xa22013c1cf002b 0x11a42424053802a 0x23cc377406987fa 0x2ac383405380a6) (w 0x1c2203dc01500e3 0xb1c36a40858b12 0xe140df409580a6 0x1c1c41582fb11f6)))) (q (q (q (w 0x9c03d80e7802a 0x3c637482550dd2 0x3e600a882b0e0d 0x138c0c081891171) (w 0x1a6c33086850002 0x16d435c86bf0d16 0x6224848f0a56 0x10a42e482310535)) (q (w 0x12342aa40fb88d2 0x1eb433285210972 0x3ec37c83b1103a 0x112428387d10f32) (w 0x1e9a091c0530daa 0x1ad41cf800903be 0x1eb436685210c22 0x3ec37c83b10932))) (q (q (w 0x24c02986d50892 0x54383819904e2 0x18dc0bb805a81f7 0x30c32e84cb092a) (w 0x1be440e8355045a 0x1a341458321080e 0x78442380750c5e 0xbf401980650396)) (q (w 0x1bc407d82e30f32 0x66413880930246 0x9dc0d280010e02 0x93400a87070ae2) (w 0x168c16385b701e2 0x14c36a84490dda 0x7cc16c86e30de6 0xa84366400180f6))))) (q (q (q (q (w 0x78c04980390eda 0x54383819904e2 0x116c24782b480b7 0x15c41d8805b0e02) (w 0x1b5422480150e0e 0x22c09e405b80a6 0x78c01c80b7010e 0x664019827107ea)) (q (w 0x4b437885eb0e02 0x16c37c858708d2 0x543838799063e 0x1b8c37980530daa) (w 0x1d5a019c1f305b2 0x42c21285270096 0x183c38f85f910e6 0x1a9c35986a90e46))) (q (q (w 0xe2404e82a10b26 0x1c5c3668215026e 0x22bc1cf829b0656 0x1c1c07885710852) (w 0x1bb4163807b002a 0x1bcc02986d50892 0x12e04e84348073 0x11ac1c1871b07ed)) (q (w 0xe7c34a851b003e 0x1be402586cd02be 0x1b8c00080330072 0x5438381f305b2) (w 0xb1c03d80f1049a 0x1b5422486ed0b46 0x120a000c6f300a6 0x1c5c23883a7072e)))) (q (q (q (w 0x11a420182290abe 0x11c0b5865c8067 0x1c6c00f40398542 0x187c3cc839f090a) (w 0x11ac069401f82be 0x6ec20d80f5003e 0xe4366815f007e 0x13a437880330df2)) (q (w 0x1c1c2d18001099e 0x1ec02986d5002a 0x3c412682770de6 0x5438385d50dda) (w 0xbf40e583f48003 0xe7c366401f8f32 0xedc37c82410072 0x1c54004801f115e))) (q (q (w 0x9c2d1825b04b2 0x1c1c000855d0ac6 0x1ec02986d5002a 0x3c412682770de6) (w 0x1c1a000c0f90dda 0x254376401f8b9e 0x1c044b685ea8067 0x1c1c37880530daa)) (q (w 0x83426a4039802a 0x6c2138349080e 0x9c439984bb0aba 0xc5417888931192) (w 0xdfc37180390332 0x57c37981cd0ec6 0xb640f980f88037 0xd340f380390dc6))))))) (q (q (q (q (q (q (w 0x2b438a80090372 0x1bb42d1801b0146 0xcc03d80010de6 0x1c7c08f401b804e) (w 0x1c1c41283350d52 0x14c36a809d002a 0xd6c201820e8073 0x1eb437c83af007f)) (q (w 0xb64371845b051a 0x173c384851f03e6 0xe437885a30892 0x42b886ed0e02) (w 0x274013803300f6 0xa8402986d50de6 0x1c1c078801b0d9a 0x226c2da4039802a))) (q (q (w 0x148419785a30892 0xc5417888930976 0x1b3404e80390332 0x1b540e680330036) (w 0x437986ed00a6 0x11bc06d84bc8003 0xeaa00dc3d507ae 0x6c2428489089e)) (q (w 0xcac28d824708d6 0x1a7432c87868037 0x6e402140398646 0xb8c02784e109d2) (w 0x173c38480390036 0x127436686f10542 0x235c0578269085a 0x65c0198571016a)))) (q (q (q (w 0x42d180150e0e 0x6e0cc86ed00f6 0x1ee427d846d1055 0x1bc437c80090542) (w 0xff42b3825b0d9a 0x225c1388411081a 0x40cc801b031a 0x3b200dc0150e0e)) (q (w 0xb8c1db4035806a 0x1be4067895702aa 0x1aec2da84390956 0x209435386a90e46) (w 0x9342b886f11056 0x1c0437685a30066 0xb64371801b08b6 0xa842b1855d032e))) (q (q (w 0x96c00480350d9a 0x1c1c03d8001031a 0x10341a14035802a 0x251c12d8009006a) (w 0x20aa01ac001031a 0x1afc34284e30472 0x10e422580410b6a 0xcc20688d907be)) (q (w 0x1bb42d180150e0e 0x1b8c00d845b0e02 0x6344a3819705b2 0x1ec01a827102f6) (w 0xc6418d40418002 0xa8441286a90efe 0x1bc44b680210d9a 0xd4138817b0082))))) (q (q (q (q (w 0x1c1c0198571128e 0x6c22d8701002a 0x40cb82d90dc6 0x6f40ff402180f6) (w 0x11b403681b90a3e 0x10e403486f906ba 0x209435486bb0b6a 0x168c2b886f10072)) (q (w 0x235c05480b508b6 0x173c384826b04d2 0x8405786cd0542 0xb64371801b0e02) (w 0xcc03d8001032e 0xd600a87070dda 0x120c1ce8467070d 0x78c0f283751006))) (q (q (w 0x9040da80c500ae 0xe602983a900be 0x14fc35584cf0b25 0xf4c2da87170d7e) (w 0x103401c8439089e 0xa842e78709006a 0x2bc134826b0d9a 0x14cc01080b511ae)) (q (w 0x168c371801b08b6 0x15c4019819705b2 0x1ec37680150e0e 0x39c37440018002) (w 0x1ba412a807b0002 0x1c22000c0270002 0x195c377401b8b8e 0x42eb85d51056)))) (q (q (q (w 0x1bba000c0150e0e 0xbd409740158bb2 0xb1c37682570043 0x2840534027857e) (w 0x138427c86e30de2 0x148425e84b7033e 0xcbc23480270982 0x1aec49583d10df2)) (q (w 0xa9c35986a90e3e 0x1437780010dbe 0x20ac2ea8449013a 0x96413840339126) (w 0x165411881c5108e 0x138424384d909b6 0xcc41885930de2 0x1b7c15380d51126))) (q (q (w 0x9dc00286ef0002 0x20ac28f81070ae2 0x116c06b40338de6 0x151c2f084c10952) (w 0x21a41e6883b07a2 0x1aec3f2802707ce 0x11a42f786250e3e 0x164c37c86b30d52)) (q (w 0xcc38088350096 0x1b7c15387230cd2 0x15c400286ef0002 0x20ac2ea8449013a) (w 0xfc37840278de6 0xf3441886f9075e 0x9c32e86a71256 0x11242ea882b0a3e)))))) (q (q (q (q (q (w 0x1b7c15386f3013a 0x8a2013c5710002 0x11a4201835b0da6 0xfcc3a240338a3e) (w 0x25d437640358976 0xa1c140824d05c6 0x1d0424386730c6a 0xb6c13b80010b2a)) (q (w 0x224c28f80050dde 0x1c5c30986a28073 0xe54049865d049a 0x12ec3a280350212) (w 0x1be405f8039060a 0x41444981950066 0x175437884e1106a 0x1b7c15388310b26))) (q (q (w 0x1b5416d85710002 0x147c2db80050dde 0x204c01285dc806b 0x9441ac81510c92) (w 0x2fc1658819049e 0x1acc2f786a70cd2 0x1be42ea80328073 0x1b7c15383630072)) (q (w 0x1437785710002 0x93401086ec8073 0x178427640218496 0x186417181170652) (w 0x62c19a8490807f 0xe244cd81670402 0x5d438b82350492 0x1e642e488af0652)))) (q (q (q (w 0x15c4153803f00ca 0x8400086df0062 0xfe00286ef08d2 0xa5a020c097101d) (w 0xcdc164836b0872 0x17540ac8469007e 0x1c8c00286ef05b6 0x1dfc38f86250d4e)) (q (w 0x259c35886270d52 0xe437880310082 0xd435985ef0daa 0x436f82a7004e) (w 0x114c38b403f8de6 0x1bbc01084850d42 0x86321845d000a 0xaec0ea89130501))) (q (q (w 0x46401081470bc2 0x204c070809f026e 0x1be421180bf0c86 0x259c0188041007e) (w 0x17bc31280390de2 0x1a9c35987230cd2 0x16442db851f006a 0x436f82a701aa)) (q (w 0x9c36a82db0ae2 0x8637980050dde 0x1b7c380845b0639 0x20aa013c5710002) (w 0x45c2f340218042 0x252c11d82370bbe 0x1a6407f86930306 0xd60d7803108c6))))) (q (q (q (q (w 0x190c2de812105d9 0x154412684c906ae 0x87c31f8649000a 0x1ff411d85f48073) (w 0x87c01c8287017a 0x6bc35b81830bba 0x2fc1ab403f82fa 0xfc2a282810992)) (q (w 0x60c0be85dd0c92 0xe201fc1af0d6e 0x2c44a582871166 0x74c033888b004a) (w 0x19a40068035007e 0x1acc31285ef0d16 0x164c35387230d6e 0xa9c2b881af09d6))) (q (q (w 0x240c44685dc804b 0x1adc143824f0072 0x1ac3154035835e 0x3e0028999001e) (w 0x157410e85d50805 0x1ac07180930fba 0xac26481d506a6 0x62c058870102d2)) (q (w 0x1be406b800f02fe 0x87c01a80bf017a 0x19a4006827701aa 0x1acc31285ef0d16) (w 0x164c35387230d6e 0xa9c2b881af09d6 0x1b7c01286e305b2 0x1bc400286ef0002)))) (q (w 0x86400785dc8057 0x2f41ab80d90c92 0xa0412784c9017e 0x3401587c70a8a) (w 0x1acc31285ef0d16 0x164c35387230d6e 0xa9c2b881af09d6 0x3e00086df004a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,169),(1,631407757753843346914694824069),(2,5704785945),(6,544996034964021289),(7,4464575983333407121433),(8,126034243351505880654094361),(10,1572961),(11,574473397201542202150809305240),(12,106113409392684),(13,1126035161672564862),(15,2031743),(16,954829648301580313),(18,36573806455457924618985497),(19,8412260279900610945069),(20,2089328377352247384891298857541673),(22,933438224386026625155995975697),(23,22064925534484117701410825),(25,9408807862025627418720),(29,65289853477495015354867857),(35,1531271707766267929),(38,15369461917),(40,32039670540120756280557591),(42,616558823847733784346348396647),(44,136904030298285),(51,6003892859837550361137925880840209),(56,2031808),(58,1032511209818446276434380169236),(62,999920078052008032),(64,1531274456948449300),(66,16577388670),(70,340321251180721301172892841599815923196050),(71,42374193277435526145773030527508209761),(72,990909029164474515),(80,126033652970105136648265733),(85,1572985),(96,68623504908040029466372902271553159172),(101,12544907450548524589076),(102,1148536115432972441),(116,77078097784923954127315040),(117,1148537214944518297),(118,7859182254250924245088),(123,15347943288499343638536),(126,32039338390617948640468996),(127,732891635790277062173288349721),(128,1022568092977181757928139702307),(130,1031382042719625255),(134,1148554809076883643),(135,68916704777362242811404384),(137,1022571720197425513278413840422),(139,10330460438842279403528),(141,846771848574378130),(146,869299194304979095),(147,103365704179860),(148,77078245480461087681134736),(149,1044961022798831685),(152,869249709368352789),(154,869298093786677405),(157,2474709017821999043587487962570774),(159,4203851099152243314861713415437727970606841864),(160,2454463747326404793745644517212185),(162,136905708183648),(164,74962108710751226557817000),(165,106114550341789),(166,1148554806459310176),(167,129207985799212),(169,15369281580),(172,106113677893728),(173,8449626716386238996644),(174,465542171180979666169953503517726382678101),(175,106113677860960),(176,8449599694789079015520),(182,77078208586988884321558631),(184,1148553157863243963),(186,140203772993638),(195,4605588502081652497813914902140053595233902633),(199,1031441426146468003),(202,1031448572971753574),(205,122608030015634),(209,1026915284316102803),(219,591766774650142890846216044566),(224,100616522457190),(225,100617059360870),(227,783718705347706983),(228,819750800968704103),(231,2031713),(236,117109935079586),(238,74357719574409956944035942),(244,619044376919524678538777739442),(246,14228324417),(250,93699646505851275641765913),(251,1058473471150235812),(253,77077728922085228620849254),(259,140204242903163),(260,106110925832216),(261,8449581680389629616274),(264,9408708766889229410400),(267,2109625642235448025571922387771433),(269,108203214755541699262930991),(272,135252682399910),(278,108203325431499792375685158),(287,106114751766686),(297,52174774963043871980353569658660691972),(302,842273747377504358),(303,77077249117584829019578471),(305,9224480048271284723875),(306,5050887022856925598909852499124249),(316,963858841145106578),(318,886400735277397584968231051287),(320,11437260579666835849238),(324,2031681),(327,1112510068736827588),(330,1031441426145919072),(337,56826951243935376399853883689315614724),(338,139652205051969),(342,125906363687060),(345,477902286077406523709579346074),(348,38083524784860919274651664),(352,4649871451296894596805223719028002077590831108),(353,841831266642862131921423712260),(360,1053962173599522912),(361,16711868512),(363,36876037982439517922369577),(366,9224389968582357172326),(367,972894628239057046),(370,77078097667812220329992339),(375,7121289991998452064407),(379,1148524020133814374),(384,77078097870491246797242465),(387,2080865),(389,302088805383599448223119802413),(391,1144019321196298385),(393,32039854976019254292553746),(397,126034501659974905484509220),(409,3133415330454149443051461080699411555470721032),(414,75264266338148941280461001),(419,1053968221517553861),(423,8597173650677491343508),(431,13423403111),(432,14362927207),(435,136903493345376),(440,12617883801),(456,114912388055181),(463,869299193499557984),(464,1121531562515144905),(470,114912656490593),(474,9076798001594171441248),(480,9408947483511157735574),(481,5050896940586398361973088199082136),(482,1126035161941237907),(483,14295728301),(487,77077802614488131045671009),(492,7859182254251058561120),(493,75264081839173659937538200),(497,8117540287063193190533),(498,1053963823471042656),(499,84626873656075321581182996),(508,84626873593023827017908241),(510,119311441764448),(514,136903762042976),(518,119311307448416),(519,136903762026592),(520,119311307055200),(523,136902687375456),(524,136903761928288),(525,119310501748832),(526,136903761535072),(528,8006850814871858249825),(533,1004424227301081185),(535,6936759493168313663552),(536,7896107283539995852903),(537,97318323159199),(539,990910129817288800),(544,250093207523047756379608817689),(546,67402079019500010079854648),(547,465562774214825195847267183219317177770069),(549,121510733455456),(551,121510330736736),(552,121510330343520),(556,869298093987962976),(557,15301713965),(561,732891635790277066021579030553),(562,186923084324884),(563,140202699612256),(564,140202699579488),(565,140202699120736),(567,999920077515260000),(569,1004422578033639521),(570,13872496535615182544952),(571,12618036868861838139465),(572,122610378874976),(573,36876222386826011943870489),(574,122610110439520),(578,999920078052130912),(580,999917878492004448),(581,990910679237263456),(585,1031444725486919776),(594,77077027756655944974786656),(597,990910129816895584),(601,15369470100),(602,1117020814115668071),(607,8560320691627646886052),(609,783718705347731559),(614,131407277744230),(616,131407277252710),(617,131404995551334),(621,9076843043636752203878),(622,1022574139598789424553990078486),(623,1112510068736827554),(625,13134626775416653520932),(627,36573991003988744512839721),(635,15369470105),(636,128108474212454),(637,128108473950310),(638,136904835670118),(639,1148553160883183803),(642,16577388646),(645,1049464070926041191),(646,16712130662),(655,17114783846),(667,140203773485158),(670,1031441426146426982),(672,1062975419631042662),(673,1062975419899781222),(678,103669890460897385476931610),(683,136903761911911),(703,125355600715879),(704,1062975420436652134),(706,1062977070777794662),(709,136353804116071),(710,963870936511217766),(711,117112149655684),(740,140203706269886),(741,84629271813875194875027476),(749,125906363555973),(751,218255339962372),(754,2152277828591038358662916058427132255024652296),(755,217706389553168),(756,3481897),(759,3547417),(761,215507366297616),(763,89467041551042968243478564),(764,15385070992965786378260),(772,693275741587213894793495289881),(773,125907034849453),(775,3547421),(780,6287839149721668752245907385352196),(781,2152277821944817242668050094636634249244213273),(783,8191327256760424734816),(784,106113879146524),(786,3547433),(787,3514697),(789,2361403943108284235792),(790,2393462999139871937875617673019400),(795,3383611),(800,12953542820),(803,12617965732),(807,3514711),(808,216061149134924),(809,381133865048000277355576011447835461623828),(810,1067470223769706644),(813,136905707692128),(815,973114566983039885194119266308),(820,3383639),(822,3449175),(823,128657693253728),(824,9224480051571094864050),(826,8191327264458147430550),(827,1126024165750923366),(828,1130524467246309524),(829,12953297043),(831,77078097667814969444638822),(833,36573991008492344140259364),(837,3383655),(844,49183545469678380126444314332902924311),(845,15237560108916392214578),(846,106114550341728),(855,136904768561248),(861,3416445),(862,12617883811),(864,135802639327385),(872,106115556016156),(880,108312768192658),(882,905319193217540233),(885,140203706007647),(907,17114816716),(910,3911115109376611991556),(911,3416405),(913,3383607),(914,33249445000048514215288873),(915,3088695),(916,136905708183705),(925,9224480046622621474994),(926,9076798002144061595798),(928,15369281682),(933,8117540287063797284996),(937,17114800360),(940,16711868629),(943,1044961020786139300),(946,16711876791),(950,36573843380488864300204052),(959,3416421),(960,8560284664479895593158),(962,1148555359906439351),(964,8560320698775009566884),(965,16712130759),(966,972894630654935187),(967,1126035162746306686),(972,140200686117008),(977,1148524020133937302),(981,11437553315291949621270),(985,619044377030187124733630783666),(988,8560320698775009304709),(990,8449599696438547857613),(993,267426182051991750787713015844),(994,10872922261),(995,93695551328666912121307177),(998,3514649),(999,93696104717478324525719593),(1005,84627500849882925092773908),(1006,1031427680707649684),(1017,117110606282909),(1018,117110606282905),(1023,3800475185030400983044),(1028,104465886920854),(1029,8449581680389965447316),(1033,84628017358724685071810568),(1034,12618104424505784590406),(1037,1148524020469465245),(1038,1531274456680013844),(1039,1523835),(1040,117659958976631),(1045,2080889),(1047,8744815141316982169778),(1048,13872496543860580089897),(1049,8449410519962276364451),(1050,125352446599209),(1053,1531274456545304595),(1059,954852741670437013),(1060,963857191877664917),(1061,74356833937019841417511061),(1062,16845856894),(1066,16712007863),(1068,12618577314011262107670),(1070,1004420374849577106),(1071,12617965716),(1074,13134568226422339739683),(1075,6937193208378928433816684970303570),(1076,84626873593023827017891857),(1077,1107986125592780823),(1080,140200686051494),(1081,93696104717478324525588505),(1082,732891939054749633958316810245),(1083,1062975419295498403),(1084,1148524020469522592),(1087,12617810077),(1091,12953559068),(1093,89464606297072073175277604),(1095,140200685969568),(1096,84626873593025476553809925),(1097,15369789542),(1100,12617965589),(1102,703177749821822150881258446868),(1103,12282265748),(1105,302090014420140063540294221884),(1106,210474592166826155979936268296),(1110,13134550210374361522217),(1120,16711983206),(1123,1031443076219175060),(1125,990910679572963476),(1131,14295515285),(1132,990910679573217442),(1134,16624611794784794387357705),(1139,103366039601189),(1140,106115154419876),(1143,1121531561441304745),(1150,140204444393625),(1152,17114800344),(1155,8744815141316914987162),(1162,126034354072502717410123781),(1164,125357748199465),(1167,130307497607341),(1169,777463219196379063835288641562),(1170,15369470115),(1171,108312969625746),(1178,16712130686),(1180,106115154288788),(1182,1572991),(1185,990909029164441747),(1186,2080960),(1189,93695551328666912121233430),(1190,408556787324118839795493707814),(1191,125908377297061),(1196,8449599696438547783828),(1197,756693258285949060),(1200,14362787959),(1203,109959283810345),(1205,9224480048271284650147),(1209,17047404663),(1214,11007107219),(1216,900812295524974729),(1218,1603338098971090985),(1219,8449581680389629714580),(1222,69218973125754597615673480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c7c0088335030d 0x1d7c3ee40118efe 0x172c1b58093065e 0xae018806b00de) (w 0x18ac05e81171295 0x86400887010056 0x118c07f84b502f6 0xb6400783630062)) (q (w 0x189431380250dc6 0x1aa435887230bde 0x342c986a70d66 0x15c401084eb035e) (w 0x436f82a70b22 0x3e37980050dde 0x3c374817b11d1 0x4637980050dde))) (q (q (w 0x860e8888b0479 0x3c37488e90dc5 0x9637980050dde 0x6a426380670041) (w 0x13ac328871d0c52 0x226404040218ada 0x2404180210876 0x14a40128191033a)) (q (w 0x245400884e30a46 0xb643058701091e 0x95400286ef0dc6 0x1a9c345800f0dd2) (w 0x1dfc38f86b30c4a 0x15b427585930d52 0x436f82a70de6 0x21c3d1882a8023)))) (q (q (q (w 0x1bbc136826f0e82 0x44a010c255000a 0x222c11b81ad0436 0xc4c2a786530d16) (w 0x20ec1e685270a5a 0x1bb422485f9113a 0xafc16d82cf0daa 0x1c0409884650042)) (q (w 0x1c7c3bf8011130a 0x1aa42f7860f0c4a 0x15b42c986a70d66 0x436f82a709d6) (w 0x14377800f0dd2 0x19fc41540118de6 0x141400286ef05b6 0x161426885c88043))) (q (q (w 0xcbc17d846910e2 0x1754415852108b6 0x11c2fc83d10df2 0x1bbc01086d50892) (w 0xbba010c71f000a 0x21c412a87a3059e 0xb6c3e2885e804b 0x171c2a187168057)) (q (w 0x11ec22e88350a42 0x15bc1d883e90eda 0x11240a180330df2 0xc4378802b0daa) (w 0x19ac30180df01ba 0x1bb42d182c50042 0x1e8c17b80b9004a 0x1b7c153882b05f6))))) (q (q (q (q (w 0x95400286ef0002 0x24e436a40218a0a 0x1bbc0108093013a 0x4944384021800a) (w 0xb6441582fb0f46 0x95400880210dc6 0x14377800f0dd2 0xb641b8400f8de6)) (q (w 0x19ac20d815c8023 0x228c18d86f1065e 0x20d422d81850616 0x15bc00086df0e02) (w 0x122433588588043 0x227c04980e500ea 0x842ed87410012 0x1b5437684490b46))) (q (q (w 0x15bc1d8824900fe 0x2e415f82db059e 0xb9437c839f044a 0xbec43887a310f2) (w 0x1b8c12a8589019a 0x40af888f0422 0x2411288328043 0x9ac13486e50446)) (q (w 0x3bc079839f0146 0xa1c14180b905c6 0x1bb4126841b02be 0x16d2012c4f7059e) (w 0x1c7c35d83cb0256 0x11242d180250c5e 0x1be436a86ed0762 0x65415f82db059e)))) (q (q (q (w 0x41444984f70066 0x1384275883512ce 0x1ba414f85710b26 0x57c44782110042) (w 0x1b7c41585d70dde 0x414012402b8002 0xa7c008821112ce 0xd62b880010dbe)) (q (w 0x150c07481fb070d 0x940d7851f0a82 0x84427b86df0836 0xba012c0110002) (w 0x80c3a081d70106 0xabc25e82e9040a 0xb0c07e832f1246 0x1b7c0d781a71126))) (q (q (w 0xbe12685210002 0x123411a894d0979 0xf2c34d839f065e 0xa0c08e805105c6) (w 0x1bc4050802f050e 0x18dc3918035004a 0x4437182bf0e3e 0xa7c29082db0daa)) (q (w 0x9342b880010dbe 0x1b3427b82cf0dda 0x69c0f78100804b 0xcbc1e582c30a9e) (w 0x6841388567097a 0x934012800b015a 0x149c29680210dd2 0x168c2da882b0a42)))))) (q (q (q (q (q (w 0x1b8c36a86ed0892 0x4415f82db059e 0x1c7c00086df09ee 0x1baa005c6cd0d76) (w 0x574151879902ea 0xcbc19d86f9088e 0x219425880330836 0x116c0c289850de2)) (q (w 0x1ba43718571004e 0x57c010888f0422 0x436f88350e02 0x1a9c334800b1056) (w 0x1dfc38f86b30c4a 0x1b342ea802b0d52 0x2e379800f0156 0x1a2c23b85b90995))) (q (q (w 0xfaa007c3550cd2 0x94c05c863b0cda 0x4c198852701de 0x20741e585b50126) (w 0xbac007865d0d72 0x1bc43768355049a 0x1c0427b8503059e 0x6bc22482cd05ae)) (q (w 0x1384360850d0daa 0x442ce85990dc6 0x436f841d02be 0xec44b987090b42) (w 0x1c1c4a282d30df2 0x92435e811a8023 0x11641938227061e 0x1b540ac867b05b6)))) (q (q (q (w 0x1eac317871f008e 0x2fc13b87090552 0x1b7c14e82d30df2 0x246430d40138002) (w 0x8d43e184170de2 0x116400c870108b6 0xa7416986f9009a 0x95c13780010dbe)) (q (w 0x66320817b059e 0x204c1f381ab11b9 0x17bc17182850502 0x197433382b30e46) (w 0x211c05b80470112 0x24c00e80190daa 0x95c167864104de 0x2fc14e80130dda))) (q (q (w 0x436f80110d9a 0xb4c4b986f90de6 0x460058707128a 0xa4c0d182f9085d) (w 0x15404383c30386 0x212c0b780090f8a 0x442f8647003a 0x95442a858305a6)) (q (w 0x2c3838765083a 0x3c43583ea8027 0x116c33488c106aa 0x1b8c023847b0cba) (w 0xafc16d82d90daa 0x106436686f10026 0x1d9412a84e1083a 0x44374858310aa))))) (q (q (q (q (w 0xb4c37c89730762 0x1c244a285d30b42 0x3e00587070de6 0x116c00381c71181) (w 0x1b8c108847b01a2 0xb6c16c84a50daa 0x81c43887a3057e 0x1437c86ef0026)) (q (w 0x9543b286cd080a 0x15f43798001029a 0x1e0058707001e 0x8d4371845b0bc9) (w 0x56416d881b111e 0x2294049809d0daa 0xc41328701066a 0x1bc41d880bf053a))) (q (q (w 0x106427086f90d9a 0x24043a982d3083a 0x4637480010dbe 0x1bbc002865b0d99) (w 0x3c2be80070022 0x1600587070de6 0x13f43784007802a 0x436f82d70616)) (q (w 0x6dc1e7400f89c2 0x1bc412f83ef0df2 0x1c04460850302da 0xafc16c86e3001e) (w 0x1e8c0d280b9024a 0x412a82fb10e2 0x24042be8207087e 0x2052008c75309c2)))) (q (q (q (w 0x1a3434882c10c9e 0x117c2a688148027 0x132424b87ff01fa 0x16d404c85270026) (w 0x30432e86b90196 0xd5401483370662 0x10fc37c84210762 0x1b7c0d785790de6)) (q (w 0x4e12686f10002 0x181c31685e90d31 0xa74304809d0062 0x934009840b0d9a) (w 0xb6436a86ed0dc6 0x15f410382db059e 0x6bc2bc84e11202 0x1400886e91182))) (q (q (w 0x1bc400086df0de6 0x2c38387530a06 0x1f3409b87da8027 0x1a641718623064e) (w 0x12f200cc29d042e 0x247c2b3825b0dc2 0x1b8c259860b033e 0x18b405c83c10032)) (q (w 0x93414e81310062 0x249437686cd0862 0x15f421f817109ee 0x6bc2bc84a709c2) (w 0x436f80110dd2 0x140c37888c106be 0x4a00cc7070ea6 0x2c3798019057e))))))) (q (q (q (q (q (q (w 0x2fc09d4013800a 0x142c20486f90762 0x436f829d0e02 0x110409a86d48033) (w 0x93400c84fd0de2 0x1b340b8829d0dda 0x1b7c07582d90d7a 0x1d4c480857d0002)) (q (w 0x1bb200cc7010e0e 0x3c15f82c502e2 0x4c38080190dc6 0x1d4c10380110dd2) (w 0x2c383857d000e 0x1e3798005087e 0x1b8a007c005060e 0x674371401185b2))) (q (q (w 0x6610082e08027 0x7f200ec5310dc5 0x14bc37140218402 0x9e1008534804b) (w 0x1b8a014c23f0dc5 0x12fc371402b8c16 0xce0fb86e2805f 0x68a01ac1270dc5)) (q (w 0x1af437140398402 0x1061008432807f 0x232021c3c70dc5 0x16437140478402) (w 0xe601c897c8097 0x5142cc841d0549 0x3a026c5d3126a 0x134377404f828a)))) (q (q (q (w 0x51420784de809b 0x4401f804b001e 0x15f4027403f809a 0xf24007403f807e) (w 0x4e009858e8097 0x23642c788d707c5 0xfe2ec803e809b 0x9ca027c5ab0e75)) (q (w 0x1bba009c0350026 0x440214035807e 0x50201ac00f006a 0x1b7a01fc5710542) (w 0x240438440438002 0x97c1e740518ba2 0x4218816d011e 0x158c09987a280a7))) (q (q (w 0xbec1e787850b92 0x98442e85c680ab 0x134440482910ac6 0x15617d885500aa) (w 0x17409480410069 0x50c31040578002 0xccc46b80e1069e 0x10ac027803504b2)) (q (w 0x11742df805708e6 0x2fc4b086f10062 0x154374829d0df2 0x230438080430d9a) (w 0x14c3a984cd02ea 0x13e49a87090e52 0x5cc0048003064d 0x21fc3f9867b0296))))) (q (q (q (q (w 0x3da001c2db0166 0x1b5422181430636 0x116c0c282c50006 0x1ca43668043006a) (w 0x1c243a984e1126a 0x43437680038e02 0x1bc40188175009e 0x1ba414e86f9017e)) (q (w 0x230402186cd00aa 0x24d4384872900a6 0x18417e8300809f 0x13c27f86ed0006) (w 0x2fc37880311182 0x154374829d0df2 0x1ca4366870900a6 0x1442098043126a))) (q (q (w 0x17442ec86ef0eb2 0xe2e88709000e 0x1a0439185bb1295 0xb3418d40078e4a) (w 0x166a027c1850a56 0x196a028c78b0aae 0x17c01d40538afa 0x1564c3889e8077)) (q (w 0x1054057878d0415 0x9644b540578682 0x16e0ac86d480b3 0x1bba02fc4510da9) (w 0x16442e980d50412 0x2402025c04b0e12 0x1b52030c04b083e 0x113c3de40678166)))) (q (q (q (w 0x2bc20888c680d3 0x1b6167882e80d7 0x1be24e81930f11 0xf7203ac1150da9) (w 0x1ee1de84110896 0x4e1ee88cb0025 0xa4a03fc4690e11 0x20612a8221024a)) (q (w 0x772041c4670e11 0x1952043c893052a 0x23f4025408991ae 0x1ce03983908117) (w 0x12a01ac0350e0d 0x163c3a5404b80a6 0x236449819480a7 0x118a047c0010861))) (q (q (w 0x152413e4095853a 0x2662bb84dc812f 0x1c2204ec3ff0e79 0x16a4384409f8b0e) (w 0x28e2d587088143 0x1c22053c51f0e11 0x170438440ab8606 0x2c617d8708815b)) (q (w 0x1c22059c2f50e11 0xbf438440b782ea 0x30617f8708817b 0x1c22061c5370e11) (w 0x172438440c588d6 0x3362e687088197 0x1b52067c4550da9 0x41c08140d18222)))))) (q (q (q (q (q (w 0x66083801881af 0x33642680ab0199 0x13e21c804f00bd 0xdec1bb803d0759) (w 0x1fc04e8674807b 0x2761dd83fd013e 0x36604280b10035 0x18a06dc8930ced)) (q (w 0xfa06fc0c1017a 0x2cc03640e3849a 0x27c1da406d84ae 0x17406b40e580fe) (w 0x2c419540e7857a 0x2c4042878e81d3 0x3be050801a81d7 0x20605880850101))) (q (q (w 0x2fc2c98727050d 0xea078c2a10ae2 0x1dc4c0403b882a 0x36604180d881e7) (w 0xcb419380c10051 0x3d61e480048183 0xa2407bc9350289 0x3d637780f50de6)) (q (w 0x3e638383670dd1 0x3de38380f7001d 0x19e2040c0110101 0x2bc20880a10cde) (w 0xec08780d281f7 0x57c20882df00ba 0x20c1df80d68077 0x6c2b582b7018a)))) (q (q (q (w 0x176167884d04ae 0x112c00680c3070d 0x32c2428539089e 0x440af80c081fb) (w 0x1e3a060c0f50d9a 0x3fe05380a10186 0x9dc00580390075 0x1b3407b80f501be)) (q (w 0x1fc069403b8182 0x3f401c82df018a 0x104407a815f04ee 0xec36680f70016) (w 0xca201cc0430182 0x1ba201dc05b0da2 0x30601c80f50162 0x1dc00580af01d9))) (q (q (w 0xa4c11280c900c6 0x21419582550442 0xe407b80c10dd2 0xe636680f502be) (w 0x1f3c31588750c31 0x1894376824d10e6 0x164c35386b30e46 0xa9c27883110ae2)) (q (w 0x37c03280b305c6 0x18e38080f50dd2 0x177a032c0110651 0x14c05d85e702ca) (w 0x2d443480dd07ce 0x224400580130126 0x442c986b30bde 0x1fc41082a709e2))))) (q (q (q (q (w 0x11f423c81370076 0xa4032869d042a 0x1ba2008c6e9018a 0x4e29c80b7001a) (w 0x1be426d81a501e1 0x10341fe850f06ba 0x1bb4126800b01fa 0x29c00d855f109a)) (q (w 0x1a74374800d0037 0x4406585390026 0x13c42c880f500c6 0x3dc07a80810e02) (w 0x1ba2008c0430072 0x1a0c353872303ea 0x614278852b0b26 0x1fc41082e3054e))) (q (q (w 0x13c03e40298162 0x1be4354800b07fa 0x1ba42b8803f0b26 0x13c429582a70d06) (w 0x2c406f8029030a 0x153c456402985c6 0x1aa4334877f07d2 0x1be405f85930d4e)) (q (w 0x208415384f10dd2 0xee380845d00fe 0x164437487250035 0x1a7429c84f10a56) (w 0xa401d80cb0026 0x219a009c0f50e02 0x1dfc456854f04aa 0x164c35386a90cd2)))) (q (q (q (w 0xa9c27886f90ade 0x3d4014845d00fe 0x4400980850e02 0xcaa00dc0f70072) (w 0x1a7411086250bee 0x139c2c980b70d66 0xa9c0c284f10ade 0x134c072403b810a)) (q (w 0x1be4273800b0442 0x214153852b0076 0x4c00d80290196 0x4401c80f701ea) (w 0x4600080430e02 0x1c04247857f0959 0xae432f85f28027 0xa6045800e8037))) (q (q (w 0x175400880030e0d 0x33c1c340118022 0xee2e880108073 0x4a01fc5cf0021) (w 0x143405f829d000e 0x51436686f901f2 0x14ac383804b05a6 0xec00280010022)) (q (w 0x173c3808043030a 0xf62003c0350022 0x1b12008c0a5018e 0x1a009c2a7053e) (w 0x163c19e4007807e 0xee059805c806b 0x38404d81390035 0x2fc40983f9027e)))))))) (q (q (q (q (q (q (w 0x1acc2f786a70e46 0x213416e401b8062 0xfe003889304ae 0x2134139894f0ad5) (w 0xd1a027c00704ae 0x66c171809101fe 0x11bc37680e30106 0x13c4b380730df2)) (q (w 0x224c37485cf014e 0x34403a84ab052a 0x17c033888700b6 0x4fa027c5d5000e) (w 0x2741a980b9005a 0x1f3c00d86f901ca 0x20c401886a70e46 0x259c37886ed0ae2))) (q (q (w 0x173c053803b0dd2 0x35400983111126 0x13c00385d5052a 0x2200dc7070086) (w 0x28c1de83c500b2 0x1ee40178033070e 0x54c053889309f6 0x6c0384009800e)) (q (w 0x112c1de81e88037 0x1a016c0a30106 0x99c2b5402f89ee 0x6840c984f70b1e) (w 0x1b340e7806b01f6 0x6c449801f014e 0x28c06c401b800e 0xce28180068063)))) (q (q (q (w 0x1a01dc341000d 0x126c003404f8332 0x1661a5800680a7 0x1a00ec01d000d) (w 0x684003405b8326 0x96012800680bb 0x1a031c4bd000d 0xd1c00340658ce2)) (q (w 0x1ce3a0800680e3 0x1a03ac98d000d 0xf6c00340779016 0x5e00b800680fb) (w 0x1a040c877000d 0xab400340838f66 0x24646080068117 0x1a049c959000d))) (q (q (w 0x13e4003409b8a7a 0x2964498006813b 0x1a053c5db000d 0x124c00340b382b6) (w 0x2e60a48006816f 0x1a05dc581000d 0x63c00340bf8742 0x31e13180068183)) (q (w 0x1a046c08d000d 0x584003402b8056 0x3460a780068193 0x1a069c153000d) (w 0x154003405780ae 0x1be037800680ab 0x1a043c087000d 0x1ac003406980d2))))) (q (q (q (q (w 0x1e06d800680d7 0x227c227894300e5 0x3fc03888d7070e 0x95414985d50062) (w 0x141405882210382 0xc600d801f0e0e 0x1c0448517004d 0x1bc04680d30b1e)) (q (w 0x9e05d809b013a 0x18a037c067113d 0x760388387003a 0x9405080b900c9) (w 0x2400a802d003a 0x95428280a501a6 0xf8405080708013 0x1cc0374015800e))) (q (q (w 0x19c02f8015077e 0x29412a8505005a 0x840738048803b 0x11c1cd825d0046) (w 0x31406b4021870e 0x840618907019a 0xefc05c858f00b2 0x213401f80ab0cee)) (q (w 0x9c04582730032 0x29412a8505005a 0x2841f2401d803a 0x1742c78007002a) (w 0x242ea802d003a 0x235c12a8505014a 0x19da004c707127a 0x7605280a3077a)))) (q (q (q (w 0x1c422784370b19 0x21a010c01d070e 0x8405080c305ba 0x9540e085050baa) (w 0x24f40048707014a 0x28400c80388013 0x163c0038015109a 0x1fd444f80d300b6)) (q (w 0x7400480af014e 0x6c0188255127a 0x24a003c00f0122 0x2c206805f00ce) (w 0xd2004c1cf0e0e 0xdc1c08383019e 0x1f403a803d0182 0x3c019803b0826))) (q (q (w 0x1c004803300a2 0x18400480330d5e 0x13c05940098012 0x542b381d8802b) (w 0x3a00ac04f0182 0x1e04147401980ae 0xec019803d11de 0x144007807d0826)) (q (w 0x18400381cf0066 0x37c077401b839e 0x1fc04f861f070e 0x10341dd8069016e) (w 0x72200ec01b003e 0x5e4075878f017a 0x8600385190a2a 0xb441bc895b0915)))))) (q (q (q (q (q (w 0x1cc05a80810042 0x15942b48561077e 0x3241478093009a 0x5420680b70076) (w 0x1bb412680f08043 0x1dc37482cf035e 0x8e003803b00aa 0x1484036881f0b69)) (q (w 0x8c054807300c6 0x164c16686a90d76 0xe1c153805301a2 0xec38386cd0df2) (w 0x5400b84e10b16 0x10e4227800706c2 0xd84021801f0042 0x2405b840d003a))) (q (q (w 0x6400780070036 0x2401986ae8013 0x111406540098036 0xa0c11682e30a9e) (w 0x264391868b012e 0x15b423a83550d4e 0x1bc437c800709d2 0x3429c80cb00fe)) (q (w 0x1bc2006c007035e 0xb4c04740158012 0x173c38380070012 0x12c00f40178ba2) (w 0x239a00bc5d1002e 0xb3c42680c711ae 0x27c1dd809504ae 0x23c00586cd0dda)))) (q (q (q (w 0x2e00380170012 0x9343e382e30019 0x1c8c31280150016 0x17542c986a70d66) (w 0x24021801309d6 0x1ba4003856d002e 0x362c881ce8017 0x12241ef80ad0105)) (q (w 0x1e42c782670656 0x17401780f3008a 0x1044076807b00b6 0x2407d80af00d6) (w 0x10c0e6800502be 0x2e00b800d0016 0x243838759011d 0x3600780070016))) (q (q (w 0x34014800b0e0d 0xe00181ce8017 0x2c00f83670009 0x11f41ee400d8006) (w 0x8c407480cb08f2 0x174261858f044a 0xa44001889f00b6 0x2c12a80850162)) (q (w 0x1040744013800e 0x4c054884904f2 0x95405882930056 0xd7c072800b010a) (w 0x400380030012 0x60018005001a 0x4402a805b124d 0x2c057806b0822))))) (q (q (w 0xc00080050006 0x1bba002c93d0003 0x1c1c2eb80098002 0x1449a80be8017) (w 0xd7c072808e801b 0x14005800d06ce 0x240f680070006 0x24f449a87288007)) (w 0x2414480010006 0x1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h56 h58 h64 h90 h92 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,Z2252,Z3432⟩,⟨Z386,Z1362,Z2476,Z3775⟩,⟨Z635,Z1590,Z2683,(R (R Z4154 u56 56) u120 120)⟩,⟨Z871,(R u101 Z1891 101),(R u121 Z3028 121),Z871⟩⟩,⟨⟨(R u65 Z71 65),Z1151,Z2271,Z3512⟩,⟨Z458,Z1404,(R u121 Z2529 121),Z3840⟩,⟨(R u7 Z725 7),Z1635,Z2753,(R u7 Z725 7)⟩,⟨(R u90 Z910 90),Z2022,(R u62 (R u57 Z3106 57) 62),(R u90 Z910 90)⟩⟩,⟨⟨(R Z188 u67 67),Z1213,Z2342,Z3610⟩,⟨Z509,(R u62 Z1504 62),Z2594,Z3877⟩,⟨Z770,Z1752,Z2850,Z770⟩,⟨Z958,(R u121 Z2102 121),Z3256,Z958⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),Z2388,Z3710⟩,⟨(R Z571 u44 44),(R Z1550 u126 126),Z2647,Z4001⟩,⟨Z804,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2940 121),Z804⟩,⟨Z1006,(R Z2168 u122 122),Z3322,Z1006⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1109,Z2257,Z3437⟩,⟨(R u65 Z418 65),Z1366,(R Z2486 u128 128),Z3783⟩,⟨Z675,Z1597,Z2693,(R (R Z4164 u56 56) u120 120)⟩,⟨Z883,Z1905,(R u121 Z3038 121),Z883⟩⟩,⟨⟨Z157,(R u71 Z1165 71),Z2299,Z3546⟩,⟨(R u90 Z476 90),Z1447,Z2560,Z3859⟩,⟨(R u71 Z740 71),(R Z1656 u128 128),(R u62 Z2770 62),(R u71 Z740 71)⟩,⟨Z921,Z2055,(R u121 Z3142 121),Z921⟩⟩,⟨⟨(R Z192 u67 67),(R Z1231 u120 120),(R u62 Z2348 62),Z3644⟩,⟨Z525,(R u62 Z1515 62),Z2618,Z3952⟩,⟨Z782,Z1757,(R u57 Z2922 57),Z782⟩,⟨(R Z968 u67 67),Z2117,(R Z3261 u128 128),(R Z968 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1320 90),Z2414,Z3716⟩,⟨Z583,Z1565,Z2655,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u1 Z821 1),(R Z1843 u44 44),(R u121 Z2944 121),(R u1 Z821 1)⟩,⟨(R Z1022 u92 92),(R Z2193 u44 44),Z3335,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1126,Z2262,Z3463⟩,⟨(R u65 Z431 65),(R Z1389 u92 92),(R u57 Z2493 57),Z3791⟩,⟨Z701,Z1606,(R u37 Z2719 37),Z701⟩,⟨(R u90 Z895 90),(R u101 Z1935 101),Z3052,(R u90 Z895 90)⟩⟩,⟨⟨Z161,(R u71 Z1174 71),(R u101 Z2317 101),Z3577⟩,⟨(R u90 Z483 90),Z1475,(R Z2567 u58 58),Z3863⟩,⟨(R u71 Z748 71),Z1723,Z2798,(R u71 Z748 71)⟩,⟨Z932,(R u57 Z2067 57),(R u121 Z3150 121),Z932⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2368,Z3658⟩,⟨(R Z541 u67 67),Z1528,Z2627,Z3961⟩,⟨Z794,(R Z1763 u97 97),(R u57 Z2927 57),Z794⟩,⟨Z992,(R (R Z2143 u44 44) u58 58),(R u64 (R u62 Z3267 62) 64),Z992⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R u90 Z1338 90) u92 92) u122 122),Z2427,Z3722⟩,⟨(R Z596 u92 92),Z1581,Z2662,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z1858,(R u57 Z3003 57),(R u65 Z843 65)⟩,⟨Z1032,Z2217,Z3382,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2266,Z3488⟩,⟨Z447,Z1393,(R u121 Z2516 121),Z3830⟩,⟨(R u7 Z714 7),(R u64 Z1615 64),(R u101 Z2736 101),(R u7 Z714 7)⟩,⟨(R u90 Z905 90),(R u101 Z1940 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u90 Z905 90)⟩⟩,⟨⟨Z184,Z1193,Z2329,Z3591⟩,⟨Z493,Z1497,(R Z2589 u122 122),Z3873⟩,⟨Z759,Z1728,Z2806,Z759⟩,⟨Z947,(R u57 Z2080 57),(R u64 Z3219 64),Z947⟩⟩,⟨⟨(R Z295 u69 69),(R u121 (R u90 Z1270 90) 121),(R Z2380 u126 126),Z3670⟩,⟨Z548,(R u90 Z1537 90),Z2643,Z3987⟩,⟨Z800,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z2936 121),Z800⟩,⟨Z999,Z2161,(R u64 (R u62 Z3280 62) 64),Z999⟩⟩,⟨⟨(R u71 Z367 71),Z1346,Z2465,Z3750⟩,⟨Z602,Z1585,Z2676,(R (R Z4143 u56 56) u120 120)⟩,⟨Z859,Z1866,(R u57 Z3014 57),Z859⟩,⟨Z1062,Z2221,Z3388,Z1062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1080,Z2254,Z3433⟩,⟨Z387,Z1363,(R Z2482 u128 128),Z3776⟩,⟨(R Z647 u69 69),Z1592,Z2687,(R (R Z4158 u56 56) u120 120)⟩,⟨Z876,(R u101 Z1892 101),(R u121 Z3029 121),Z876⟩⟩,⟨⟨Z87,(R u71 Z1158 71),Z2273,Z3514⟩,⟨(R u90 Z469 90),Z1411,(R u121 Z2532 121),Z3841⟩,⟨Z728,Z1646,(R u62 Z2758 62),Z728⟩,⟨Z913,Z2029,(R u62 (R u57 Z3112 57) 62),Z913⟩⟩,⟨⟨(R Z189 u67 67),Z1219,(R u62 Z2345 62),Z3613⟩,⟨Z512,Z1508,Z2610,Z3881⟩,⟨Z771,Z1753,(R (R Z2855 u103 103) u120 120),Z771⟩,⟨Z961,(R u121 Z2106 121),(R Z3258 u128 128),Z961⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1279 121),Z2389,Z3712⟩,⟨(R Z572 u44 44),Z1553,Z2649,(R (R Z4013 u56 56) u120 120)⟩,⟨Z806,Z1818,(R u121 Z2941 121),Z806⟩,⟨(R Z1017 u92 92),(R Z2169 u122 122),Z3327,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1114,Z2259,Z3439⟩,⟨(R u65 Z422 65),Z1367,(R Z2487 u128 128),Z3784⟩,⟨Z678,Z1598,(R Z2696 u120 120),Z678⟩,⟨(R Z889 u26 26),(R u37 Z1910 37),(R u121 Z3039 121),(R Z889 u26 26)⟩⟩,⟨⟨Z158,(R u71 Z1169 71),(R u101 Z2304 101),Z3550⟩,⟨(R u90 Z478 90),Z1469,(R Z2562 u58 58),Z3860⟩,⟨(R u71 Z742 71),(R (R Z1657 u92 92) u128 128),(R u62 Z2771 62),(R u71 Z742 71)⟩,⟨Z922,(R (R Z2060 u103 103) u120 120),(R u121 Z3143 121),Z922⟩⟩,⟨⟨Z261,Z1235,Z2356,Z3645⟩,⟨Z526,(R u62 Z1516 62),Z2619,Z3954⟩,⟨Z787,Z1758,(R u57 Z2923 57),Z787⟩,⟨(R Z969 u67 67),(R (R Z2138 u44 44) u58 58),(R Z3262 u128 128),(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1331 90),Z2418,Z3718⟩,⟨Z585,Z1566,Z2656,Z4049⟩,⟨(R u1 Z830 1),(R Z1844 u44 44),(R (R u121 Z2945 121) u122 122),(R u1 Z830 1)⟩,⟨Z1023,(R Z2194 u44 44),Z3337,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1128,Z2263,Z3469⟩,⟨Z440,(R Z1390 u92 92),(R u57 Z2497 57),Z3809⟩,⟨Z703,(R u64 Z1610 64),Z2722,Z703⟩,⟨(R u90 Z899 90),(R u101 Z1936 101),(R (R Z3076 u44 44) u58 58),(R u90 Z899 90)⟩⟩,⟨⟨Z179,(R u71 Z1175 71),(R u101 Z2320 101),Z3578⟩,⟨(R u90 Z485 90),Z1494,Z2571,Z3864⟩,⟨(R u71 Z749 71),Z1724,(R (R Z2801 u120 120) u126 126),(R u71 Z749 71)⟩,⟨Z935,(R u57 Z2070 57),(R u62 Z3166 62),Z935⟩⟩,⟨⟨Z289,(R u57 Z1253 57),Z2370,Z3660⟩,⟨(R Z545 u67 67),(R u90 Z1531 90),Z2639,Z3964⟩,⟨Z796,Z1765,(R u57 Z2928 57),Z796⟩,⟨Z994,Z2150,(R u64 (R u62 Z3268 62) 64),Z994⟩⟩,⟨⟨(R u71 Z364 71),(R (R u90 Z1339 90) u122 122),(R Z2430 u103 103),Z3724⟩,⟨(R Z597 u92 92),Z1582,Z2663,(R (R Z4136 u56 56) u120 120)⟩,⟨(R u65 Z845 65),Z1860,(R u57 Z3011 57),(R u65 Z845 65)⟩,⟨Z1051,Z2218,Z3384,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1146 7),Z2267,Z3508⟩,⟨Z451,Z1400,(R u121 Z2519 121),Z3833⟩,⟨(R u7 Z720 7),(R u64 Z1616 64),(R u101 Z2740 101),(R u7 Z720 7)⟩,⟨Z906,(R u101 Z1941 101),(R (R Z3102 u92 92) u122 122),Z906⟩⟩,⟨⟨Z185,Z1194,(R u62 Z2335 62),Z3593⟩,⟨Z496,Z1498,(R Z2591 u122 122),Z3874⟩,⟨Z762,Z1732,Z2817,Z762⟩,⟨Z948,(R u121 Z2093 121),(R u64 Z3220 64),Z948⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 (R u90 Z1271 90) 121),(R Z2381 u126 126),Z3689⟩,⟨Z557,(R u90 Z1538 90),Z2644,Z3991⟩,⟨Z801,Z1799,(R u121 Z2937 121),Z801⟩,⟨Z1000,(R Z2164 u122 122),Z3317,Z1000⟩⟩,⟨⟨(R u71 Z368 71),Z1349,Z2466,Z3752⟩,⟨Z605,Z1586,Z2677,Z4144⟩,⟨Z864,Z1868,(R u57 Z3015 57),Z864⟩,⟨(R Z1070 u69 69),Z2222,Z3390,(R Z1070 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1083,Z2255,Z3434⟩,⟨Z410,Z1364,(R Z2484 u128 128),Z3778⟩,⟨(R Z651 u69 69),Z1594,Z2688,Z4159⟩,⟨Z877,(R u101 Z1901 101),(R u121 Z3036 121),Z877⟩⟩,⟨⟨Z155,(R u71 Z1161 71),(R u37 Z2278 37),Z3515⟩,⟨Z470,Z1413,(R Z2537 u97 97),Z3854⟩,⟨(R u71 Z736 71),(R (R Z1654 u92 92) u128 128),Z2760,(R u71 Z736 71)⟩,⟨Z917,(R (R Z2035 u39 39) u56 56),(R u57 Z3118 57),Z917⟩⟩,⟨⟨(R Z190 u67 67),Z1222,(R u62 Z2346 62),Z3616⟩,⟨(R Z515 u3 3),(R u62 Z1509 62),Z2615,Z3943⟩,⟨Z775,Z1754,(R u57 Z2920 57),Z775⟩,⟨(R Z964 u67 67),(R u121 Z2109 121),(R Z3259 u128 128),(R Z964 u67 67)⟩⟩,⟨⟨Z334,(R u121 Z1280 121),(R Z2406 u39 39),Z3713⟩,⟨Z576,Z1554,Z2650,Z4042⟩,⟨Z811,(R Z1839 u44 44),(R u121 Z2942 121),Z811⟩,⟨(R Z1018 u92 92),Z2170,Z3328,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1117,Z2260,Z3454⟩,⟨(R u65 Z424 65),Z1384,Z2488,Z3786⟩,⟨Z691,Z1600,(R Z2698 u120 120),Z691⟩,⟨(R u90 Z892 90),(R u101 Z1933 101),(R u121 Z3040 121),(R u90 Z892 90)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),(R u101 Z2311 101),Z3572⟩,⟨(R u90 Z480 90),Z1470,(R Z2563 u58 58),Z3861⟩,⟨(R u71 Z745 71),(R (R Z1658 u92 92) u128 128),(R u62 Z2773 62),(R u71 Z745 71)⟩,⟨Z924,(R (R Z2061 u103 103) u120 120),(R u121 Z3144 121),Z924⟩⟩,⟨⟨Z264,(R u57 Z1248 57),Z2359,Z3651⟩,⟨Z529,(R u62 Z1520 62),Z2621,(R (R Z3956 u56 56) u120 120)⟩,⟨Z790,(R Z1760 u97 97),(R u57 Z2924 57),Z790⟩,⟨Z970,(R (R Z2140 u44 44) u58 58),Z3263,Z970⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u90 Z1336 90) u92 92) u122 122),Z2420,Z3719⟩,⟨(R Z593 u92 92),Z1577,Z2657,(R (R Z4061 u56 56) u120 120)⟩,⟨Z833,Z1846,(R u57 Z3001 57),Z833⟩,⟨Z1025,(R Z2195 u44 44),Z3338,Z1025⟩⟩⟩,⟨⟨⟨Z61,Z1129,Z2264,Z3477⟩,⟨Z441,(R Z1391 u92 92),(R u57 Z2499 57),Z3823⟩,⟨Z704,(R u64 Z1613 64),(R u101 Z2729 101),Z704⟩,⟨(R u90 Z901 90),(R u101 Z1937 101),(R (R Z3099 u122 122) u128 128),(R u90 Z901 90)⟩⟩,⟨⟨Z181,Z1182,(R u101 Z2322 101),Z3579⟩,⟨(R u90 Z486 90),Z1495,Z2583,Z3866⟩,⟨(R u71 Z751 71),Z1726,(R (R Z2803 u120 120) u126 126),(R u71 Z751 71)⟩,⟨Z944,(R u57 Z2074 57),(R u62 (R Z3183 u58 58) 62),Z944⟩⟩,⟨⟨Z293,(R u121 (R u90 Z1265 90) 121),Z2373,Z3663⟩,⟨Z546,(R u90 Z1532 90),Z2641,(R (R Z3976 u56 56) u120 120)⟩,⟨Z798,Z1773,(R (R u57 Z2929 57) u58 58),Z798⟩,⟨Z995,Z2156,(R u64 (R u62 Z3276 62) 64),Z995⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u90 Z1340 90) u92 92) u122 122),Z2435,Z3733⟩,⟨(R Z598 u92 92),Z1583,Z2667,Z4139⟩,⟨(R u65 Z847 65),Z1863,(R u57 Z3012 57),(R u65 Z847 65)⟩,⟨Z1054,Z2219,Z3385,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u7 Z1148 7),Z2268,Z3509⟩,⟨Z453,Z1402,(R u121 Z2523 121),Z3835⟩,⟨(R u7 Z722 7),Z1627,(R u101 Z2742 101),(R u7 Z722 7)⟩,⟨(R u90 Z907 90),Z1957,(R (R (R Z3104 u92 92) u122 122) u128 128),(R u90 Z907 90)⟩⟩,⟨⟨Z186,(R Z1206 u56 56),Z2336,Z3596⟩,⟨Z499,Z1499,(R Z2592 u122 122),Z3875⟩,⟨Z764,Z1749,(R (R Z2830 u39 39) u56 56),Z764⟩,⟨Z950,(R u121 Z2096 121),Z3231,Z950⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1274 121),Z2382,Z3707⟩,⟨(R Z569 u44 44),Z1540,Z2645,Z3993⟩,⟨Z802,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2938 121),Z802⟩,⟨Z1002,(R Z2166 u122 122),Z3319,Z1002⟩⟩,⟨⟨(R u71 Z369 71),Z1355,Z2468,Z3756⟩,⟨Z609,Z1588,Z2681,Z4146⟩,⟨Z865,Z1870,(R u121 Z3026 121),Z865⟩,⟨(R Z1072 u69 69),Z2250,Z3410,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1103,Z2256,Z3436⟩,⟨(R u65 Z415 65),Z1365,(R Z2485 u128 128),Z3780⟩,⟨Z652,Z1595,Z2689,(R (R Z4162 u56 56) u120 120)⟩,⟨Z880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3037 121),Z880⟩⟩,⟨⟨Z156,(R u71 Z1163 71),(R u37 Z2291 37),Z3536⟩,⟨(R u90 Z472 90),Z1414,Z2541,Z3858⟩,⟨(R u71 Z739 71),(R (R Z1655 u92 92) u128 128),(R u62 Z2762 62),(R u71 Z739 71)⟩,⟨Z919,Z2048,(R u57 Z3124 57),Z919⟩⟩,⟨⟨(R Z191 u67 67),Z1225,Z2347,Z3620⟩,⟨Z522,(R u62 Z1510 62),Z2616,Z3948⟩,⟨Z776,Z1755,(R u57 Z2921 57),Z776⟩,⟨(R Z966 u67 67),(R Z2112 u97 97),(R Z3260 u128 128),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1319 90),Z2411,Z3715⟩,⟨Z577,Z1564,Z2651,Z4045⟩,⟨(R u1 Z814 1),(R Z1842 u44 44),(R u121 Z2943 121),(R u1 Z814 1)⟩,⟨(R Z1020 u92 92),(R Z2191 u44 44),Z3330,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1124,Z2261,Z3458⟩,⟨(R u65 Z427 65),(R Z1388 u92 92),(R u57 Z2490 57),Z3789⟩,⟨Z699,Z1605,(R Z2699 u120 120),Z699⟩,⟨Z894,(R u101 Z1934 101),(R u121 Z3041 121),Z894⟩⟩,⟨⟨Z160,(R u71 Z1172 71),(R u101 Z2313 101),Z3574⟩,⟨(R u90 Z482 90),Z1472,(R Z2565 u58 58),Z3862⟩,⟨(R u71 Z746 71),Z1712,Z2786,(R u71 Z746 71)⟩,⟨Z926,Z2064,(R u121 Z3149 121),Z926⟩⟩,⟨⟨Z284,(R u57 Z1250 57),Z2366,Z3656⟩,⟨(R Z540 u67 67),(R u90 Z1527 90),Z2626,Z3959⟩,⟨Z791,(R Z1761 u97 97),(R u57 Z2926 57),Z791⟩,⟨Z991,(R (R Z2141 u44 44) u58 58),(R u64 (R u62 Z3265 62) 64),Z991⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u90 Z1337 90) u92 92) u122 122),Z2424,Z3721⟩,⟨(R Z595 u92 92),Z1580,Z2661,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u65 Z840 65),Z1852,(R u57 Z3002 57),(R u65 Z840 65)⟩,⟨Z1028,Z2203,Z3339,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1137 7),Z2265,Z3479⟩,⟨Z444,(R Z1392 u92 92),(R u57 Z2503 57),Z3824⟩,⟨(R u7 Z713 7),Z1614,(R u101 Z2734 101),(R u7 Z713 7)⟩,⟨(R u90 Z904 90),(R u101 Z1939 101),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u90 Z904 90)⟩⟩,⟨⟨Z183,Z1183,Z2325,Z3589⟩,⟨Z488,Z1496,(R Z2588 u122 122),Z3868⟩,⟨Z758,Z1727,(R (R Z2805 u120 120) u126 126),Z758⟩,⟨Z945,(R u57 Z2076 57),Z3211,Z945⟩⟩,⟨⟨(R Z294 u69 69),(R u121 (R u90 Z1268 90) 121),(R Z2378 u126 126),Z3665⟩,⟨Z547,Z1534,Z2642,Z3982⟩,⟨Z799,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2935 121),Z799⟩,⟨Z996,Z2158,(R u64 (R u62 Z3277 62) 64),Z996⟩⟩,⟨⟨(R u71 Z366 71),Z1341,(R u64 Z2438 64),Z3735⟩,⟨Z599,Z1584,Z2675,Z4142⟩,⟨(R u65 Z856 65),Z1865,(R u57 Z3013 57),(R u65 Z856 65)⟩,⟨Z1058,Z2220,Z3386,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u7 Z1149 7),Z2269,Z3510⟩,⟨Z455,Z1403,(R u121 Z2525 121),Z3837⟩,⟨(R u7 Z723 7),Z1634,Z2748,(R u7 Z723 7)⟩,⟨(R u90 Z908 90),Z2011,Z3105,(R u90 Z908 90)⟩⟩,⟨⟨Z187,Z1210,(R u62 Z2341 62),Z3608⟩,⟨Z503,Z1500,(R Z2593 u122 122),Z3876⟩,⟨Z769,Z1750,Z2843,Z769⟩,⟨Z952,(R u121 Z2100 121),Z3251,Z952⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1276 121),Z2383,Z3708⟩,⟨(R Z570 u44 44),(R u90 Z1543 90),Z2646,(R (R Z3995 u56 56) u120 120)⟩,⟨Z803,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2939 121),Z803⟩,⟨Z1003,(R Z2167 u122 122),Z3321,Z1003⟩⟩,⟨⟨(R u71 Z370 71),Z1358,Z2474,Z3763⟩,⟨Z631,Z1589,Z2682,(R (R Z4149 u56 56) u120 120)⟩,⟨Z868,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3027 121),Z868⟩,⟨(R Z1073 u69 69),Z2251,Z3430,(R Z1073 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
