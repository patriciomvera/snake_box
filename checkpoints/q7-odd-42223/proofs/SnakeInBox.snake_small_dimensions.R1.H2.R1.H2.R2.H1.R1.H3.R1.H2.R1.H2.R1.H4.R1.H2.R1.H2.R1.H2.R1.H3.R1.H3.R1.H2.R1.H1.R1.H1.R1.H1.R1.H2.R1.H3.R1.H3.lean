import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2461390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1017906985415508131) (lf 1597507) (lf 61029942616103)) (node (node (lf 1302673) (lf 1597447) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582308) (lf 7315497029) (lf 69826438291503)) (node (node (lf 7822230220957885309060) (lf 126455112319016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416572945) (lf 999917878962176150) (lf 14093884496544902529118)) (node (node (lf 121506572181645) (lf 14227767363) (lf 121506572181645) (lf 121506572181645)) (lf 137451705688218) (lf 69825364451415) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 13758931077) (lf 7047274597)) (node (node (lf 82209907429036952849055752) (lf 17046683655) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102815948431523) (lf 1827023) (lf 1657384043480219696)) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (lf 3557187619) (lf 14564384921) (lf 17249067201)) (node (node (lf 12819112095) (lf 15033172047) (lf 12819112095) (lf 12819112095)) (lf 368669) (lf 53332690018385) (lf 3211583))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 8412526040113757855876) (lf 15638143175) (lf 16040960235)) (node (node (lf 14161207443) (lf 125354526933016) (lf 14161207443) (lf 14161207443)) (lf 130304007577741) (lf 5839151123) (lf 8523800679)) (node (node (lf 48929945329673) (lf 13087719478) (lf 48929945329673) (lf 48929945329673)) (lf 1499191) (lf 16846151899) (lf 3211529)) (node (node (lf 35736342700049) (lf 139652339056726) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405487) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 11342651529) (lf 10200743943) (lf 11342651529) (lf 11342651529)) (lf 127005875298467) (lf 12175328519692063703106) (lf 7315693645)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 121510330785989) (lf 1007707)) (node (node (lf 50029725442067) (lf 125356808634426) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813353) (lf 123709890977949) (lf 3408153)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 8634112179769926238370) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 811075) (lf 108203214755541699262988326)) (node (node (lf 1433735) (lf 1105999) (lf 1433735) (lf 1433735)) (lf 92919941079177) (lf 14832738501) (lf 1144045712696983758)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 91880723694654925561987088) (lf 1777753) (lf 14093884494345342271550)) (node (node (lf 990878240020267148) (lf 15033172035) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362559533) (lf 123710025195735) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 125908377247941) (lf 1621353597059760168)) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 6510223377) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 14564368537) (lf 3187075)) (node (node (lf 14966579355) (lf 15435874383) (lf 14966579355) (lf 14966579355)) (lf 35738356211759) (lf 53332287299617) (lf 3375425))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 15637979273) (lf 16040943787)) (node (node (lf 29138736029715) (lf 94568469331996) (lf 29138736029715) (lf 29138736029715)) (lf 1062946280693907596) (lf 14698602707) (lf 7986798647)) (node (node (lf 84628054252200188107210760) (lf 123157516910646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93694038668630720082395158) (lf 1810525) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 126459138850916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372703) (lf 1859683) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 11274616839) (lf 86321394720901) (lf 86321394720901)) (lf 8486322021408760414342) (lf 1925325) (lf 130307833233612)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 990910679573217428) (lf 8523833403)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 121510330736797) (lf 3522841)) (node (lf 8264866511433774596240) (lf 4362592305) (lf 59930162274341) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 1859779) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 7449976913)) (node (node (lf 47832447049751) (lf 11543371820) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 53332287332377) (lf 141304358756543)) (node (node (lf 4228128799) (lf 15435874371) (lf 4228128799) (lf 4228128799)) (lf 483373) (lf 140202699579551) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 8412670172895966150788) (lf 15638257833)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421184014633310388236) (lf 123709085556881) (lf 811091)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 3825639461) (lf 15101272217) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 117661971955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 12986944727638820388896) (lf 3506497))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88859811120685952352403462) (lf 1044949476048404616) (lf 893035)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 1744981) (lf 2097384)) (node (node (lf 88520954912905) (lf 105565599039546) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407757334) (lf 6241869909) (lf 3326223)) (node (lf 106113677910169) (lf 105015911309487) (lf 7181492323) (lf 3244369))) (node (node (node (lf 112711552868493) (lf 12080021511) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663461) (lf 1925315) (lf 1957999)) (node (node (lf 117110136316053) (lf 11274838056) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 1761367) (lf 16846250171)) (node (node (lf 981886983952621714) (lf 117660629778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953443865) (lf 995415378645057692) (lf 3359011)) (node (lf 2617548835) (lf 141300197744817) (lf 13134568224772871192612) (lf 3277151)))) (node (node (node (node (lf 1409359877) (lf 3506535) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 11953868503918561476612) (lf 1044962122311188646)) (node (node (lf 5435957257) (lf 15301640199) (lf 5435957257) (lf 5435957257)) (lf 10994520702001000833058) (lf 778319) (lf 1657385143260479568)) (node (node (lf 100615985504407) (lf 123156845821996) (lf 100615985504407) (lf 100615985504407)) (lf 797232803100295312) (lf 15101272279) (lf 1153061709118423230)) (node (node (lf 6375596055) (lf 14227767375) (lf 6375596055) (lf 6375596055)) (lf 532525) (lf 1843297) (lf 3424567))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 8412526040113757855906) (lf 15503909063) (lf 15638241449)) (node (node (lf 10134659219) (lf 13892780056) (lf 10134659219) (lf 10134659219)) (lf 95119232770189) (lf 5839167571) (lf 2056419)) (node (node (lf 18143619768329) (lf 139650057355316) (lf 18143619768329) (lf 18143619768329)) (lf 1482916) (lf 14967087323) (lf 3514795)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 141302345474257) (lf 3195205))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (lf 100617059377319) (lf 647245) (lf 7315693645)) (node (node (lf 46732801122309) (lf 13892812828) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 12544200349672429731908) (lf 17181769944)) (node (node (lf 972861642219094152) (lf 13893058618) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282282134) (lf 6510321741) (lf 3178773)) (node (lf 123705863938201) (lf 140200551866527) (lf 15369789603) (lf 3424597))) (node (node (node (lf 647199) (lf 12482723847) (lf 647199) (lf 647199)) (lf 26940786663433) (lf 5436448837) (lf 8523735143)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 4362477615) (lf 103367511432038939215052822) (lf 208915397443676)) (node (node (lf 121506840682651) (lf 139650862661696) (lf 121506840682651) (lf 121506840682651)) (lf 138001528610971) (lf 69825498701915) (lf 3424553)) (node (lf 11476967587) (lf 140750441922736) (lf 1044961022799544484) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 565315) (lf 61029808136231)) (node (node (lf 1433745) (lf 1105987) (lf 1433745) (lf 1433745)) (lf 89464347826474012186542088) (lf 14027432133) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 4362477609) (lf 972895731106496662) (lf 14093884496544902529086)) (node (node (lf 720662262378037388) (lf 14228676692) (lf 720662262378037388) (lf 720662262378037388)) (lf 137451504222362) (lf 69825364418591) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 15369674949) (lf 57731273498665)) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 1958095) (lf 1007735)) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 15101272277) (lf 17248821441)) (node (node (lf 14966595743) (lf 15034081376) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 53332689952801) (lf 3244351))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 14564253833) (lf 15906726115)) (node (node (lf 14161240211) (lf 126454038577176) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 14430150867) (lf 8523800663)) (node (node (lf 84628054144109948558278664) (lf 13893025846) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638441930775) (lf 14967070875) (lf 3227913)) (node (node (lf 53328528744465) (lf 125359358771296) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 9445746397716005191840) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 10201653272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 1695949) (lf 7315693613)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 117112149942421) (lf 1007675)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813337) (lf 121510733455517) (lf 3424537)) (node (lf 123705863905425) (lf 9371806279240076607646) (lf 1876069) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 1614019) (lf 108203214782563847118569510)) (node (node (lf 1433759) (lf 1695879) (lf 1433759) (lf 1433759)) (lf 128104447402149) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 53332287348821) (lf 141304358985919)) (node (node (lf 990879889489035404) (lf 15033983072) (lf 990879889489035404) (lf 990879889489035404)) (lf 532539) (lf 140202833862871) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 117111747289221) (lf 15638257893)) (node (node (lf 11879587985) (lf 98966247473176) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 12396644407632502292496) (lf 1007715)) (node (node (lf 7896026202252887867526) (lf 12080242740) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 14564368537) (lf 3195139)) (node (node (lf 12819095703) (lf 15436734566) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 12986944728738600517712) (lf 3408193))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 15638077577) (lf 9224444023324234498218)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 1062944631225090188) (lf 14430134419) (lf 7986667575)) (node (node (lf 84628054252200188107194376) (lf 125356540198966) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855654) (lf 53332555817045) (lf 3211535)) (node (node (lf 88521357631641) (lf 139653278580836) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 6913040483) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 11275395112) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707362447494) (lf 1794255) (lf 130307833233580)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 972894631594852500) (lf 17114816747)) (node (node (lf 102814874558611) (lf 12885549120) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542185) (lf 1008927827197329612) (lf 3277083)) (node (lf 8265006124671624773776) (lf 4362592289) (lf 13134568226422340206660) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 1613893) (lf 128108608413863)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 1044928033423917192) (lf 1695823) (lf 7449976881)) (node (node (lf 84023517546408279781031942) (lf 13892943916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 14564384981) (lf 140204578824415)) (node (node (lf 6375612447) (lf 15436636262) (lf 6375612447) (lf 6375612447)) (lf 483357) (lf 8265145767599913156766) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1630279) (lf 15638257833)) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 15101206673) (lf 811059)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 3825639445) (lf 1777817) (lf 3350935)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 141302345490653) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 92918464454789) (lf 92918464454789)) (lf 96218610196643) (lf 1044953874094915720) (lf 7315742821)) (node (node (lf 29138736029701) (lf 10469531676) (lf 29138736029701) (lf 29138736029701)) (lf 4228259887) (lf 46734814781461) (lf 2097368)) (node (node (lf 720660063086346376) (lf 12482797626) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 53332555767885) (lf 3522833)) (node (lf 123708011454623) (lf 105015911309471) (lf 6913024035) (lf 3342673))) (node (node (node (lf 95118293049477) (lf 12080701492) (lf 95118293049477) (lf 95118293049477)) (lf 31338833174565) (lf 1925339) (lf 7449960551)) (node (node (lf 99516339626117) (lf 13087604776) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 103367511432038939215151174) (lf 16846119099)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 1008927826794610844) (lf 3211559)) (node (lf 6644097059) (lf 141300197744801) (lf 13134568226422339960868) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318609451) (lf 909391) (lf 1657385143260479536)) (node (node (lf 118208171548823) (lf 125355869110316) (lf 118208171548823) (lf 118208171548823)) (lf 864788446912512144) (lf 123709622509721) (lf 1153061708313116862)) (node (node (lf 6375858207) (lf 14228774996) (lf 6375858207) (lf 6375858207)) (lf 532509) (lf 53332690051161) (lf 3473719))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 1908905)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 130303739125925) (lf 6107603027) (lf 2056403)) (node (node (lf 31338296188951) (lf 102266795671606) (lf 31338296188951) (lf 31338296188951)) (lf 1482900) (lf 14832853203) (lf 3547567)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 96111964126363120197550110) (lf 141302345441441) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 745551) (lf 7315693613)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468967) (lf 12544200349672429731860) (lf 2056315)) (node (node (lf 972865490711134344) (lf 116560715481146) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465886920854) (lf 6510321693) (lf 3277079)) (node (lf 106113677893777) (lf 140200551833775) (lf 15772475619) (lf 3473749))) (node (node (node (lf 647215) (lf 12483354682) (lf 647215) (lf 647215)) (lf 57727112241161) (lf 6241787981) (lf 7449927727)) (node (node (lf 7822122132367603810436) (lf 117659019165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 26941055115281) (lf 119311441649815) (lf 2089087)) (node (node (lf 86322065875085) (lf 1695811) (lf 86322065875085) (lf 86322065875085)) (lf 138001260044443) (lf 69825498701911) (lf 3457321)) (node (lf 15235063971) (lf 140750441922720) (lf 1062975421309026468) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 581699) (lf 108203214782563847118798918)) (node (node (lf 1695889) (lf 1597575) (lf 1695889) (lf 1695889)) (lf 89464347826477860678582280) (lf 14832771277) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 98967589650476) (lf 30238247673875) (lf 30238247673875)) (lf 3288670225) (lf 999917878962077846) (lf 14093884496544902398014)) (node (node (lf 990879889489084564) (lf 14362001475) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 14295801989) (lf 7047274537)) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 1712209) (lf 974947)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 15101272277) (lf 141304291655872)) (node (node (lf 10671579287) (lf 15301640271) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 53332555800657) (lf 3277119))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 15637995657) (lf 15906726059)) (node (node (lf 945840594210685075) (lf 139648178307096) (lf 945840594210685075) (lf 945840594210685075)) (lf 792728653582860428) (lf 14698586323) (lf 8523800631)) (node (node (lf 84628054252200188107210772) (lf 116560447045686) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307581975) (lf 14698569883) (lf 3178765)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 10469212167) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 1679555) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 121510599237781) (lf 8523833451)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 123709890928797) (lf 3473689)) (node (lf 123708011454617) (lf 1581121) (lf 59930430971941) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 1630403) (lf 131407277777123)) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 792726454291169416) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 48934106603545) (lf 141304358887647)) (node (node (lf 1302559) (lf 15301640259) (lf 1302559) (lf 1302559)) (lf 483381) (lf 140202833862815) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 125907840311429) (lf 15638257893)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 15101206733) (lf 1007699)) (node (node (lf 7896026205551489900678) (lf 13893009460) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557187621) (lf 1843417) (lf 3227907)) (node (node (lf 14966579351) (lf 17046683727) (lf 14966579351) (lf 14966579351)) (lf 69823350956087) (lf 12986944728738600517664) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 1044953874766020804) (lf 1941613)) (node (node (lf 46732801122323) (lf 100066027552796) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693858444) (lf 14698569875) (lf 17248887001)) (node (node (lf 84122774184073) (lf 126456051843126) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730989123407855638) (lf 6510321755) (lf 3244303)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 7181475939) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 11543085063) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 1925327) (lf 130307833036972)) (node (node (lf 117108525703317) (lf 102265856147496) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 120409073885339) (lf 13893107776) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542169) (lf 1008927827197329564) (lf 3326235)) (node (lf 8265006124671624741008) (lf 4362543153) (lf 13134568226422340206628) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 55531042086981) (lf 1071984270166999238)) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957384) (lf 663631) (lf 7449747505)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 14564384981) (lf 1153061709118554334)) (node (node (lf 4228112411) (lf 17046683715) (lf 4228112411) (lf 4228112411)) (lf 532533) (lf 9371954918371161129118) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 12027664488512300269574) (lf 1908965)) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (lf 97318390292621) (lf 1008921229322190992) (lf 679987)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (lf 3557072917) (lf 6376104027) (lf 3449251)) (node (node (lf 18144022470681) (lf 125358553464916) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705583) (lf 141302345474265) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 100616656707747) (lf 1044953874766020744) (lf 59930565189677)) (node (node (lf 46730922074117) (lf 13087506460) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 48933972254741) (lf 1900760)) (node (node (lf 7969714099905612644488) (lf 13087752250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12752183462) (lf 6510321749) (lf 3490067)) (node (lf 88521223381137) (lf 140200551866551) (lf 15504023779) (lf 3375445))) (node (node (node (lf 112711552966797) (lf 12214255623) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 1053962173398220994) (lf 8523735147)) (node (node (lf 117108525670533) (lf 11274936360) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 103367511432038939215151126) (lf 1007725)) (node (node (lf 88521223397525) (lf 125357211287616) (lf 88521223397525) (lf 88521223397525)) (lf 105015911211163) (lf 1826911) (lf 3375401)) (node (lf 87650737709102135901454371) (lf 141300197630113) (lf 1062977070778040516) (lf 3342687)))) (node (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 14295867589) (lf 1071983720075411622)) (node (node (lf 5436088337) (lf 15435874311) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 1712335) (lf 1657385143260282928)) (node (node (lf 118209782161559) (lf 126455380754476) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 1777879) (lf 1148555359906676926)) (node (node (lf 10805829787) (lf 14362001487) (lf 10805829787) (lf 10805829787)) (lf 434221) (lf 53332690051153) (lf 3506487))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 8412526037914533249156) (lf 14564253893) (lf 1925227)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (lf 97318390243469) (lf 5704933395) (lf 1859795)) (node (node (lf 48929945346057) (lf 105565330604086) (lf 48929945346057) (lf 48929945346057)) (lf 12148048020) (lf 16846135515) (lf 3383707)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 141302345375905) (lf 3342661))) (node (node (node (lf 10268844169) (lf 3506559) (lf 10268844169) (lf 10268844169)) (lf 127005875314855) (lf 876623) (lf 893005)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 12544182333624451366932) (lf 1040507)) (node (node (lf 972865490711117960) (lf 117660227125306) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 6241820749) (lf 3326231)) (node (lf 123705863938193) (lf 140200551833759) (lf 15504007331) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 12885426183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339370061861) (lf 7315529805) (lf 8523735087)) (node (node (lf 7822230220957885309074) (lf 123156577386536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3288703017) (lf 122609976533143) (lf 69827243663455)) (node (node (lf 121506572230805) (lf 1597519) (lf 121506572230805) (lf 121506572230805)) (lf 104466155389082) (lf 53332690001951) (lf 3506473)) (node (lf 11476983971) (lf 1153027620231053472) (lf 1062977070777794724) (lf 3473761))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 680003) (lf 108203214782563847118798886)) (node (node (lf 1302663) (lf 1695751) (lf 1302663) (lf 1302663)) (lf 89464347826477860678565896) (lf 15906513101) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 100067101294636) (lf 47830433718291) (lf 47830433718291)) (lf 4362477585) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 990879889489084556) (lf 14362894422) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362559541) (lf 105785658223678075989245982) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 15369543813) (lf 7047258153)) (node (node (lf 11879456905) (lf 92369177608216) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 6510223437) (lf 974931)) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 1777877) (lf 3162371)) (node (node (lf 12819095707) (lf 15302516836) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 53332555735073) (lf 3350935))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 14564237449) (lf 16846282987)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 1062946280693907620) (lf 14295916691) (lf 7986798679)) (node (node (lf 84628054252196339615170568) (lf 117659958689846) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 65425170161703) (lf 9224371956933029675162) (lf 3195149)) (node (node (lf 53330676293649) (lf 139653010145376) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 9887797121271134789636) (lf 10470088732) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8486285992611741450374) (lf 1794253) (lf 130307497500845)) (node (node (lf 117110136283283) (lf 94569274638376) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 990910679573217476) (lf 8523833435)) (node (node (lf 10404369013426501156891) (lf 12885450816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558553) (lf 123709890863261) (lf 3490073)) (node (lf 123708011454609) (lf 4362592313) (lf 57731139018789) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 1728707) (lf 131407277777095)) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 1044931881915957412) (lf 14832738445) (lf 1144045712428351662)) (node (node (lf 47832446984211) (lf 13087637548) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 53332287348761) (lf 141304358887615)) (node (node (lf 2214846487) (lf 15302418532) (lf 2214846487) (lf 2214846487)) (lf 3959791645) (lf 140202699612375) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 125908377182341) (lf 1908967)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (lf 7315267629) (lf 14027432081) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 116560312827956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187605) (lf 15101272217) (lf 3252619)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 69823350956079) (lf 12986944728738332016672) (lf 3473729))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628540203047) (lf 972891882010476680) (lf 7315742821)) (node (node (lf 15944596496389) (lf 102265050841116) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 8043744303020015894674) (lf 17181769944)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 93696104703966975552176150) (lf 53332555816989) (lf 3260687)) (node (lf 123705863954589) (lf 140200686117023) (lf 6778806307) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 11543830572) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 1794243) (lf 130307430383788)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 1008927827197264028) (lf 3244321)) (node (lf 1335331) (lf 11806208975238511067168) (lf 13134550210374361710628) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 55531042021381) (lf 1071984270166999206)) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (lf 1044931881915941000) (lf 647239) (lf 7315529777)) (node (node (lf 118207768879251) (lf 117659287601196) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 119311441764505) (lf 1153061709118554302)) (node (node (lf 4228112407) (lf 17047249022) (lf 4228112407) (lf 4228112407)) (lf 4362444829) (lf 9371950412022486253726) (lf 3408183))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 12027736546106338197510) (lf 15638241449)) (node (node (lf 82814444134824463330082835) (lf 10201194520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304007577771) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 31337759301653) (lf 126455917625396) (lf 31337759301653) (lf 31337759301653)) (lf 11363446580124630417428) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 123709890961569) (lf 3178821))) (node (node (node (lf 10268778629) (lf 3408255) (lf 10268778629) (lf 10268778629)) (lf 127004935774371) (lf 1044953874766004360) (lf 893029)) (node (node (lf 46732801155093) (lf 10469629980) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 51132995510293) (lf 17181769944)) (node (node (lf 972865490711134356) (lf 12482895930) (lf 972865490711134356) (lf 972865490711134356)) (lf 12752183446) (lf 53332555767837) (lf 3522835)) (node (lf 106113677893785) (lf 140200551866543) (lf 15772459235) (lf 3391829))) (node (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (lf 31339370061863) (lf 1679437) (lf 7449960495)) (node (node (lf 117110136348821) (lf 13892911144) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 103367511405016791359471638) (lf 893021)) (node (node (lf 88521223397517) (lf 126456722931776) (lf 88521223397517) (lf 88521223397517)) (lf 138001528610987) (lf 53332690034775) (lf 3408169)) (node (lf 11208532131) (lf 106115624206496) (lf 1062977070778040484) (lf 3375457)))) (node (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 15369609413) (lf 1908841)) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (lf 102816082665643) (lf 1695943) (lf 1657385142991847472)) (node (node (lf 100615985488019) (lf 139649520484396) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 14564384921) (lf 17249067233)) (node (node (lf 10805829783) (lf 14362992726) (lf 10805829783) (lf 10805829783)) (lf 434205) (lf 53332690051105) (lf 3522871))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 8412526040113556504708) (lf 15638077639) (lf 109412288176133265261609002)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 130304007577765) (lf 6107619411) (lf 16779067602)) (node (node (lf 31338296188949) (lf 12214362166) (lf 31338296188949) (lf 31338296188949)) (lf 12148048020) (lf 14832853147) (lf 3178761)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 9445746397716005191888) (lf 3211591))) (node (node (node (lf 11342585993) (lf 3539327) (lf 11342585993) (lf 11342585993)) (lf 127005338427555) (lf 745539) (lf 892973)) (node (node (lf 99516071190675) (lf 123155772080156) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 12544200349672429617172) (lf 1007723)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 6241820701) (lf 3375385)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 15772442787) (lf 3539285))) (node (node (node (lf 1187975) (lf 12886007872) (lf 1187975) (lf 1187975)) (lf 89462576903014139050622984) (lf 6241755205) (lf 69826438324327)) (node (node (lf 7822230218758660702340) (lf 125355600674856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362477613) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 121506840682645) (lf 1695939) (lf 121506840682645) (lf 121506840682645)) (lf 137451705688234) (lf 69825498701855) (lf 3522857)) (node (lf 15235113123) (lf 140750441808032) (lf 1892455) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273e1af83671155 0xeac27a86b50699 0x181a088c1110afa 0xd2a4e8c24f0cf6) (w 0x92c1b286070d66 0x11c6238801493a7 0x73e0ee81cf0121 0xce24eac3750591)) (q (w 0x21043c249d7844e 0x21243c547858e92 0x276e3ca834c93b3 0x15c23c6c7350f19) (w 0x20f43e4457188e6 0x277600084610e5a 0x1eca4efc8490fad 0x20c440547b38e76))) (q (q (w 0x17b44f1c78f13c3 0x4397872c93cb 0x1cac421874a8e5b 0x1eb2397c00100fa) (w 0x7ec2f049e7907e 0x14007823a93d3 0x27b642a879493d7 0x215440849ef8f52)) (q (w 0x1afa4f9c80513e3 0x14ac36949f5899a 0x27e6424884693ef 0x1f724fdc0490161) (w 0x31c19d47398e72 0x74c0f380908fbb 0x27fe0fe826c93fb 0x1d42500c55b0b59)))) (q (q (q (w 0x1f0c3a8c07d0e66 0x281603682cc9407 0x1b2430386b3069d 0x282607b833c940f) (w 0x1443a488410e7d 0x20d435b473f80fa 0x282e39c8790906b 0x1e2c506c8490ec1)) (q (w 0x284626184fe941f 0x1afa3c9c73b0f25 0x20fc3f24a13898a 0x13d450bc859142b) (w 0x176c178868c9433 0x9741aa86190c36 0x1e6641f87989437 0x15d43804a1d90b2))) (q (q (w 0x28862bd85ac943f 0x288e0d280bf024d 0x289640a883f10b1 0x214a513c37107dd) (w 0x28a6402885390aa 0x20523cfc73b0f3d 0x39c19d4815907e 0x28b642988289457)) (q (w 0x20aa517c69b0e02 0x130c2814a3193f2 0x211c42487f89467 0x28d629586d4908f) (w 0x1ec43ffc8010ffd 0x28e631586d0946f 0x149451dc56509d1 0xd640d58128947b))))) (q (q (q (q (w 0x210c3e34a3f86aa 0x290603e84610e96 0x1d7a339c67b0ce6 0x20a23cac79510aa) (w 0x14543694a4390aa 0xd3c4f68774948b 0x292642987f6948f 0x14cc36c4a4b8e02)) (q (w 0x14bc0f2815a949b 0x293e31a86d88a5f 0x25564aa887b0029 0x242404c83f1011) (w 0x52528c88f1336 0x210c3c049839306 0x8ac31c82908f03 0x295631a86d494a7))) (q (q (w 0x295e18882270519 0x56a52cc0df0675 0x142436a4a5b8a66 0x297e2998a5494bb) (w 0x1b52530c4b909b9 0x1cd43fd4a638a66 0x114c24184308e6b 0x1314274448388aa)) (q (w 0x299e31d86d494cb 0xf141c04a698a66 0x29b610f833894d7 0x20ac403c849100d) (w 0x29c6187809094df 0x29ce24e849f08a9 0x24253ac7370f1d 0x29e61718a778342)))) (q (q (q (w 0xd6a53dc801109d 0x24253ec259078e 0x10342294a7f8786 0x2a0e00a8a818816) (w 0x12d2542c3cb0e2d 0x2a1e22a8453083a 0x1b52129c2530519 0x2a2e31d8a898a4e)) (q (w 0x2a361888227052d 0x120a547c8311099 0x10e42814a87950e 0x115420f84b49523) (w 0xd5a549ca7308a6 0x88419c4a9587ba 0x2a662ea85f4952f 0x56254dc2e90121))) (q (q (w 0x282c26e4a9d81da 0x2a762958a9c953f 0x2042550c3bf06ad 0x15542d848119486) (w 0xf341e780909487 0x2a8e4298844879f 0x1b52552c4ad0b8d 0x2aa631d8aa78a5a)) (q (w 0x55629480ed02a9 0xd5a555c63b1499 0xc2c0484aad87aa 0xe0c0d08a9a955f) (w 0x15ec3824a9b8702 0x29fe1e08a7e9563 0x1d7423087330f99 0x1d7615083828e67)))))) (q (q (q (q (q (w 0x242559c58b0e31 0x246255ac3d707b2 0xf441bf4ab78732 0x1f1e3e384609573) (w 0x2ae255dc6790d31 0xf4c1c04ab9853e 0x2ae40488abd82d2 0x2b0632682c8957f)) (q (w 0x212c3ecc83f0fb1 0x75c0ec89729587 0x1aa43578704958b 0x1c243518706958f) (w 0x1c2625c84f48e0f 0xeb433c862513a5 0x1af430c49d38d8a 0x17b2564c4391522))) (q (q (w 0x15ec3834acb8b96 0x1f142304acd8cf2 0xb9404847c58e52 0x191c35f4acf8156) (w 0x2b464f688448c8f 0x13fa569c1190121 0x1d622c4c5890992 0x406d87271082)) (q (w 0x1d66055809081b7 0x208c3d24ad58346 0x1f3c25547a58e9e 0x1ca603e87490e52) (w 0x1f3e05d853f02dd 0x8e611c80070481 0x1f82120c3bf0701 0x6940b747e190aa)))) (q (q (q (w 0x2b5e1bf837d0de6 0x2b66311824b0501 0x2b6e01d803d069d 0x2b76364824b0695) (w 0x1862564c62f1591 0x2b7e2ea84390c5a 0x1d8a570c11d06b1 0x109c2fc4ae393ce)) (q (w 0x2b9e400876695cb 0xb32574c1a502e1 0x83c1434aeb80ea 0x2bbe12a835495db) (w 0x1372578c41f0be9 0x80c19b4af381ae 0x2bde08e835695eb 0x293a57cc5310da5))) (q (q (w 0xe8c1aa4afb8a5a 0x2bfe31b86d095fb 0x1b4a580c5330da5 0x196c2f64b038a3a) (w 0x2fc5744b058b96 0x14440e2814495d3 0x2c262cf8144960f 0x1dda585c11d0a05)) (q (w 0x28343eb4b0d900e 0x1dec4188764961f 0x1f263e484609623 0x16c24f3c9e70ef1) (w 0xe8c1ab4a37946e 0x2c56119833c9627 0x1de258bc22f0671 0x2e419d4779907e))))) (q (q (q (q (w 0x31c26d4b1986b2 0x2c7612e83549637 0x1b4a39bc7370ef5 0x18bc3674b1f8a5a) (w 0x1b2c08689da9643 0x3dc19d473d8e7a 0x2c8e078833a93b7 0x139a592c5cb0c09)) (q (w 0x1d2c03e4b278a4e 0x2ca61b689788e97 0x1da2595c5250da5 0x20fc3b1473b8e76) (w 0x1d9e53d87668ec7 0x1da629287230da5 0x1be4405ca8f1015 0xc243c2807c94f7))) (q (q (w 0xc5418680908f0b 0x2cb631b85f8951f 0xf0c597c16906f9 0x434365834c9663) (w 0x2cd612a8a3e9667 0x1b4a59bc2430509 0x2cee3918b398a32 0x1dea59ec51d0a01)) (q (w 0x1ad426d477b94ea 0x1e2c3eb8a75866e 0x1f5e18e83368f17 0x4143974b3f842a) (w 0x1ab426d4b418212 0x2d162aa84da9687 0x14cc31d806108a5 0x2d263788240968f)))) (q (q (q (w 0x2d2e28084430a0d 0xd641ab82ed14ed 0x2d3618e834e94ef 0x188c56c8b0d0bd9) (w 0x90c1ae4b0d8b96 0x28343c54b4f84fe 0x144406b85550296 0x283639286d28f17)) (q (w 0x25e23e6c7cd08c1 0x1b2c4a74b51872a 0x1b244a74b539382 0x13242ca4b55939a) (w 0x1f925abc5030a0a 0x1f962d687358e6a 0x115a5acc5dd0d7d 0x2d6e299863b00c2))) (q (q (w 0x1eea3a1c83d0e85 0x1c9c00047bb907a 0x7540c547279082 0x1b743824b5d80da) (w 0x2d8642586f896bf 0x8025b1c05f0529 0xa841624b658542 0x19241534b67843a)) (q (w 0x40c2ba850096d3 0x15cc233856c96d7 0x15ce2ea86148adb 0x13da5b6c4730ad5) (w 0x1a942f64b6f8972 0x15c6234857096e3 0x17125b9c11d02b5 0xf740484b758966))))))) (q (q (q (q (q (q (w 0x4641ab43db87b6 0x29c618b8a7096ef 0x2de602280470c35 0x2dee10c820d11fd) (w 0x2425bec4130899 0x11325bfc3c9078e 0x186a5c0c489090a 0x136a5c1c4a3093e)) (q (w 0x19342fe4b858972 0xcdc3bd8280970f 0x2e2621c84fe8ef7 0xffa218c40b0861) (w 0x1b40c14b8b83ce 0x25942bd895c971b 0x14fc1c04b8f92be 0xc7456e453d8a7a))) (q (q (w 0x2e4e246856a9723 0x1be25cac2151235 0x208c3a74b978c9a 0x1e963d2807c8e9f) (w 0xbdc1828823877a 0x2e6e08181569733 0x182a5cec4390a09 0x258a5cfc24b0cf2)) (q (w 0x2041f14ba18cf2 0x8ac2fe43e38106 0x2e5e5cb82c69747 0x233a5d2c3c50e35) (w 0x1c5a5d3c39f071a 0xdfa5d4c6f10c82 0xd4a5d5c6f10546 0x2441a9c043008a)))) (q (q (q (w 0x2ebe08e8504975b 0x123e246848f0591 0x13fa092c12506ad 0xdd41624bb18aea) (w 0x2ed6378837e9767 0x20d25dbc2a106fd 0xc4c048483590aa 0x2eee09183569773)) (q (w 0x253cc0ab14f1 0x1e941dd472b8e56 0x1c0434d819b060a 0xeee381869b05ee) (w 0x1f23d2c6ef0e39 0x43427a474f8e9e 0x10e430a4bbd8972 0x2f062e58606977f))) (q (q (w 0x10c5114bc38cf2 0x1f3e0be87ce9447 0x4aa5b4c2eb16d1 0x114134412b8086) (w 0x10ee206843a84d3 0x165a2c9c4a10b25 0x10442f045978942 0x27a620889e88bc3)) (q (w 0x1a32347c4a30d1d 0x128c344468d8946 0x133e20784ce8d13 0x9b22cac4a10b29) (w 0x114132426d808a 0x1a2e251868a84cb 0x9aa133c04504cd 0xb9c4ff426b808a))))) (q (q (q (q (w 0x4b6021812c93ff 0x4ba093c043024d 0x10c094412f8086 0x12d624e84b48253) (w 0x2b52031c04100c5 0x128c5674ad58942 0x1e961ea87a4959f 0x12aa089c03b0225)) (q (w 0xfc21a44ab892a 0x10de01f8436886b 0x142027c039009d 0x100c20c40518072) (w 0x161624c85848833 0x1a0a2c3c4990b0d 0x100c20d46838936 0x94601e82508837))) (q (q (w 0x2742564c51d1591 0x14345de49d18d92 0x1cfe01c873e977b 0x2e2a241ca810905) (w 0x1b2c0884b8b862a 0x2d0601d8b408223 0x2a1a5ccc3031731 0x19043464a819502)) (q (w 0x1cc40004a878e1e 0x1cc63a6807c8003 0x28203ec74900f9 0x1d5405b40a18ea6) (w 0x2de3ab80b68e93 0x11820fac77103e9 0x1fb429b44618f96 0x14de3f785368e9b)))) (q (q (q (w 0x1ada31fc81f0c7d 0x20e435b4753906e 0x1ade41d86b68eab 0x18fa0fac85503e9) (w 0x20c440b463f90aa 0x1dc6418882e8eaf 0x1d223e5c8010fd1 0x200429b47499002)) (q (w 0x1d36424874c8a6f 0x1d523a9c8490ea5 0x1ed43c14755907e 0x1dfe3da877e8f07) (w 0x2da050c7b50141 0x210403e40b78f6a 0x1d1e421874680fb 0x1caa3dac8430f71))) (q (q (w 0x210c3e3472b9086 0x1f0641e87c08f73 0x11823e3c83d1039 0x1e9c3b644618fe6) (w 0x63d380008edb 0x52208c4110029 0x119400a440b8816 0x103e207801488cb)) (q (w 0x52200c4010029 0x11bc00a440d881a 0x1e9e440801488df 0x523f4c97d0029) (w 0x243c00a47ed92fe 0x1fce47980148fdf 0x52400c9970029 0x235400a4817931e)))))) (q (q (q (q (q (w 0x207e4c98014903b 0x52417c9870029 0x25a400a48319252 0x20e64a08014906f) (w 0x5241dc8b50029 0x4423a40159316 0x2600484748023 0x11d2009c01308e9)) (q (w 0x101421a4475910a 0x10de2028436886b 0x10da21ac4970869 0x222c3f64437892e) (w 0x10ee24f843a8fdb 0x2a1a41ec04513fd 0x220c200483f85e2 0x1036023840c8803))) (q (q (w 0x1fa23d3c0370f4d 0x222c23a47e99112 0x1fbe43787ee88eb 0x20023f9c86b0fe5) (w 0x226c40b48019146 0x2076433881c902f 0x20ba40fc89f103d 0x223c4c1482f9126)) (q (w 0x20c643988309083 0x20e241bc87f106d 0x218c41d483990ee 0x5644b80149077) (w 0x2a02421c6cb1779 0x102c27648499526 0x219e18e834a90ab 0x2382437c31d0699)))) (q (q (q (w 0x4ba440c8c7042a 0x22160ae81530a2e 0x222e29f86f30705 0x22d653f8b2f0121) (w 0x29aa46ac30d062a 0x14c05848f38dde 0x24a6377837e921f 0xf4c1be494187aa)) (q (w 0xc8c396496982d2 0x1bcc120497d8642 0x1bcc2a3497f82da 0x260e4ec87968a8f) (w 0xc544c3c4b30161 0x263e5d580109317 0x264e1508bb50025 0x10bc01986690599))) (q (q (w 0x27fe18883f6932f 0xefc1fb8b77151d 0xc4c1858bac94d7 0x171c38885c09503) (w 0x1a142ed864a8b8f 0x2cbe3288a40950f 0x1aec2744bad85f2 0x2f1603682c4977b)) (q (w 0x2f1e0d280bf025d 0x2f2647a88f10e5d 0x2b22342c6850c29 0x20b25e5c1030486) (w 0x8445864bcd8ef2 0x91c1228b40979f 0x2f4e2bc8a4097a3 0x2f5600980111039))))) (q (q (q (q (w 0x2f5e009801112a9 0x25725ecc439089d 0x2ccc1a5834d1796 0x185435e84fe9797) (w 0x80c19c4bdb8872 0x2f7e2538a4097bb 0xcea5f0c62f0c2d 0x3cc0c54be381c6)) (q (w 0x2f9e35e861497cb 0x18bc5f4c51d0d9d 0x140c3868be697d7 0x146436b4be78a0a) (w 0xd2c50e870297db 0x2fbe36282470cfa 0x4c0088009106d 0x44004883097e3))) (q (q (w 0x12f426d4bf38026 0x2fde025828297eb 0x52c0a2804d1681 0x70c0a54bf986d2) (w 0x15fc5204bfb809a 0x260c19b4bfd8af2 0x2f5e0048bd69307 0x1afa5ffc51d0da9)) (q (w 0x14745274c0183f6 0x210c58484da949f 0x1e443f08ae70e72 0x43425c85110f12) (w 0x1cc43e084369613 0x1b0433c87029807 0x301e31786d4980b 0x1b0c5584c098a3a)))) (q (q (q (w 0x302e33a87b89563 0x1a2a606c6710d35 0x1dc46064c0f85ca 0x1c0450b84f29823) (w 0x305631a86d09827 0x305e06680d913b9 0x1a3260cc6c30e05 0x306e30a861905de)) (q (w 0xcea60ec2330671 0x18d45ff4c1f81e6 0x308e3748c049843 0x3096007800701f5) (w 0x28fa613c43d0be9 0x18ac2fb4c299632 0x155c26d4c2b8baa 0x20da616c51101a2))) (q (q (w 0x29bc34d4c2f81c6 0x30ce0fb82669863 0x30d61ab835905da 0x1d7a61bc8070bd9) (w 0x30ee27a8c398fc2 0x4c00480111071 0x6f446f4c3d9286 0x2e409441bd838a)) (q (w 0xd541ac81ab187f 0x310e10885ec9883 0x17b25f9c92d17e5 0x1e3a622c5cb0c46) (w 0x19c430a4c478eae 0xe40a34c498866 0x1ce45794c4b8076 0x8345ca4c4d8f22)))))))) (q (q (q (q (q (q (q (w 0x2e560048bd4841b 0x26aa5eac4b91859 0x18bc4bb4c4f8c3a 0x2fc64b68bf098a3) (w 0x241c4a58b051299 0x27145ea89be960b 0xfec1e48a8e97ab 0x1ad45794c5387fe)) (q (w 0x20343c98739066e 0x26da579c5ef101e 0x308c62ac9b11812 0x316660489b098af) (w 0xc6a62dca2d0d35 0x185a62ec08b0102 0x17b414085c90486 0x189433c8a2e98bf))) (q (q (w 0x107c31685f4945f 0x19d4327869a98c3 0x12ec2a584da98c7 0x193c2e685ec98cb) (w 0x319e21c861c8c9f 0x31a633c86c10e01 0xfda635c00701fd 0x14b45904c6d8746)) (q (w 0x31c60818b1298df 0x1c0a639c52d180d 0x38c3f94c758746 0x38c54b87f298ef) (w 0xcec47388c7005e 0x8c463b4c798672 0xcfa63bc3390676 0x31f60798c7b8462)))) (q (q (q (w 0x31de4738a9718ed 0x1ee263fc75510b1 0x320632785f3082a 0x320e26e84170e55) (w 0xed4642c67d0e05 0x129c60543b58dd2 0x1c02605c6a10d36 0x1c12643c49b0932)) (q (w 0x106a644c1910326 0x12f426d84dd08fe 0x1f43a587b70e56 0x12ec29a84da80fb) (w 0x101c20184dc9917 0x323e1d18c04991b 0x11fe26d847f09b9 0x324625385530b55))) (q (q (w 0x324e24a84990b5d 0x325620784110d7d 0x11ee23d847909bd 0x325e24a849b0d3d) (w 0x326601d80390291 0x16b22e9c5d30c11 0x8cc4e1454b8a96 0x19dc3e44c9b9232)) (q (w 0x3276395872d0e96 0x327e07180f31075 0x3286140801b0509 0x1a8460584a90e95) (w 0x1340e0814a9817 0x38c07989549947 0x329e10485ec994b 0xc9c1a781350509))))) (q (q (q (q (w 0xedc3a54ca9848a 0xc0c4854cab8772 0xe8c38b4cad85fa 0x32c60818356995f) (w 0x52a659c2430c0d 0x1ee20ddc04d0376 0x19663278c810cb2 0xa1233bc6770d35)) (q (w 0x7c41424c8184a2 0x85c14341f1850e 0x17642084cb58096 0xd2c5e8834c996f) (w 0x81412282809973 0x2bb60258aec9977 0xd5265dccbb0e5a 0x132435f4cbd83ee))) (q (q (w 0x263444c8a40997f 0x24345204cc1934a 0x329a661c91110da 0x126c34c4ca78b9e) (w 0x2b6c43a4cc5892a 0x101c20184d895b7 0x125424c85aa998f 0x1fbc07188c89993)) (q (w 0xce411b8233044a 0x197437c4ccb8676 0x52667c55d199b 0x334646f80e301e6) (w 0x2a3a669c3cb06ad 0x1c0a66ac3f7024a 0xbd434d4cd78cea 0x22544c48a4099b3)))) (q (q (q (w 0x337625d84d899b7 0x249266fc3b30e05 0x185a670c38b071a 0x10d2671c5dd04c2) (w 0x1f243e08a410b06 0x3224084814499cb 0x32ac6428a4099cf 0x173c3964c858f72)) (q (w 0x3cc3f44ce98f92 0xbdc33b47e981c6 0x3cc07188408cef 0x33b6025814699d7) (w 0x33be0c781990b59 0xfec1ff8315079d 0x262e036898a99e3 0x2812679c5cd1885))) (q (q (w 0x16143824cf5862a 0x33de09a834e8b0b 0x33e647180e3103d 0x336a67dc4391375) (w 0x1f6426f4cdb9342 0x28746114cfd9096 0x308e19283b315ba 0x137267fc5111689)) (q (w 0x80c358833f018e 0x1f6440485f30bd6 0x340e31789369a03 0x34161e5872107f5) (w 0x1b0434d82710c0d 0x1ac45a24d078cf2 0xcec10180c70bda 0x8846174d098672)))))) (q (q (q (q (q (w 0x30be19c833b005e 0x212c3ec88091a11 0x1b42684c5550df2 0x4cc2d64d0b8e42) (w 0x1b0c2bd8b4509ea 0x19ca686c5550972 0x1a8434d84a9094e 0x12a40e18a428ce7)) (q (w 0x14345c24d0f8a22 0xda41b8893c970b 0x155467e86f89a23 0x38c19e4cfd8a22) (w 0x345638f8afa9a27 0x20e2530c50d14c1 0x33e268bc8cd01e6 0x1fba67cc8e301e6))) (q (q (w 0x26fa68cc8c917c6 0x346268dc9c51676 0x34761198237044a 0x136c68680d71271) (w 0x213c3f087d90ffe 0x155437c88451096 0x16aa68fc4b90a1a 0x1c8c57d4a4b9496)) (q (w 0x348e3e5879c9a43 0x51a692c635154d 0xbbc1324d27961e 0x34ae30c86151a53) (w 0x1554696c7dd1709 0x34c642587d91a5f 0x1c02621c6631885 0x1f8442984f31892)))) (q (q (q (w 0x15ec3804c498d86 0x8846754d338d86 0x329269ac33b0672 0x34de19c833b0442) (w 0x233a652cca50675 0xe6c49189091a6e 0x1fea69bc3950732 0x341c2f64d398ec6)) (q (w 0x27c44048d078ee2 0x1be4422884b109a 0x25844b186570b96 0x1b7430f86350c5e) (w 0x25944af85551a77 0x1a6269ec7210e46 0x1b04516c701145a 0x210a69fc6dd0cf2))) (q (q (w 0x1f323f2c5110fca 0x350637c86df0dc2 0x108c2fc86bd09d5 0x10643da87409a87) (w 0xc9c194872a8e83 0x42c083872e8f6b 0x195632a8cf29a8b 0xd541ab826315a5)) (q (w 0x33c0a54ad396fe 0x1d5c3cd40cf8096 0x10d26a3c60b19e7 0x4340848d499406) (w 0x274430481450376 0x1f543ef89f10e76 0x16b20ddc24b0d92 0x2b9c3ff814516d6))))) (q (q (q (q (w 0x18141248d489a97 0x8545794d498c0e 0x10d43e087c895e7 0x353e1218afc9a9b) (w 0x1acc3588a9f066d 0x2a7e1b7821515e6 0xfbc30387570f5d 0xd5c1ac83a30486)) (q (w 0x35460fe82a695e7 0x348e5998d231085 0xcda6a9c16b0701 0xb9c6a84d558436) (w 0xbb417787169aa3 0x284628a8a109aaf 0x2344617cc2f1215 0x25441c98ce10722))) (q (q (w 0x1ebe3b887ae9ab3 0x34da6adc339125d 0xe2c4914d378716 0x108c2754d5d872a) (w 0x358629384ea9abf 0x358e111823508e1 0x34ca6b2c5270da5 0x2c440a44d6798b6)) (q (w 0x28746024b11850e 0x35ae31a89609ad3 0x27be56e89ef07dd 0x2c9a6b6c4890bf9) (w 0x6fc0a24b278846 0x35c64e88b409adf 0x19e41a78cf30c0d 0x5126b9c6250496)))) (q (q (q (w 0x255261cc4f51872 0x5126bac0e701f2 0x2a7a6bbc4db161e 0x1ce43ce4a9f81ae) (w 0x35c5848b3e9af3 0x35ee4ef87e29613 0x35f625c84db09e6 0x1e561a78795028d)) (q (w 0x35fe06b833b1245 0xc5c1ff4d81818e 0x140804d8383b6 0x18ec47640fd81fa) (w 0x361619c89228203 0x361e2f68203042a 0x18126c4c6ad1a65 0x71451348119022))) (q (q (w 0x362e5878b06944f 0x1a6a6c6c5271641 0x18c43684d8f8cb6 0x149c421895a9b23) (w 0x18ec55586d7115e 0x365631d86d09b27 0x32e26cbc1f71a55 0x13e26ccc6b50d4e)) (q (w 0x1ab45584d9b8866 0x8546224d9d89ea 0x367e35885f0988b 0x143c59986b509e9) (w 0x2f7a6d1c10d1b43 0x10942734bdf8952 0x369e37387009b4b 0x29026d4c0eb0675))))))) (q (q (q (q (q (q (w 0x130c2734dab8dce 0x36be08e895c9b5b 0x1b0c6d8c4b909e5 0x1474293895d12b6) (w 0x36ae3728daa9b67 0x1c2421b810b1405 0x22bc43c89571b66 0x1b0c293895b0a66)) (q (w 0x2b32085c51d12ba 0x14744ae4a039626 0x36d6293895a9b67 0x1c1a6dbc51d0875) (w 0xd641d181031432 0x6bc0924a1986aa 0x36725abc50516ae 0x1e743cc87cb10b2))) (q (q (w 0x36e624484309b3b 0x6b46ddc0b9024d 0xfe26dec50309fe 0xf2c39081cd151e) (w 0x156c4674d059a0a 0x56c47681d71a76 0x2d5c4b284450c76 0x1b4c59d872112be)) (q (w 0x341a222c52112b2 0x215c42d88070eae 0x2e3c33c86dd0e02 0x195c391872112ca) (w 0x23b44b086d30b96 0x1b1c31d86350a66 0x111630f844512ba 0x2d5e33c86dd0775)))) (q (q (q (w 0x2594683c7210da5 0x214c4168b571b7f 0x25446c388051012 0x14cc30f887912ae) (w 0x195c2e5863b11da 0xd04363863512c2 0xe8c60c895c96af 0x306639183f91672)) (q (w 0x130c28a80f709d1 0x156c4ae895b119e 0x30644af8d330aaa 0xda45844c198a92) (w 0xd3c35786f89613 0x1f543ec89ed1096 0x370e3ee8b449b83 0x43458489231b82))) (q (q (w 0x1b1c2aa83690496 0x13d26e0c4b90cae 0x12e455886c318e2 0x149c4ae8b8f12b6) (w 0x214c3f085090a3a 0x31c64af89650dba 0x1b0c3f08cb109e9 0x1b744298ab10746)) (q (w 0x361c51487009963 0x172c32b86791b8b 0x372653388ec9b8f 0x1b0433c859b1b89) (w 0x23b44b18d3b0b96 0x187c31d862f0cae 0x257461086d512c2 0x25944af86dd0a1e))))) (q (q (q (q (w 0x34dc4a887210e46 0x2d5c6d74dc58a12 0x25443178963088a 0x22bc28486d5088b) (w 0x195c4b04b579b8a 0x2d5e69b8b569b5f 0x2c925e1c6211785 0x2c9631086c10cf2)) (q (w 0x111239ac73509e5 0x16aa222c6d51a6e 0x1112423c6f9108e 0x34dc4a844458a66) (w 0x1b526e5c7231b8b 0x34f45ff4dcd8a32 0x14745334dcf92ba 0x1b5469e88ec9ba3))) (q (q (w 0x34dc4a8851d1ba2 0x20b41dd4d3d92ba 0x361c402880910a6 0x195c2e586790d82) (w 0x18bc4b088ed12c6 0x21e44ab8c211ba2 0x1b5430f86dd0682 0x254439089650a2a)) (q (w 0x256a6e9c95d1a6e 0x186a69ecdd31a7a 0x214c6024dd38c62 0x17b26ebc8451bab) (w 0x35d419d4dd98c42 0x1f2c3ff8d0d12b6 0x34cc42b885d13be 0x95412e89630cf2)))) (q (q (q (w 0x34f422288af16ae 0x259436e872312be 0x30744b04d758e42 0x376e32f86571212) (w 0x2552500c1bf1401 0xaa26eec0e501ea 0x1cc16682c50c8a 0x149c27442a98452)) (q (w 0xaa44aa84c71bbf 0xe7448483111bba 0x1b7437c8549174e 0x258431b8a888553) (w 0xa3a154c2a90cae 0x2d7a6eec6370456 0x36d26f0c6c315fa 0x277c3e587ff1a1a))) (q (q (w 0x2e3c6f0885710ba 0x34dc4a8872112ca 0x13c422288af16ae 0x18ec36a85991a7a) (w 0x25846e389629b6b 0x1b7430f86350c5e 0x37864298b5e9b8f 0x25945c786c31b8d)) (q (w 0x13c469b89510e42 0x36d447685991a7a 0x2d1465887d49b6b 0x25945c7892301ae) (w 0x34dc4a887211852 0x13c44578b5710f6 0x256c25c84450b32 0x32c669e8db51512)))))) (q (q (q (q (q (w 0x36d625c80d71689 0x378e33e86751481 0x256c6e3cdc71511 0x277c3e587ff1a1a) (w 0x2d5c380885710ba 0x1b0c36e8445115e 0x371a6f2cd3d0af6 0x379e69e857b0d86)) (q (w 0x256c2aa84371af9 0x19d43e487c11bce 0x1b0c2bd8de50cf2 0x34f45ab895312ae) (w 0x25943908dc49bcb 0x1c026f2cde51bcf 0x25945c786dd0cf2 0x34dc4a88de98e42))) (q (q (w 0x12e45a287d510a6 0x1b1c2cc84f116ae 0x27e41544deb9a7a 0x1b7433c870110ae) (w 0x35d44b28b8f1246 0x9542cc84f10e42 0x9744b186c704b2 0x256a154cd3d1962)) (q (w 0x258c6f58d759516 0x32c46f288ed04ba 0x258c6388c069963 0x16ac52587f70cf2) (w 0x37964b2859916ae 0x18bc4228c710da9 0x19e434889630df2 0x371c4764c7192ca)))) (q (q (q (w 0x2d144ad8a8b1b8f 0x31c4699885713be 0x1c844b286c31bca 0x15dc370859916ae) (w 0x37142a68d3d097e 0x3796390895098e3 0x379e37c86dd1bcd 0x16c45c781c51bc9)) (q (w 0x379c42787ff0b56 0x2d5c2ac865d094e 0x34f42788445115e 0x2a2c4764b578b32) (w 0x189433d869e9bcb 0xaa61548dc69bcf 0x1b0c2cc84f1171e 0x34dc4a8872112ca))) (q (q (w 0x35fc4ad4dc79a7a 0x22bc65880c71b8e 0x256a5abcb57088a 0x2d5c6388d810552) (w 0x1c844b28b8f0d86 0x22bc2cc8d3712a2 0xaa669e84f1088a 0xaa61548dcb12bd)) (q (w 0xa0214cc2990c7d 0x32ca5abc627042a 0xaa43694c718ce2 0x32ce35586f89963) (w 0x25444848d0512c9 0x34dc5d3839d0dba 0x15543ec884b0df2 0x2574457895f1b6a))))) (q (q (q (q (w 0x195c28e85330a5a 0x32c4284895910f6 0x25841548c149963 0x67c1ab4cb19962) (w 0x35fe0d68a949a7b 0x32c44ad82a91ac9 0x195c10a8aca9963 0x371e1548d949597)) (q (w 0xaa436886571ad5 0x1f6c4f08d869ad7 0x172c19d80c7170a 0x25844b1895d0aaa) (w 0x18bc28e895f12b6 0x35ac29685270c6a 0x371c4768445115e 0x248c368861f0da6))) (q (q (w 0x2902154c2a91962 0x16aa222c57d0aee 0x1c844fb45778e6a 0x32c631586d48e6b) (w 0x35ae1d181b307ed 0x361e0eb80ed02ad 0x1b525d0c6311741 0x80c1474dc78c6e)) (q (w 0x18dc6d74dcb8486 0x37ae38f8af89b5f 0x22ba6f6c7e116dd 0x298c4574def94d2) (w 0x37ce6e8895c9be3 0x248a6fac8531a65 0x1a6c10a82f51832 0x201c41488590bda)))) (q (q (q (w 0x181c40989f1102a 0x92c33c85cb1a76 0x18bc4b089630cae 0x1b146f8861f0c6a) (w 0x23b4154893b0dba 0x22bc2998dbf1bde 0x37be4fc87769b7f 0x2c326dfcdbf1b89)) (q (w 0x19e462d4df1842a 0x1ed41a74df7980a 0x32c06a872a9bf3 0x37f638f86d69bf7) (w 0x28ea62dcc5b0e05 0x28741a84dff81ee 0x13a429c8594943b 0x28445198dbd035a))) (q (q (w 0x16b2700c4c30a2a 0x13da524c7051492 0x1cec42f4e038d6a 0x38160e28ab10292) (w 0x21743cf87cb1b41 0x257c5c78ab110be 0x36fc08686cb09e2 0x1b7437d82a91276)) (q (w 0x92c50e8c049b43 0x37f62968dfc943b 0x16b2703c303144d 0x714704c5110aaa) (w 0x36f42d984e89c17 0x2b745e589629c1b 0x36661b48d989797 0xaa449d83691795))))))))) (q (q (q (q (q (q (q (q (w 0x10e45f34bcb9b7e 0x2dbc6bd8b849c1f 0x92c12284371bf6 0x38461b4810d069e) (w 0x132c09381ab0e31 0x162c27f85050d76 0x2b7408488229c27 0x92c3648369069e)) (q (w 0xce41128ca49c2b 0x1b243918de89c2f 0x18d436c82a91276 0x201c42c8acb12c2) (w 0x4341a787970f32 0x25446df836912ba 0xc7412586c91a6e 0x2b2a36cc2a91276))) (q (q (w 0x287a4f1cb3f13c6 0x40c40a850110b2 0x12dc3588d730c0e 0x37a633c824b0d92) (w 0x2fec66783b717a5 0x2f2c67387010ba2 0x214c41a873b1096 0x1f543ef87d913da)) (q (w 0x1b7433c8de9168a 0x341c4af89650a22 0x35c4f189611a42 0xda443c895312ae) (w 0x1b2469b89511b7e 0x1b64154893b063a 0x172410185f89797 0x204c3c98753066e)))) (q (q (q (w 0x10cc6f4860b1036 0x259470086dd0cf2 0x293c69084230e42 0x4c44f189610c6a) (w 0x34dc4a88dbf06d2 0x24ec18e824b0d92 0x2f2c4ad86d90552 0x385436e86f893c7)) (q (w 0xc1417b89ed1096 0x2b2c6f888051012 0x152421189610cae 0x278c06384e909d6) (w 0x1b645e5895b0986 0xda443c8957063a 0x34dc6df82a91276 0x216466c8c188db3))) (q (q (w 0x181c4f888151052 0x25446ed86791a76 0x24ec12586c91a6e 0x25842e586dd0552) (w 0x341c4b286d50c6a 0x34dc4a886d91246 0x35e41a746d98c4a 0x278e086831d1b6a)) (q (w 0x233c70b8dc112c1 0x12e43cb89df185a 0x14744ae89e31246 0x14b44af852712b6) (w 0x1b2412586d90a12 0xaa449d8dbf06d2 0x2f4e3ee84da9797 0x1c6c30f8671140d))))) (q (q (q (q (w 0x15d45c787211a16 0x1f543f089f109ea 0x2f2c1a883a317a6 0x155408689e31246) (w 0x257c4ad895d0972 0x142429685270a3a 0xda4364824b0db2 0x25446df82a91276)) (q (w 0x18bc68546d99a6e 0x1f543f084f5171e 0x1b644b1855517a6 0xc7449186b50d52) (w 0x4342788d3712a2 0x257c28782a91276 0x1f740a349e39b7e 0x258c3908d8c9797))) (q (q (w 0x2f4e69b89510db2 0x12c02687b51955 0x36843f5873b1796 0x2f4c4b28b8f09ea) (w 0x257c28789e312b6 0xda443c895312ae 0xc7449186b50d52 0x24ec6df810d09e2)) (q (w 0x1b644b18c730552 0x25746e78bea93c7 0x254436c896313c6 0x10e47004bcb9a6e) (w 0x36fc0988bcb12b6 0x257459d8beb0e42 0x254436c896313c6 0x258a4f1c2a91a6e)))) (q (q (q (w 0x2f2e4ae86d91812 0x51a5e9c1ad024d 0x15642d5427584ea 0x12fc33a8de317be) (w 0x52427a8d330386 0x2b9c3e587ff10b2 0x1b74287879d0f32 0x91c122872e9833)) (q (w 0x1f2c026810a8e5f 0x254c4ab879d1832 0x142408686cb10f2 0x257c2788b8f0daa) (w 0x25946d083b9076e 0x1b443918bcb1a16 0xda469b89510db2 0x42e154893b1b7e))) (q (q (w 0x149c4ad85551c21 0x142436589e312a6 0x32ac085895f0daa 0x21e44ab87310f82) (w 0x25946d083b9076e 0x1b443918bcb1a16 0x36fc1b48d3712a2 0x1f92085c2a91276)) (q (w 0x149c0e1895b0aaa 0x1c8c5c7895f0216 0x254436a86d11a16 0x36fc5e584f11a6e) (w 0x258c31782a91276 0x1c846c9410b8db2 0xee40cd895112ca 0x27b43f08b330756)))))) (q (q (q (q (q (w 0x24ec6df810b11da 0x142436946d98552 0x25444b281490e42 0x4241d583b90322) (w 0x278e154893b1b7e 0x2d7a5e5c7230dad 0x1b5c38f89650b06 0x1424287895f0c76)) (q (w 0x2164365810b11da 0x1d7c4f18b330f32 0xaa449d8dbf0db2 0x256c25b8a3c9833) (w 0x257c4678d2309ea 0x31c0dc81b50326 0x1f2c60c81470292 0x1d7c4f18b330f3a))) (q (q (w 0x1b2c6df81090db2 0xffa0dac2a91276 0x6cc0db89510e46 0x1c7c36946d99b7e) (w 0x13d42c1896513c7 0x1b640a4875f0fc2 0x1ad43658dbf0212 0x1b66154893b036a)) (q (w 0x6e42be8c3b0291 0x257c29686d8947b 0x1b2c6df8109147a 0xaa449d81b50d6a) (w 0x6d42868d74836b 0x6d608588ed1b7e 0x372236cc10b1bc9 0x6d46d94a3d8216)))) (q (q (q (w 0x2eb20dac2f5147a 0x40251ec3070cba 0x18ec5e541018216 0x1b6636c895a975b) (w 0x306639181df07fd 0x33fc2af895f119e 0x1f7425c8dbf170a 0x24ec086850d1a4e)) (q (w 0x1f7417a8dbf0552 0x37cc36c8d3712a2 0x257261dc10b11da 0x1b143ca810d1842) (w 0x3774685824312ca 0x34dc4a882f50c6e 0x24ec18e810b11da 0x36fc36c80d70552))) (q (q (w 0x30ec491839d1212 0x31d663a83f68f2b 0x352c68781b31bc6 0x211442788530ffe) (w 0x1c844b286570df2 0x105428e863b0dae 0x257425b86a70d5a 0x36d467f8c6509be)) (q (w 0x21e44a989570aaa 0x36fc06b810b11da 0x1b744fc8b9699b3 0x25943b0820305d2) (w 0xf3c0a5878b0122 0xffc6c181b3039a 0x35c4ac887b07f2 0x15541ce89091b7e))))) (q (q (q (q (w 0x248c5d38c1912be 0x23b469b89511876 0x2e5e36c82f50216 0x6d43ca8cd912c1) (w 0x2e9c60c895f0db2 0x34dc4a88c3b1246 0x1a4c63a41b585ea 0x212c0a586f90366)) (q (w 0x1f7c3ec88530e76 0x1b7436281b50faa 0x24ec5cb872112ca 0x15546df80d70552) (w 0x248c5d38c1912be 0xbd469b89511876 0x30644af85110db2 0x254461d8923174e))) (q (q (w 0x36fc17a86d91a6e 0x36fc2888d74836b 0x257a3cac10b11da 0x23b42848795175a) (w 0x36bc6fb4b978216 0x36445e589630c3e 0x1c8c08588ed0a4a 0x4045e54bad8dba)) (q (w 0x277c5c2895d0a32 0x3442af814b0ec2 0xf3c4b28bad12b6 0x233c1d181b303ce) (w 0x1c8c60c83f907fe 0x6d46df895910f6 0x2e8462d4bad972e 0x42c476861f1b5e)))) (q (q (q (w 0xaa449d86c50dba 0x36844ae8be91743 0xa5261dc3a312ca 0x1a9c1a582430202) (w 0x27b44ef8cff0d6a 0x3440a5875f0ec2 0xf3c6c180a5119e 0xffc1d181b31876)) (q (w 0x24ec4ac887b07f2 0x23b40da8dbf0552 0x2eb44af8b970216 0x31d63108df69877) (w 0x23b41d18da11be5 0x336639089650216 0x376c0a587670df1 0x2ff23b3cdbf0fba))) (q (q (w 0x382468782cf0ca2 0x1fec04886f9199e 0x1d8c0e681db13f2 0x35c0a58ba70ec2) (w 0xfdc0d987671246 0x1c844b286dd19b2 0x254c4ab85551876 0x36fc4ac887b10f2)) (q (w 0x35d45d6895f172e 0x1a2a3b3c10b11da 0x1c6438d86eb1b22 0x1c841e783fb15aa) (w 0x256a5cbc317061e 0x1cec545814b01a2 0x1e542ad86f910a2 0x74c0e6895f119e))))))) (q (q (q (q (q (q (w 0xc3c0488dbf0366 0xc44484865f062e 0x25645cb89650dba 0x42c476876710f6) (w 0x51c3ee8922975b 0x21444f6873b10de 0x36fc154893b108a 0xe8c5d086d09877)) (q (w 0x2e5c4b281b507f6 0x23b43b3887b12b2 0x18a25d0cbad0216 0x290c0998cfd082a) (w 0x302c3988bdf0f8e 0x15e433e86751bc6 0x30ec5af8703180a 0x6d443c895312ae))) (q (q (w 0xc5c1878091031a 0x1e54154893b0d8a 0x21343b8884510a6 0x1be442787ff1a1e) (w 0xc44484865f0aaa 0x25645cb89650dba 0x2e84391895f10f6 0x42c47687671b7e)) (q (w 0x1bfc2d1869c8267 0x1c046488de28c53 0x36040a58c650c52 0x1dc43ff8d0f0266) (w 0x213c429873b0fb2 0x2114428884b109a 0x254c4ab85550df2 0x197c0da8dbf10f2)))) (q (q (q (w 0x2440c683111212 0x1b1436e8317061e 0x2e5c4b282a91276 0x23b43b3887b12b2) (w 0x1c8c4af87950216 0x2f2a099c6d91742 0x186c4b141b58a5a 0x19c41a782430c06)) (q (w 0x13e469986b50866 0x27b43f0885309ea 0x18ec0da46298d8a 0x4ce0998dc48db3) (w 0x1d9e261851509d1 0x1b423e3c7211b29 0x20f416241018202 0x24241138a571b22))) (q (q (w 0x233c5d383a11246 0xfe41e78d830146 0x25443908b9707fe 0x256443d89651a6e) (w 0x12408588ed0552 0x43431443cf8266 0xaa449d895d171e 0xf3c36e86fb1b7e)) (q (w 0x36121e7cdd112be 0xa5c1888909073a 0x42c4768d3712a2 0x248c10f8ca48c53) (w 0x23b41d0839d119e 0x35c6ba48798216 0x80c6df8789066e 0x24245468923063a))))) (q (q (q (q (w 0x34dc4a8862910f2 0x4cc024810b11da 0x1e541e782a91276 0x2544080872312be) (w 0x18ec08588ed1a6e 0xce2080c10b11da 0x4041b1892310f2 0x4ce154893b1b7e)) (q (w 0x23b409989d71211 0x4041b189230216 0x406154893b1b7e 0x2b7412586b30c0d) (w 0x26404a85ae8217 0x25c04c86a08267 0x2b7c6948bbe8553 0x73404843cf8baa))) (q (q (w 0x8542f9462983b6 0x21e6105872c8f2b 0x21ee16a82d10c0d 0x16b404f819b0e61) (w 0x56a4a9c2d30b62 0xf3438b49578232 0x1edc20c46878d0e 0x290e24087278e4e)) (q (w 0x24408cc11906b5 0xd6e18b830f16fe 0x16b252bc5cd19d1 0xcda2a7c54f0af2) (w 0xc8e10a83230192 0xc8c19b80210e4d 0x2b7e5a186f8951b 0x325213ac275069d)))) (q (q (q (w 0x4c008800908ea 0x13fc28d8126971f 0x1034417858b0a0e 0x11d40088013081e) (w 0x2eb611283389743 0x802605c6ed197d 0x1d62174c2e905da 0x1ab43804759833a)) (q (w 0x324631886d49877 0x2c6246cc8d91729 0x298c51f4b1984ba 0x2e561ac80430c62) (w 0x1c3c50d4ca584ba 0x2c6465284fb1ba6 0x9745c1835906aa 0x286e31886d51b22))) (q (q (w 0x6ac17880530121 0x17741ac8355192a 0x2e0c6e986190d72 0x2c66020825d0c62) (w 0x176c1aa870f0d19 0x3294323868c994b 0xbc438783590182 0x9746c880c186aa)) (q (w 0x8fc1718bb88c8f 0x110c2ea8293052a 0x6ac3238dd30c2e 0x2c007835906aa) (w 0x1b5412e8b83000a 0x28fa323ca1b0c62 0x9743188b790a66 0x30243238b949437)))))) (q (q (q (q (q (w 0xc4c11f464784ba 0xa4c14a8005001e 0xd6427d8443147e 0x29c149423f808e) (w 0x157c5c24293851e 0x185c41f8c2689f7 0x10c25cac5d50c32 0xd8449e4bb9804e)) (q (w 0xd7c4754c2786d6 0x22c21afcc2711de 0x229a652c36b06de 0x329665288ef06da) (w 0x1c0265fc26106b1 0x188433c8abb0b42 0x21343b8884510a6 0x166c2d28a2c99b3))) (q (q (w 0x3b429484ee99cf 0x185c220861c8a53 0x349e0d2812899d3 0x18fe5ef86950c7d) (w 0x18ec694c05f052d 0x18ec03082969a77 0x35e62848a669aeb 0x25126c0c9cf1241)) (q (w 0x25242888d839516 0x1424456893d1796 0x364e08f83569b0b 0x127424f8bb90899) (w 0x2f2c25a4bb988c6 0x24941b188b09b43 0x22fc28588bc9b5f 0x14344dd4db39176)))) (q (q (q (w 0x143c4d84dbf8a22 0x36ce6d98dbf1366 0x22c46e0c50d12e1 0x14246d98bcb12de) (w 0x172c31086069797 0x21646c484f49b8b 0x371440c88150f96 0x37126c4c57b0cf2)) (q (w 0x372633c884513e2 0x155468f8d310df1 0x251c4a489450dba 0x128c25087149a63) (w 0x364e6c980909b9f 0x95412c83db1062 0xf6e022836d1b02 0xf6c54a811f106d))) (q (q (w 0xdb46c043db84aa 0x2a546d7893c952b 0x1141ed8090952b 0x25b21edca9504b2) (w 0xce41ed892d06da 0x1641478d3b0e42 0xf6e31d82f5052e 0x24e26c0c52d0e49)) (q (w 0x25e41b68ddb8672 0x2dfc6c988009bcb 0xd8c4a7825504b2 0x26bc6f283391272) (w 0x11469d8d9507b6 0xbd414b8059051e 0x2dfc6c943db8c76 0x149c6da899a9b27))))) (q (q (q (q (w 0x34cc42b86d513be 0x19e436e8123133e 0x37a61c681009bcb 0x37941ab8df1877e) (w 0x364c4d189ab125a 0x11431d825904ba 0xd8c4a14d938e46 0x1a4c6fa4de5925a)) (q (w 0x1bec6da8d1f0faa 0x4845484df38dba 0x132c022826d0122 0x1be43608dc88243) (w 0x96c32b894d1beb 0x147461081211296 0x25242aa8df3128e 0x1b741218363128a))) (q (q (w 0x372437c4e019bca 0x24d412d8657126e 0x90c28e8c210242 0x48649086c50dba) (w 0x1a4c12dc6971495 0x484498857b1a3e 0x24cc49085550d8a 0x364c6f28e01125e)) (q (w 0x1b7439186fb1516 0x20bc28e844c8243 0x102c2328df3096a 0x20c42068841002a) (w 0x164022863b0242 0x24c2090c7231516 0x25226e4c94706c6 0x37961b189451be6)))) (q (q (q (w 0x347c2bd867904b5 0x24bc49989370aaa 0x37446e486c31bca 0x1bec545825504ae) (w 0x195c68f425b8dba 0x24cc49889351bcb 0x96c0904e01925e 0xbd414b828f1a76)) (q (w 0x267a090c7230c76 0x96e4d1899b1be6 0x48631d81210da1 0x1bec698865f120d) (w 0x35e419c81209a63 0xdb4498412187b6 0x18ec39286d09c23 0x384670889709c2b))) (q (q (w 0x385631d8aa71c29 0x360636a8d810da1 0x360270ac6fb1c29 0x18ec09083db0df6) (w 0x15ec2ad8a488243 0xf6e36189b311b6 0x215c09f89df1709 0x15ec2aa8ab11492)) (q (w 0x24e270bc6c30dba 0x2a2c45d4b299652 0x386e6e888bc9c33 0x37d270ec6c11785) (w 0x22c26fac6570dba 0x16aa70fc12107da 0x27e43ff86f90d2e 0x211a710c85710ba)))))))) (q (q (q (q (q (q (q (w 0x388469986950d26 0x1b742bd85550d27 0x387c39088c50d2b 0x149c29688bb117e) (w 0x35e46e888bd14ce 0x15ec34941218242 0x273c45646938dba 0x18ec09086d09af3)) (q (w 0xcce1998b448243 0x214c38483431561 0x387e361857b0fc2 0x147445f86951179) (w 0x18ec36a85090a5a 0x3762710ca8b1176 0x15fc3824dd98b96 0x1b14655874b1c47))) (q (q (w 0x389e32b8dd89c4b 0x18ec1f68d0b1161 0x245a710ce21118a 0x1b7470f86f9055e) (w 0x1f6442587d50aaa 0x236c1d08914855f 0x38ae1df83f89c53 0xa52716c36d12dd)) (q (w 0x2522717c041008a 0x24ba718c93306c6 0x2392719c94506c6 0x247c40083a101c6) (w 0x38d41578d309c6b 0x1c8419d80c719fe 0x2342157c4b909a2 0x242c1d0833b01c6)))) (q (q (q (w 0xabc1f68e37906e 0x38e61d08cd0855f 0xabe15789190676 0xcec07183a111b9) (w 0x87c157882f122e 0x14b428e8227045a 0x4846ca8e210a12 0x102a157c63b0daa)) (q (w 0x38ee27484e701ce 0x149c4208be31c51 0x8b410f863b0daa 0xabc0908e3d844e) (w 0x113402f8da0855f 0x18a26d0c63b08a6 0x253a71fc3f705e6 0x3722720c93906c6))) (q (q (w 0x149c28e8e330d2a 0x1c8c7188a670a12 0x365454a87211c82 0x24c2157ce21055e) (w 0x15543498e439ba2 0x249439189330a22 0x3602722ca8b125e 0x18ec37d8e4507ca)) (q (w 0x1c841f689249c8b 0x3842722ce451272 0x35ec3844e119ba2 0x14442bd8db51af7) (w 0x186c0608b189c8f 0x1b5412e82950886 0x216450140c18c76 0x37146c488150206))))) (q (q (q (q (w 0x247a221c6790d86 0x272c1158b19873a 0x80c3ed89e11c4e 0x389c4058ade9c93) (w 0x270461089cb0cae 0x35c1018e491b6a 0x2732724c5550a22 0x26e44e38e490182)) (q (w 0x392639187211516 0x8a4725c39d1239 0x9744df8123103e 0xefc1aa835703ee) (w 0x14446f9838d0202 0x2a2c06089b69be7 0x37cc06089c49c9b 0xbd472487231c9a))) (q (q (w 0x393e31483f69be7 0x393c728c39f11bd 0x268c6f8835504b2 0x2382729c63b1c5e) (w 0x391c6fa88dd1842 0x395636088db0aaa 0x29cc284851d04b5 0x40c1cf8e551c9e)) (q (w 0xd5c121828904b2 0x2a2c31d8e2f06aa 0x96e6f882f51ca6 0xa264da8c211361) (w 0x1c8c724825b1be5 0x2b7a12dce4505ea 0x203440487391096 0x242a6f9c6571c4e)))) (q (q (q (w 0x25d41158e49873a 0xd5412e89771be6 0x15541c6810107aa 0x25e438f89730a22) (w 0x96c4b780d71c2a 0x4841018e4506da 0xabc5458d951c42 0x25d417f891a84b7)) (q (w 0x39163ee8cfe9c2b 0x25bc4b88d2f12e5 0x389c406873907da 0x25dc17f891c87db) (w 0x26fa1f6ce1507da 0x273472689c50d2a 0x37ca697c72105ea 0x334419d4e158fba))) (q (q (w 0x393670a85550abe 0x26e44d984431361 0x37445458d2f1c9a 0x18ec36a852d0a12) (w 0x34be39082f50182 0x270c4da86951379 0x30a41218d2f1396 0x388410183ed0e42)) (q (w 0x8bc10f8a8b1c5e 0x14246e88121044e 0x30431d86d50a5a 0xbd46ca82af04b6) (w 0x25bc17f89148243 0x19e41218a1884b7 0xabe363857b0886 0x122c21842ff8972)))))) (q (q (q (q (q (w 0x1c2409b8b8487db 0x1fdc3fc87e113be 0x37444a341378b5a 0x30a604c873e8d2b) (w 0x223c0718b3519d5 0x143c2aa8136911f 0x2cd62ad88a4826f 0x4fc09d8d7b1689)) (q (w 0x345a09bc4b9026e 0x2f8c19c833b043e 0x8b419f413b919a 0x205c07188e0827f) (w 0x33441cb89189a5f 0xce419d821f044e 0xbc10f8d189af7 0x38864eb833b0672))) (q (q (w 0x26f2729c39b0732 0x3856101822f1c2a 0x4da72acd351229 0x3cc09f4e578af6) (w 0x3964536882e9cb3 0xe8448b4e5b97c6 0x395c72d88dd13ae 0x275c48c4e5d8d8a)) (q (w 0x29b400a4e5f8742 0x237c730cbe31cb2 0x2f2c0da8e5d1cbe 0x18ec7298dd109a2) (w 0x2f2e37d863b1b02 0xf6a714c5271c51 0xf6e46d89b3037e 0x2f2e5e58e3d0671)))) (q (q (q (w 0x36144a48e571b05 0x24f44a386d90d86 0x394c6e8863b1796 0x89c71a833a9797) (w 0x360e19c821f045a 0x23426c2c63b1a16 0x89c71b4e358742 0x234271bc21f045a)) (q (w 0x38dc19c4e3d8726 0x2f2c7298e379b0a 0x395e3618e569797 0x5cc4478e5b19a2) (w 0x223e19c821f0676 0x385c2aa8e15137d 0x271472689c29c2b 0xd5c71483a31c2a))) (q (q (w 0x223c32380fb0172 0x80c10f822d044e 0x374419c833b162e 0x1b5429685091516) (w 0x394c71b863b1796 0x89c1cc88a8911f 0x3856063833e9797 0x342c4588bcb0671)) (q (w 0x34ca5e5c88f0c76 0x216437c85ab0d22 0x15ec36e884b0ff6 0x370a70bc50b0aaa) (w 0x12e42858e170fb2 0x23146e888bd1c32 0x31d25e5c88f1796 0x22fa63ac6dd0cae))))) (q (q (q (q (w 0x223e4478bcb1552 0x22c25e5c4870969 0x36543908dc3872a 0x387a70cc88f1156) (w 0x2a2c45d8db30dba 0x22f470c88c50b32 0x30450188c29c3f 0x18ec3688c21117a)) (q (w 0x387c38488ad0206 0x15ec36187e110a6 0x22ec70c88c5117a 0x16646108a8b1b66) (w 0x280c3ea83329407 0x2a2c45d8db30972 0x22f444788ab0b32 0xe744554a039842))) (q (q (w 0x36bc18888a9111e 0x273e501888f139e 0xd5433c8b951185 0xcca501c6c31432) (w 0x19e4699885713be 0x15ec501825d1186 0x16646d986d515fe 0x1b7461088bd0972)) (q (w 0x38644628a8b1176 0x273c456888f1156 0x1a0438149cf8c76 0x359a340c6c1075e) (w 0xcca501c6210cf2 0x22ec6d987d50972 0x374445e8a8b1c3e 0x223c45688ab0b32)))) (q (q (q (w 0x28c651886f88667 0x2e5632b85550d36 0x374445e8db305fd 0x359e54588bb0b32) (w 0x24250cc6c31431 0xd641aa811f05c6 0x19c450d861b047e 0x36cc2bd84b91432)) (q (w 0x1b4436a80c1117a 0x22e4431863b1ba2 0x97454588bb0b32 0xccc4608d671186) (w 0x223c70c88c5139e 0x30455388be8183 0x90c6e240c18c76 0xe8c414835513e2))) (q (q (w 0x195c3108c750d36 0x393a08fc6c10cf2 0x24641888ddd04b2 0xe7c1ce88df1be2) (w 0xa9a11fc9a3112e 0x24445a81a51692 0x9547278311062e 0xefc1ab835504b2)) (q (w 0x47c11f89c2834b 0x2aa4499836d12e6 0x8fe060888f0242 0x18ec71881b51529) (w 0x27120dac0c1111e 0x18ec11f8aa70c8e 0x110c4db41b5836a 0x380211fc9b1136a))))))) (q (q (q (q (q (q (w 0xcce2cc86fb071a 0x349a221ce2d125d 0x8ac69d40bf817e 0x47c04889bd139f) (w 0x286672b899f137e 0x286411f89cf14a1 0xa9c18883f7033e 0x304090837d1692)) (q (w 0x97402282431516 0x2fc1aa825504b2 0x8fe0da83bf06ae 0x269c0d2839f11c1) (w 0xefc1aa8045126a 0x6941cf88e2939f 0x97402289371356 0x273c08f83bf06aa))) (q (q (w 0x223c090823f1842 0x48631d8a5d0202 0x8fe545838d125d 0x273e1c683911209) (w 0x8a44e74a198622 0x286e31d8059052e 0x1194205851d1b41 0x9546c9882f081a)) (q (w 0x18ec717828f1a76 0x2a2c6e8833284ab 0x395c4e782550456 0x8fc2888a191436) (w 0x6d4060888f0242 0x395c70841219b2a 0x8fe54584430a22 0x17d212ac25d06b1)))) (q (q (q (w 0x48411f43338c9a 0x48644780c1036a 0x24ba11fc5111cad 0x37446e4823f1516) (w 0x3044478121036a 0x2a2c11f8e328887 0x48422183630d2a 0x486060888f036a)) (q (w 0x6d61ab80bf0701 0x1be2090c6dd0241 0x342c720444395a2 0x304447863b152a) (w 0xf546ae46958242 0x286e3778d5c9433 0x2fc34586490709 0xd541ab825d04b2))) (q (q (w 0x286c38e8d5d070b 0x1a542ba84f1111e 0x286442787ff1c16 0x297644786950182) (w 0x1b8c38e83850201 0xc4c50243858db6 0x1bbc4658abf0456 0x34dc1cd8905126a)) (q (w 0x1be4326865f0cae 0x4da553c92d10e6 0x2a9c35183850aea 0x342c4928a1914ba) (w 0x48449c863b09e2 0x2a2c49785110aaa 0x390c44780c10d2a 0x24e46fe8933111e))))) (q (q (q (q (w 0xe16090888f0c76 0xdb41e583d51ab1 0x40437781b49433 0xe1434a8a19071a) (w 0x239250cc51d0182 0xe3408081a5073e 0x2ca44518a5d935e 0x304090888f1432)) (q (w 0x18ec36a8695070a 0x48605c83568183 0xc4c0298229052d 0x1a56115890a870b) (w 0x223e021804506b1 0x1c5c38a81af0b25 0x204640886989433 0xffc1fc83cd0c51))) (q (q (w 0x1bbc1ea8716879b 0x23840798d2e954f 0x2ca64f9860495a3 0x22c25a4c6dd0e01) (w 0x62254aca951af2 0x48c2834d2782d6 0x80c7134d3b8996 0x24d41b0894a9acf)) (q (w 0xdbc4754d7991fe 0xda44744d9386c6 0x18a26d0cd931242 0x36be1fc83fb061e) (w 0x372609880c11b41 0x86610c865b1bb1 0x389a6f8c1310181 0x3012198c8050662)))) (q (q (q (w 0x371412186dd15fa 0x1b0419889f110a6 0x4dc47c43318cf2 0x23ec28485270af6) (w 0x23fc61086350daa 0x4de1b786c10662 0x23e411f8c0911f5 0x4dc480862f1512)) (q (w 0x9dc5ca413786de 0x19e436e85551bea 0x187c31a8d03126a 0x372409b88e90daa) (w 0x29bc71343319be2 0x195c13b82730d36 0x389c13e869a84e7 0x204c4f888071052))) (q (q (w 0x19e432b82731b8a 0x18d468189350d82 0xcc44978a890c3e 0x37c46e4813711d2) (w 0x24bc72b893084e7 0x9cc28485270a3a 0x4de6e48df1026e 0xd52139c0bf06ad)) (q (w 0x28fa13bc25907a2 0x27e437c427d911e 0x15ec2bc8d4c8663 0x141c2208500947f) (w 0x29be1df83548883 0x5ba18bc3171a51 0xe04058849102f2 0xcc01282b30576)))))) (q (q (q (q (q (w 0x15c2002c06b000a 0x12cc2e285bf03ba 0x1eb41f745718d16 0x12e40868d7695fb) (w 0x18fe34b863e9a53 0x26bc00980111001 0x35de097815a9a9b 0x5126e4c08100b6)) (q (w 0x143c6b74ae395c6 0x2f8c4004d6f821a 0x17b40698a429c23 0x201c59f83230bde) (w 0x7bc1a7879713b2 0x265449c823d063a 0xda44e582031142 0xa8c1c14a439206))) (q (q (w 0x387e41a88049c33 0x56a714c77f0501 0x18d44e54e2d8172 0x38ce3cf86b69c5f) (w 0x260c1a74e379666 0x99a4c1c31d01ae 0x1b44c34e4d83fa 0x26bc0048d4c930f)) (q (w 0x1cc0b588009a9b 0x10ea72bc18b030a 0x11c6db443b808e 0x2f5e4ac8bd69b6f) (w 0x2a1a342c5db0d09 0x3ac64f4a878dd6 0x33ae07b8cea993f 0x3562630c5d518c1)))) (q (q (q (w 0x2ee45394d599a6e 0x262e0f3898a9773 0x2cfa651c3711945 0x14446da4b3f86c2) (w 0xf3e31683ce9b6b 0x379a1eec3dd1a79 0xdbc1914de785ee 0x29de4478a768647)) (q (w 0x33c25e4c8691791 0x100c3934e5b8e42 0x2b2e3128aca8e4f 0x260a51fc499147d) (w 0x29cc424498386c6 0x2ff624c8bfc9093 0x27ba609c6c31825 0x1b0451749ef86ca))) (q (q (w 0x351601d8d44945f 0x42a6b9c6c51ae5 0x1b2c6d1410b8d92 0x101e2038d989b47) (w 0x1112397c03d0e5d 0x12545ef44458932 0x366624d8de297bf 0x32a2016c02d132d)) (q (w 0x142c686499786d2 0x254e64989529953 0x32e2686c6c71b11 0x126c64e4cb986d2) (w 0x32ee1b48cba993b 0x9d2672c49919c9 0x325c339427586d2 0x18fe24a863e8ce7))))) (q (q (q (q (w 0x1f2642cc871909 0x321c1dd407d991a 0x6ee1b481ba8777 0x19ae33584690cdd) (w 0x1bbc37586ed17ad 0x28fe2028a3e8cdf 0x3362016c42b0059 0x10146724c978d82)) (q (w 0xbfe28582fe99b3 0x32122b8c0830ae1 0x18940dd4c858d8a 0x33960b685468377) (w 0x92c59f8c470c11 0x203a623c5cb0d92 0x188c6234d898f3e 0x177410e8b64988f))) (q (q (w 0x1c64377810096cb 0x1cb26f1c3a3074a 0x1ea272ec213040e 0xeb44a54de19bc2) (w 0x19c46334e5f9396 0x20243b88b050d36 0x62a582c84b109a 0x2ed2633c1db00d2)) (q (w 0x5b41c04bb58c8a 0xa7c1624e638de6 0x38c11088389ccb 0x39a637883829ccf) (w 0x30f2735c9df14e9 0x2b7a736c5610ace 0x522737c9df13f2 0x1c02738c1c3009a)))) (q (q (q (w 0xb32739c70505ba 0x155426f4e7580e6 0x253460489469cef 0x39ee18c83f69cf3) (w 0x399c48383911275 0x39f619c833b01e6 0xdf2618c6791861 0x18a40ba8e7f8782)) (q (w 0x155458286f89d03 0xdfc582c6db1a62 0x252c483865b09a2 0x13445824d318b32) (w 0x16644a589070cb6 0x37dc564894c960b 0x3a0e35f84cf129e 0x2c141c1816d0dba))) (q (w 0x13444a78d310746 0x189c483865b05fa 0xf144944b059296 0x189c2688e829253) (w 0xe0c1d1816d0dba 0x253c598812706fe 0xd319252 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(2,2787889910604369205882404728529762579614146693),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1008895386771816544),(22,8634035601530407985285),(39,1188963496839159812),(40,1188972292932182020),(49,756688309946753156),(62,3791262811320206461029392480079714459777548292),(80,130869171668525777130979336),(91,130869245464505973024653331),(95,117658147291287),(96,11342643257),(103,693273020434064477219677478917),(109,1703885825068828578298268649308164),(126,954862087519273109),(128,1523770),(133,7261870194180952373618037546737705),(136,6937351636592926365221033232228383),(137,10256777044239291965458),(140,855784545655709849),(143,824228557710204976),(144,104465886781587),(146,118210252169375),(147,819742003801809042),(148,963857191877664914),(149,963870386017198226),(150,963870386419859607),(151,963870386419851410),(153,12986944728738331500553),(155,810717758425079833),(157,819754649325584412),(159,99517144924293),(170,7859033637662579933320),(210,62266800995639601359200390),(218,9224335911641188589720),(221,3802417268969470665824398037209920584091336710),(222,1008892082800304153),(231,8301962670360853979270),(248,89464347826477860678557704),(250,124825206662251983023669283),(262,1026915276597567525),(268,1603338098971156525),(284,1026919682631073957),(287,4685909891720541577241),(288,1126006022265561242),(296,10847144912193109418018),(297,6494042136800291741832),(298,127005875314838),(301,954868685662224433),(306,819750800968704162),(307,1035923583082487970),(308,1035927981128999074),(309,1035927981531660455),(310,1035927981531652258),(313,963874786144116888),(314,421996660355358394052522362193109764456468),(315,102816619552937),(318,963870936712544402),(324,116554944135252),(329,1044928033423917201),(332,562195986370959680856852267883732960378914),(340,1657384043479703561),(343,453124441573706141168128680018),(372,1017918530891579555),(383,55313042184290300435554389),(395,1044941227764777105),(401,11363649242107258019859),(408,229256362557532),(409,1044961022799544429),(425,12752183431),(429,510089633608678640147733094534),(431,864791195288018997),(450,1044930232648343685),(474,1720444884563222575),(477,34897455101275552323140190044093742336648392548358),(486,77380661222661496975368326),(487,8523427204578195865762),(493,37222684139089298748649803336678621209),(494,140200014782623),(497,1144019321196298385),(502,1067478470241067140),(512,89070240825411),(515,6287752498754880331020211216056324),(517,887298196832829572),(518,109412279795844),(519,950348591616016516),(520,1022406185653944452),(524,1459212463857246212),(525,1459221259950268420),(536,1026937276964839556),(538,21878194247),(539,21878325319),(541,15436792007),(544,1049460773398134934),(545,170982246285404),(546,2150175607069896720337866078683142),(560,14942340130748496445506),(562,923326993851793540),(567,986377388634980484),(568,1058434982672908420),(570,128657491853447),(573,12544182333624384331796),(575,12544182333624451440660),(577,70126110225840184721735812),(583,995408229403304106),(597,1513262256791060496),(602,123159329734800),(615,981902380739747986),(637,12544177830021266874388),(660,990909029164490905),(663,1013416029299327112),(667,129661795582611912733114394),(670,121510733267131),(675,8191345281055680061594),(677,106389051217826065685323808),(679,106390158035981287140098077),(694,123160135106716),(696,633897541918352380724380336273),(697,1071984270167023814),(699,2393564522011669832017055712936006),(706,63477735956564657585654001124019519518),(707,12913288357382577635358),(708,1013430327178879174),(713,1008928926708973726),(714,1144037465621479582),(715,1144036915530088606),(739,77077323026176458423263392),(745,108203214755541697383677987),(752,1053968771944571042),(788,7600927848764735201414),(799,4605269957576641661647759859619637851299495942),(803,15503646889),(807,1603340298196131876),(810,13134563722822712401961),(812,7971868418978875625020946746196004),(821,15906668716),(823,140204578537530),(825,61146678563865986124268795509522808838),(827,13577290085840837795881),(832,14093884496543895527471),(833,13503584176538450182190),(834,1148547113166889158),(835,9445881521098727104687),(836,139654017663206),(837,131407344877742),(838,139654017663150),(839,139654017630382),(841,4685909894469522219057),(842,8449473569807235809324),(859,15938536383717355175986),(876,15101075625),(899,1720444884026638398),(900,103367511432038939215175702),(915,25390246427773483714920452),(916,237708971168674583382570696710),(917,14499438098204019703812),(918,14647012050793696116740),(919,1582191373794258791636246970105860),(920,14610172612439680614406),(921,10293760624173689438274),(922,140202028310681),(923,3481897),(924,3514709),(925,3547417),(926,124824800887933254664339481),(927,23575750763100529028571140),(928,1193500085842386948),(929,3252489),(931,3219725),(932,129660319644891343849947155),(933,14462598659850004201478),(934,126035018123768025208995866),(935,14794640053176776130566),(936,15089787958356128956422),(937,15385134061506068627506),(938,15532708014095745040434),(939,3481959),(940,7600855791170697257094),(942,1126002722790989978),(945,3449113),(947,120960709206164),(948,15101239489),(950,3350811),(952,3481969),(956,3449129),(957,2109509264084285687177835008262164),(959,3547433),(960,3219755),(961,3547437),(962,1582186420220897410657437207363590),(965,240186059361304631029470011400),(966,3449141),(969,3547445),(970,107598382910851808959569961),(972,3449143),(975,3547447),(978,1148548761762881719),(979,89070240825351),(983,3023169),(985,3547457),(986,14499438109751106387972),(988,14499618272979467206722),(989,3252549),(992,3252551),(994,14352044320389790793794),(995,17114341545),(996,14610298737421724516418),(997,3514711),(998,15053020595190753755202),(999,121506639339669),(1003,11363446581224343371796),(1004,3449173),(1006,1482773),(1008,3383639),(1010,240188780772717486579109855257),(1012,815240603533221967),(1014,113810326306948),(1015,774708206148550700),(1017,756693807639068712),(1023,3514721),(1024,1144003375592931454),(1027,3416421),(1028,3449189),(1029,3121509),(1032,292187098716354298092433571910),(1034,3449191),(1035,1026909785281298532),(1038,729668911339962396),(1039,1035916984536039526),(1041,2555776748051376657561661292544006),(1047,963859390498111574),(1048,810737003167514676),(1050,15237560108916392214578),(1051,864780198695960640),(1052,819744202422255670),(1053,729666712316706840),(1054,126456052408487),(1055,141303285129407),(1056,954852191243370580),(1057,12617996332616766644249),(1059,36876222431866958167867472),(1060,70125962651879894840049796),(1065,3383679),(1066,544758000333823975430472908932),(1075,93696104730989123407880230),(1079,93696104730989123407880214),(1084,982954919004746136508650536964),(1085,108203214755541699262816303),(1088,8412471988114417819676),(1090,527417468764034219185229938824),(1093,121510733242538),(1095,1499271),(1114,510089633756239082487679156358),(1130,510089633756252594936701231238),(1132,1053962173263609884),(1145,140200686084250),(1159,62870636635070970534658181),(1172,140200686084266),(1184,140200283398314),(1193,8032705742153564118512365650313222),(1194,837758600931737658),(1195,7969817686545936883848),(1204,842273747042033821),(1214,14647012061241271173124),(1215,986394433817075869),(1217,292179540974397115527594188822),(1219,68008571386447543841988744),(1221,8301904123015673815176),(1223,65894058146394448495747219),(1225,65894058146394448495747235),(1227,51513588722093454341485780639481536533),(1255,12081004603),(1256,13208337187768711438383),(1257,108210298408848792945614889),(1258,71333670855769177309012108),(1259,12148121769),(1260,3416373),(1261,14295670941),(1262,2150158270771006118228631549427716),(1263,3416405),(1264,3481957),(1265,17114603736),(1266,11400574283493642354724),(1267,2629929),(1268,1053968771944571045),(1269,1026915284316102803),(1270,3383607),(1271,255035295425001064963810598944),(1272,3383655),(1273,2941285),(1274,137454121869459),(1275,17181614233),(1276,3416445),(1277,7674638256168252833801),(1278,8301962680807086891142),(1279,869299193298362528),(1280,12986944728738331598873),(1281,314473646200945482228935876656),(1282,8707655931444088512657),(1283,7261870194180952373614738944606230),(1284,117110136406173),(1285,2793781),(1286,139653010882752),(1287,2531609),(1288,122060220833990),(1289,137454121869525),(1290,3449175),(1291,3137879),(1292,77380661420844622813020374),(1293,140204578340929),(1294,2576168112700459763793088034971670),(1295,14094316844858177667182),(1296,106390158035981836896362528),(1297,100065961246871),(1298,3137895),(1299,96717644530288697490612249),(1300,3137893),(1301,14295670931),(1302,314473646569911892749279019088),(1303,38387896264763852340985897),(1304,202868083490908),(1305,972895731307823254),(1306,15571001497),(1307,11843246595068828188704),(1308,17181761765),(1309,8302007727800892760212),(1310,269898132273143577895952957446),(1311,4685950429615417294919),(1312,2150158270771006118235229424582662),(1313,1557186095818645447552771392698321809763534971680554426390),(1314,17181630677),(1315,89767095790219430734381078),(1316,2576168112700238546999185020272672),(1317,2576168112700718175857000131002448),(1318,17181769881),(1319,17181745367),(1320,954858789118541908),(1321,8449401514412490408072),(1322,1876184),(1323,2048768509300306193827614299308036),(1324,12147957907),(1325,87971199107208),(1326,76773910812993054015733813),(1327,1876121),(1328,12544177830023884120084),(1329,1900697),(1330,990912329042010260),(1331,1769641),(1332,1384601),(1333,510089633756279616533794332806),(1334,12148088995),(1335,106115422937254),(1336,7600927850414539522182),(1337,127557846032520),(1338,6896781864114308599321605406228500),(1339,927842139358019728),(1340,927846538478362758),(1341,196271013724252),(1342,869295345141883030),(1343,7600927858112328761478),(1344,62266690297157462326059166),(1345,70125667260751747770007684),(1346,9445881521099196866743),(1347,1148547663124029610),(1348,1900757),(1349,1745065),(1350,230482188866354473557479822721971447910989745096957958),(1351,7600927850414807957638),(1352,1040450275608510614),(1353,70126147155359328183124104),(1354,864791196094103609),(1355,12148121763),(1356,1062977070912282820),(1357,75565464626734343094665350),(1358,959353042561581192),(1359,257522056795314166893839196185),(1360,106115422937238),(1361,3137917),(1362,9445746396616225038496),(1363,1153061708312830135),(1364,1843369),(1365,17181253785),(1366,140200283398294),(1367,62266210636771150550663302),(1368,14093884496543493054526),(1369,9445881521098324631742),(1370,9408767324131020636294),(1371,123156845822017),(1372,1126002723462176941),(1373,13577375654783514107984),(1374,1126002723462045853),(1375,619032286222306828269533659270),(1376,792728653582663789),(1377,3121493),(1378,725165861937872960),(1379,1720444882952634419),(1380,127008022773910),(1381,1603338098971156521),(1382,14093884486098132590654),(1383,1076457628526428294),(1384,8412530538214551486492),(1385,69823067010598546839830662),(1386,1004400035360940166),(1387,7010605014608906477714),(1388,732891636823294734149783724068),(1389,11437801045707047976967),(1390,93695551328666912121307177),(1391,114860497135799237289353236),(1392,118209782268057),(1393,97019543903250137147949076),(1394,1044961022799282309),(1395,3514649),(1396,119859250946199),(1397,8707786537483153735837),(1398,732891937394506636878170759173),(1399,104465886945443),(1400,1062977070778040525),(1401,249111618004644633903218833356732125020192),(1402,11363937474133482684436),(1403,118210252169369),(1404,17181712537),(1405,17181745377),(1406,15495557789980421390368),(1407,17181745321),(1408,2097305),(1409,2097367),(1410,104500990208977844564581137642934394011962905802829047670518349849),(1411,693275741587177865995402526740),(1412,250093207596888775321025060889),(1413,7969961829224420925593),(1414,267426182051991750787713015844),(1415,2793753),(1416,17281748935912820717339926705188552712),(1417,12282150975),(1418,125906229502100),(1419,15369412777),(1420,139649520484405),(1421,12544457057050414456914),(1422,127006345191593),(1423,2097377),(1424,17181761752),(1425,14295670937),(1426,1612358492500041798),(1427,125908847075538),(1428,107900983327660189825122374),(1429,17181712597),(1430,1031448572636504228),(1431,2211005499581961129507071178440710),(1432,869297543829512349),(1433,93694961032856553415655449),(1434,702645111263830040),(1435,89466672332408328712167432),(1436,17181712599),(1437,15101255873),(1438,122060220809366),(1439,11363649243207575085076),(1440,1582191373794443236556237485244420),(1441,12544339963460102823956),(1442,12544222867670566584340),(1443,108864805871769),(1444,1720444884563640414),(1445,999917328870326409),(1446,93696104703966975753502742),(1447,6004063715209713412812215819730952),(1448,139650862661685),(1449,1144031965311123575),(1450,1144040761404145783),(1451,89464237146016167670128678),(1452,137454457340067),(1453,114362364010649),(1454,8117346601489669456017),(1455,1720444884563509310),(1456,230905629999196),(1457,1044931881915957393),(1458,8523238030303229690019),(1459,6899875012220888047756),(1460,131403183644834),(1461,972895731105652759),(1462,1058469072567173324),(1463,103367511405016791560798230),(1464,13134617768217465888804),(1465,7969961814378463568008),(1466,9445746397715736297617),(1467,104465886863513),(1468,130857454854279),(1469,1026913077574344741),(1470,1044953874766020677),(1471,7600927858112060326022),(1472,1044956624082018502),(1473,127558852665510),(1474,12544200349122673451028),(1475,1044961020786016365),(1476,1040453574210543826),(1477,1153045212618399889),(1478,6383294111765882896529),(1479,1126028564334493900),(1480,93695551328666912121331753),(1481,1067476271821963476),(1482,36876296250372299023884336),(1483,9408767325229861380230),(1484,311984466277949303550063656966),(1485,972865490711117847),(1486,1040453574210543766),(1487,886403455877005073690317479977),(1488,42373889006630359676255567456345555030),(1489,8707908163811694452905),(1490,9445881514501053358267),(1491,12483526709),(1492,9445881513952169935035),(1493,129205368479917),(1494,15369412771),(1495,8191327264457341984921),(1496,972895731106496607),(1497,57733107761610763644657804),(1498,130307900031163),(1499,1126004372998037667),(1500,1044960472372773071),(1501,118210252169363),(1502,1130524467246309524),(1503,1071984270166999255),(1504,108203214782563847118823462),(1505,13208440778806814089254),(1506,6494033130150792765585),(1507,117659959255191),(1508,415961757322706005379592093700),(1509,130307161989264),(1510,3023145),(1511,267426182051991750787713048617),(1512,1582191373794258791633498526580740),(1513,1004402782663532690),(1514,841868748213791599531883995161),(1515,1053962173263855674),(1516,8523368657784785109128),(1517,8781695141207789469911),(1518,1482789),(1519,262472608100405034160608231430),(1520,130857387704486),(1521,12147990675),(1522,8117382631936224231557),(1523,636378257774015594384877731990),(1524,17181769943),(1525,17181761751),(1526,140753059455191),(1527,314473644503633332973248831529),(1528,1053962173263904832),(1529,1053962173263806516),(1530,12544200349672429223955),(1531,732891937394475107832152924165),(1532,3122224120148755144278218918196238449356472324),(1533,693275741697817789794676277265),(1534,2576128492272046993798200480104454),(1535,1900759),(1536,137453047685283),(1537,30830486412029406969200646),(1538,1720444884832018494),(1539,1892568),(1540,1892567),(1541,140202900938967),(1542,1657456061760471088),(1543,131407344877745),(1544,1914161240520589360),(1545,314473646274691918979631038534),(1546,2097381),(1547,17614096571487847502513096721686503430),(1548,123708011577501),(1549,9371999959316109738182),(1550,15369412781),(1551,12147990661),(1552,1876183),(1553,4685936897923196837929),(1554,954852741670437013),(1555,864791187838902313),(1556,24483625746459314582790148),(1557,129757876101284),(1558,12544222866021097381913),(1559,864790644794064940),(1560,13171547285161903972400),(1561,1035923583082487973),(1562,1035928530884796566),(1563,15385071003414905503780),(1564,19608019702233996458672799008914849812),(1565,14093884494345342271571),(1566,1053962173263822902),(1567,963857191877664917),(1568,963870936712544405),(1569,13134550210374361522217),(1570,13134568225872584024105),(1571,31133566412661804620914708),(1572,68626101373420936270873794360755544146),(1573,10330573028832560971783),(1574,93392766575038129494204441),(1575,8781668106414274691174),(1576,128105990373440),(1577,77378853383189980524052614),(1578,116555078352980),(1579,115460237764688776348024891),(1580,127007820791892),(1581,314473646569911892749278756912),(1582,105564995911839),(1583,3969935579210124275924335878846167041876238372),(1584,129757876101325),(1585,13577375654233758277680),(1586,12544222869320035377172),(1587,8117436673481881297029),(1588,1720444884832018526),(1589,7822230224806176006290),(1590,106114684551231),(1591,17181761761),(1592,108207679151342560238952546),(1593,1892577),(1594,572013784303386672),(1595,815243902067245096),(1596,815243894483910684),(1597,99517413359749),(1598,99517413433477),(1599,14130755464493819117618),(1600,402943173672859391873706630938115130540040),(1601,534980375038277396597455464525082944225286),(1602,519972560624343499848986184128841321152518),(1603,1720444884832141391),(1604,14093884496544901898271),(1605,12544213862120780636180),(1606,1531272257522393108),(1607,1720480069539807335),(1608,15503917225),(1609,1585320401054588960),(1610,1125988977083465860),(1611,943348697831724533325943808089),(1612,10330573028833030774791),(1613,8264956587270854148140),(1614,18444864046566870888793636277804122116),(1615,815240603533221912),(1616,89464347826477860678582277),(1617,84628054292737532555853841),(1618,864783497632882741),(1619,13134568226422339739683),(1620,871613163358842744930745098265),(1621,118479416146543790589607942),(1622,105564659392553),(1623,1153061709118554175),(1624,15504023768),(1625,208914457845852),(1626,732891939054749633958316810245),(1627,1031449119036588164),(1628,421969742677092898114105378711087295365124),(1629,540417582215828345356596821566431277760518),(1630,104465886912675),(1631,127005875265686),(1632,564532698138107373520033136656),(1633,425883413369146834369548369936),(1634,202317388120143),(1635,1531274456747122755),(1636,1585320401323098191),(1637,125906228445212),(1638,208915397312589),(1639,208915397255245),(1640,8264956585624875040796),(1641,140200686051478),(1642,532376483693722668607133188230),(1643,14093884496544902504510),(1644,2576128491667399616552897576304646),(1645,554629177676250378731163729936),(1646,12544200351321898524740),(1647,115457101795695841518247991),(1648,12886376507),(1649,1071984270166646947),(1650,8191345281055680061597),(1651,2576168112700718225402093925802073),(1652,1071983720075567270),(1653,815240603533221972),(1654,693273020434064473370916978693),(1655,12986944727638819987479),(1656,77380661222661496774066310),(1657,2941239),(1658,8707732492637753811089),(1659,6287839147908280022822314355892233),(1660,8486317514509389709340),(1661,1040454672580345942),(1662,36876222431862008754413588),(1663,12544222866021097349140),(1664,1042400220956592903248971210820),(1665,128105185067060),(1666,77076621928286323230351494),(1667,17114529985),(1668,448171170443771055517668671573),(1669,17114661057),(1670,314467903545020866963161006102),(1671,1585320400852819985),(1672,864791187838803993),(1673,99516809453715),(1674,17114636513),(1675,55012803243485373355442204),(1676,6678496062888065990684),(1677,1035934024013185110),(1678,1031423831543480348),(1679,628927946120347834038656606233),(1680,15369773249),(1681,232759024658453856363122933785),(1682,1876193),(1683,8117409651884117090444),(1684,1866199587280140681274062388011028),(1685,70126220951332925597876386),(1686,12544601172238423203865),(1687,68915450169053607925415964),(1688,12555588991179133415675575145658273965466149334985851284095017),(1689,14093884496544365551703),(1690,954862638415978580),(1691,1523777),(1692,2892057),(1693,999917328065290387),(1694,104465886879903),(1695,4685959440663499751504),(1696,123324453612627537605263426),(1697,8560320693277451124884),(1698,1764762774112797123438590556241924),(1699,93998336402091954315771942),(1700,3991994022093162792976291258330381132134219782),(1701,583960435153454624953173952919534204821524),(1702,1144042962843959422),(1703,12281438247),(1704,128654404575399),(1705,1126004372997906579),(1706,93091014604860055328292869),(1707,1153061709118038183),(1708,1573050),(1709,116559239086132),(1710,12483723329),(1711,1031443076219551892),(1712,117112082825364),(1713,8671001134076987064454),(1714,2097365),(1715,195724143550565),(1716,1400689311288713278),(1717,106114683756577),(1718,8707908163813372436644),(1719,693275741660924309344107044884),(1720,3991974965117418967746239495816759563348213764),(1721,314467903434155736791756644374),(1722,96768365985945),(1723,534854781217969167059611959432),(1724,8412535051711058575417),(1725,1008905833675489345),(1726,292182262422707962826025648148),(1727,140202699317407),(1728,17047552192),(1729,139650124816510),(1730,106115020169342),(1731,7969952812676565639318),(1732,2924855),(1733,844304426379994259533095682068),(1734,17181761749),(1735,13577299091390623776813),(1736,17181761705),(1737,819747494983802905),(1738,2097321),(1739,574474002033319326497803395237),(1740,314470320990737138909272211462),(1741,103370499912668569821437974),(1742,6308143859172538758806029157777430),(1743,13134568224771864559652),(1744,819754099502686233),(1745,6937351636593147726148268479406105),(1746,990910679573217413),(1747,14093884494345342271579),(1748,12147990681),(1749,2576170576490284032236265043787782),(1750,990910679707459780),(1751,77378853383193828546289798),(1752,103367511432038939215175750),(1753,1008923978503487577),(1754,12544222867120810532889),(1755,15436816583),(1756,1026942225304035460),(1757,819742003801809045),(1758,65289927305006456155340949),(1759,1008923970248548377),(1760,7896071203610115440665),(1761,105563317248024),(1762,13208400242012121243686),(1763,15369699497),(1764,534854781218009700555769921681),(1765,1044931881914916901),(1766,15571099863),(1767,140754603163855),(1768,1761449),(1769,1071983718196125862),(1770,1860056473280503870),(1771,1715941285204647998),(1772,1603340847884836900),(1773,139648983613492),(1774,1031421083302305958),(1775,120960574963860),(1776,1445725307293909054),(1777,9445881505694423179319),(1778,628927946120316308841265012761),(1779,1657381293090267177),(1780,1523765),(1781,17114603673),(1782,124825944703176459411832854),(1783,3121449),(1784,11341864985),(1785,31133566511759140512366612),(1786,572013784303632422),(1787,38387896264764402700894256),(1788,65304613132084922887887386868919091204),(1789,118780098020886115820675078),(1790,17114661089),(1791,8302007727800892956829),(1792,5152296607693180480832822535684121),(1793,103367511405016790554009622),(1794,172883715090384094704117274286004839301128),(1795,11806353092076256960537),(1796,12986944728738130296857),(1797,12986944728738130567193),(1798,42706013458937791491478316401236033688),(1799,77682892794679637986435222),(1800,9371761230047985303678),(1801,633902377437122862257838407832),(1802,12148047893),(1803,1891581668994244693),(1804,1126029112009662618),(1805,92918933798936),(1806,1612358492500041766),(1807,13171524772660922433586),(1808,99517144072220),(1809,115457101795695840645857311),(1810,65139919988403118505392991128179048454),(1811,195719982784548),(1812,130870057148278909912268836),(1813,1153027620029784240),(1814,7969714099905545527432),(1815,139653614125156),(1816,8264961099116549971993),(1817,11474424317879643684914),(1818,105563585773613),(1819,20273120502715742820949517564985622553),(1820,8264956585624875040813),(1821,544758907139085341769740632196),(1822,105563585773627),(1823,4827723575302964489453575601365126),(1824,9371765743541136334873),(1825,98967388602420),(1826,12544601174987068031001),(1827,314472436869225431585066786838),(1828,105564659515445),(1829,126455380754485),(1830,1035923583283822759),(1831,62266801009146552286158982),(1832,123155772080181),(1833,12148088897),(1834,954862637341638700),(1835,5152276789468475225108085965226110),(1836,99517144998021),(1837,9408767325229592871046),(1838,119988322805682997972582406),(1839,9371972910221762240575),(1840,1008905833675989088),(1841,120409275457693),(1842,6899875013320668119180),(1843,450664884576532611797120745526),(1844,129205167014042),(1845,8458527403595487221965543755251732),(1846,8634089657920478486582),(1847,15385070996816963215380),(1848,693275741697817789794676293649),(1849,14093884496544902397999),(1850,8707655931444088512645),(1851,12544222867670566469652),(1852,100062403936310),(1853,58337681342874771747242128),(1854,837769598397030454),(1855,869297544165146778),(1856,510089633756221063141367390342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461390,get4 s2461390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a0e1bc872307f5 0xdf40c3806f14fd 0x1bcc7368c3d1d06 0x2c144a48d310de2) (w 0x2cc40938e811252 0x252c17e865b1cfa 0x2eb40fd81f7120e 0x23ac73388ad03f2)) (q (w 0x4ec07980eb1a2e 0x2f8c19c82030676 0x1be0b988771286 0x1be03789db1289) (w 0x4ee395877304a1 0x16c42d581c317f9 0x2ff2128c6910cfa 0x2fd22d5c30505ee))) (q (q (w 0x35c26d46918196 0x5b4379875c960b 0x2db62348b6c8ebb 0x34c64bc871f12e5) (w 0x4a2733c71f123d 0x3d42754e6d8102 0x2f1445a4e7d884a 0x22d60fb81fd04be)) (q (w 0x3a0620e856909cd 0x3a0e499839512e5 0x24d2742c6570be5 0xe544554e87872a) (w 0x3a2e46a83e09d13 0x362618e8d8915b9 0x24d44a58b911391 0x27b440485f31af2)))) (q (q (q (w 0x1b7437c88451096 0x17cc5148acc9d1b 0x23f447d88ff1202 0x18844804e8d9d1a) (w 0x18944e44e8f91fe 0x3a34747ce8f0c4e 0x3a2e1718e8a9d1b 0x24d4748c39512e9)) (q (w 0x3a5637886be9d27 0x1d7474080130bbe 0x3a5e33380129d03 0x24274cc2211411) (w 0x9f41e881f7178a 0xa84006800f12d2 0x24c41ca89709d37 0xbc4161864a9d3b))) (q (q (w 0x69c55f83e105d2 0x2ad42ef8e690de2 0x1d4036801314fe 0x3a7e150800d0eba) (w 0x2cca750c1c51d11 0x199474b4ea3863a 0x3a8675083ee9d2f 0x3a9626185151d01)) (q (w 0x23f2753c6dd1561 0xefc3924ea98606 0x24da755c9f71282 0x24d449088e9161a) (w 0xc0c4744ead872a 0x3ab675683951d5f 0x3014758ca291595 0x25d447789770dba))))) (q (q (q (q (w 0x3012759c92512f2 0x14944f14eb58dba 0x88c74b82ca9d6f 0x138c270818a9d73) (w 0x18bc21d844f09c3 0x24405380af1512 0xb141748a7909c7 0xe0c0d38ea5001a)) (q (w 0xa8435d837f1d3e 0x3aee2938e810d7a 0x115c227862f0875 0x29e417184e29d7b) (w 0x185c21d44e38a4e 0x31d4480443f887e 0x3ab275fc8ff1206 0x15942948eb3152a))) (q (q (w 0x29fc55a8bcb157e 0x34fa760c64d0746 0x23ec48189010af6 0x2cfc4a64d3f91fa) (w 0x2aec761c9c9126e 0x1be42a4818b018e 0x216c3c989f90ee2 0x1b74558885f10ae)) (q (w 0x43418e8d729d8b 0x27144a485cb1c62 0x3b144e188bf1266 0xc742e58e1e9c63) (w 0x26f44df8e270d8a 0x1b7471889471262 0x172c0868a429c3f 0x23144e686cb0496)))) (q (q (q (w 0x290e4a789cb1382 0x34fe1018d3f1c3e 0x25d449e8d891595 0x1ebc7504d89924a) (w 0x36241818e830d42 0xe5449b4e1f952a 0x387c762c9771c63 0x3b1e1ca88ee9c3f)) (q (w 0xf1470f8ec991d2 0x13445e381551a7e 0x3aac74d41558746 0x187c760898702aa) (w 0x190421f84530c3a 0x3af425284870026 0x1d7475c8e99096e 0x80c35e8a8b000e))) (q (q (w 0xb243268ebb03ee 0x3a941c181a709c6 0xdfc74f84e1001a 0x149c74082a10d76) (w 0x10fe6c4897682ab 0x387e1d18eab1d5a 0x25d44bb8eb11d4d 0x3aae4b9892512f2)) (q (w 0x3a84758c3951265 0xc0c14387790f5a 0x3a3c1d18e1f1d56 0x3aae0548ec09c3f) (w 0x3a72760c5650b81 0x92c4a54e1f9c3e 0x201c76182831c4e 0x217c42b87930efe)))))) (q (q (q (q (q (w 0x3a9c60289c49d3b 0x3012765c6dd1d3a 0x3b2c4df86dd1d3a 0x62c29480c71486) (w 0x14a6747820309a2 0x26f44df824b1be9 0x16043824e9d928e 0x21143db88530f8a)) (q (w 0x1b7401086f90832 0x11e474e86c31d96 0x18f424a8e8d0806 0x1740098d3f1486) (w 0x14a453f85490ad2 0x12dc2688e1f077e 0x3a3c024864d0746 0x55475585971d82))) (q (q (w 0x80c27182c909c2 0x3a7c75c8a8b1d76 0xa841bf8383034e 0x3a647528e810d76) (w 0x149c00680070eba 0x22ac1b088ac8a53 0xefc53f8da100ba 0x3b0429486d30e4a)) (q (w 0x13840aa8eab0b2e 0x3aec10184e30592 0x69c74f8eb91516 0x1aec150837f0706) (w 0x1d7474c8ea51d02 0x389a294c527001a 0x240c4808ea71452 0x14a447e88fb11fe)))) (q (q (q (w 0x3aac1d185971d82 0x138c16484e102aa 0x3ae45458ebb0406 0xdfc1c181a71d3e) (w 0x149c74086bb0542 0x343ae8e991d4a 0xc7439e880489c3 0x240447588a71c4e)) (q (w 0x14a647488fb11fe 0x3a0c14389e71d41 0x2a5421f8a950606 0x3adc02e8a950a52) (w 0x138455a83c507aa 0x3ae41d18e991d1e 0x3aec1018a8b0eba 0xdfc74f800d1d4a))) (q (q (w 0xa842938e810d76 0x185a0aac1550092 0x13863178d8d107e 0xe546818eaf18e9) (w 0x2a542948a431d26 0x1c940ec8eb31d36 0x3a3c10183a309a2 0xfcc003875d1d72)) (q (w 0xb2427081551512 0x3a941c181a709c6 0x3a7c5458ebb03ee 0x3a0435d837f0d7a) (w 0x3474c82a10a4e 0x14a47568d888e7b 0xe544bb4529952a 0x7542948ec48f6f))))) (q (q (q (q (w 0xfcc39e8ab507aa 0x3ae432682030746 0x55474c8a8b0eba 0x69c27182c909c2) (w 0x7dc74f800d1d4a 0xe0c35e837f1d76 0xa842938e810d76 0x25d20aac5270da6)) (q (w 0x215c18188071c4e 0x138636e8c051bee 0x25e4271c3951271 0x17b2270c4e10a53) (w 0xb24162864d0406 0x2d9c1898aae8e7b 0x95c5b249e7801a 0x1d474f89929487))) (q (q (w 0xe5449e4aaf8eba 0x31c2a4818a96cb 0x27e469fcb3f0df2 0x12944fd4df793b2) (w 0x193410186a1050e 0x2f624fdc2c9058a 0x1afc2678bd98a3a 0x3a06172868c9c3f)) (q (w 0x3a3637886ef0d19 0x2c9463484331761 0xd2a5d8c9f110a6 0x13da749c6b30d4a) (w 0x61a27bc4b9021a 0x1c945804e9b891a 0x189c6188c449d3b 0x24941b289209d3f)))) (q (q (q (w 0x3a045f04c27984e 0x3a2c5db86f11d4b 0x235410e8c5d03f6 0xa840068aaf0592) (w 0x3ace2a48a7a9d57 0x3a0c2b3852d1549 0x185c338870f172a 0x1a0a552c92f0c5e)) (q (w 0x20b41a5869b048e 0x2014404882113da 0x1b8436f85ed0f72 0x2a9435786a30d56) (w 0x4c1d18a7908ee 0x1bec3778a8706fe 0x249c49589211d56 0x5543ae81fb0406))) (q (q (w 0x235461382f50bfe 0xa840068aaf0592 0x91e31386570442 0x259c49e8c17167d) (w 0x1e4c4b7887d12d6 0x1b7c2f6880f072a 0x189c32b86ab0dc2 0x1e4c4258d3e9043)) (q (w 0x2a9632b880f1012 0x305e5ec84cf16b1 0x2bc5528e850826 0xe5418d893d014e) (w 0x3c1bf8a7905c6 0x11dc4108627043a 0x1d7455782c911aa 0xa840aa8203001a))))))) (q (q (q (q (q (q (w 0x1bbc752482183de 0xb240fd84691042 0x91e12382a1155e 0x4c4c98a871d15) (w 0x2abc164800d0eba 0x317412388218542 0x2abc164800d11aa 0x338a123c21d0542)) (q (w 0x201c5b84a878c5e 0x1a6c36e882b18b6 0x192c1d1867116a2 0x189c32b86f11756) (w 0x3a045434aa59282 0x7ec16482f5154a 0x2a1e15089410406 0x316c552c6c31261))) (q (q (w 0x185c30c86710872 0x1b741aa83a30c5e 0x195c3138a871272 0xbd446a82471282) (w 0x2abc11081fb0592 0x3602123c00d0542 0x2d62543ca6f0c5e 0x3c26782f11d1a)) (q (w 0x3602178c75d02aa 0x10e41788bb70dde 0x7ec31786170c32 0x2d6670088aa85e3) (w 0x26744a3876117f1 0x2dc62aa8d1f1cde 0x43459f8a0f0289 0x22fc4dd80d706c2)))) (q (q (q (w 0x270c47e89b31292 0x12c5b84a0f9b66 0x35c68f878b130a 0x201c5468e848f17) (w 0x34cc42f88570f26 0x25144d88627063a 0x1e2c4c0888d1372 0x15543498b948f17)) (q (w 0x231445e88bb0c4e 0x2a341b7878a951b 0x229c68f88fa8f17 0x347c4de4a8d91f2) (w 0x2a343c589b51182 0x1e2e6d98b59141e 0x212c3c987d914e9 0x155428886f910a2))) (q (q (w 0xd743c54a0f81ae 0x1b6c23b8bd9017e 0x2edc4c9837d0ce2 0x18c16783c105e6) (w 0x75c31481db1796 0x24a40f781b303be 0xb241f6864d116a 0x8841018eb902aa)) (q (w 0x23545218aaf058a 0x34003875d0542 0x2a36247856a8f17 0xffc1fb883f17c1) (w 0x235416488b50bba 0x1e2c00682a1155e 0x66429b87cc8f17 0x36c000872f082a))))) (q (q (q (q (w 0x3a4c56d834d016a 0x100c01086a50d62 0x20246628e850e7a 0x212c42787971056) (w 0x5cc09886f91bee 0xb1410182c90c9a 0x60c0af818b0a92 0xc741b08627018e)) (q (w 0x1c140cc872e81b7 0x32e41a688c5016a 0x100c01086a51d26 0x20246628e850e7a) (w 0x212c3cb882b10ae 0xb2432686f91bee 0x62c2a482c50406 0xc741b08627018e))) (q (q (w 0x1744c3402181b6 0x9844a08a8681b7 0x290c76348b58542 0x1e2c17849878f16) (w 0x18bc22b42f183ee 0x12342b58a878a5a 0x2ac05380af0316 0xb843bd831b018e)) (q (w 0xb2c10083ed0486 0xd7c2ee82f1058a 0x24f418e81551486 0x25d44c38627116a) (w 0xa845578eb90f16 0xb1256dc0070eba 0x2b6c17a8b5985e2 0x91a56dc2a1155e)))) (q (q (q (w 0x2abc15082cb03ee 0x2b6e1ca8ada848f 0x261c56d82151d21 0x1d741508aaf1d72) (w 0x3c60b49878f16 0x3ae454b893495b7 0x261c3ae82a1155e 0x6646f083ee96e3)) (q (w 0x37bc6504bcb831e 0x1d442a887b51a82 0x19f45e58d990e96 0xd941818c5b0936) (w 0x33f42c24bf98076 0x20144598853021a 0x1d3c2f580eb0fe2 0x19f4201845f124e))) (q (q (w 0x316c5e58bf90936 0xd2c1a8803b1bb6 0x31c32b83030c4e 0x376a22fc3651d26) (w 0x117e6ad845f0d8a 0x7243b78743009d 0x1d2209cc139031e 0x6dc64e8329097a)) (q (w 0x26e40758551118a 0x63e0638939132a 0x36642848c8d1301 0x15d429a8cdb0b82) (w 0x1b1433e87051912 0xe409c818f18c6 0x1a8434d83ef0b4e 0x216437c82851942)))))) (q (q (q (q (q (w 0x27e439b87710f52 0x1e744f6879913be 0xd9422f87970f36 0x195c181862702e6) (w 0xce44904139818e 0x8040c582430272 0x17740f782bf0156 0x121c0af8b590126)) (q (w 0xdf436d8477091a 0x2041f08bb71326 0x261c45a878b0106 0xa84557815516e2) (w 0xb8418d41398eba 0xbc40afc2c50402 0x177455782a10272 0xd2209cc78b1486))) (q (q (w 0x3a120c7c3510d52 0x7263138217082e 0x1f3c07f85310b8d 0x2b6a15fc007001e) (w 0x29c75c800707da 0xbc41628155015e 0xdfc55a8aaf0eba 0x3409c82a10dde)) (q (w 0x1d744c983a30273 0x25046138eac85e3 0x80c1108e3109c2 0xf9432689930746) (w 0x279c75c82f11d1e 0x1d740098e6902d2 0x38c218dcaaf0542 0x24da1a8c3e509c2)))) (q (q (q (w 0x24e21f0c9c9042a 0xf841ca893518ea 0x250419c835108bf 0xc6c10082e904d6) (w 0x3ae418182f11d1e 0x279c4c983a30bbe 0x2abc1508e6902d2 0xbc63ae80130c9a)) (q (w 0xbd413589411d7d 0xa84162820105d2 0x88476442018746 0x8061f2820104d7) (w 0x63a174c00f1c3d 0x2bc174431b93da 0x884162815f014e 0xbc4100898711d2))) (q (q (w 0x177c75c81550862 0x5a44f389930de2 0x4c55782a11cd2 0x2be1f280070eba) (w 0x27b45c88eb5129d 0x1b7401042e990a6 0xba44a689cd1d86 0x864078793100a)) (q (w 0x8449b8eb51271 0x2712010c80510a6 0x1c1446185ab01b6 0x20ac42b8cb913f6) (w 0x10546fb87970eee 0x1acc35286ab082e 0x26dc4c8889d139a 0x17cc4d4894d126e))))) (q (q (q (q (w 0x24c0108dd90e7a 0x1b746b4402183b6 0x252c4e489cb1722 0x2012010c021126a) (w 0x36e71386dd1baa 0x37d2178c94d129e 0x306412589330aaa 0xd8449789371272)) (q (w 0x29fc0108d7905e2 0x2354494878b077e 0x18f40aa8eb903de 0x5a44f389930746) (w 0x193455782a11cd2 0x86006875d0026 0x25040f7cc271b11 0x24944c3897709c2))) (q (q (w 0xa845578eb90042 0x19343ae89930746 0x8544924021815e 0x80c16288d512ea) (w 0x189c3c5897485e3 0xa845578eb91d1e 0xbc401045358eba 0x279c05785351d72)) (q (w 0x1d740098e6902d2 0x2a5c55782a1001a 0x240410180da8043 0x24a43c582c51206) (w 0x8447f88ef11aa 0x264c1d18eb9015e 0x4c734816913ce 0x2abc150800d0eba)))) (q (q (q (w 0x8044c388e88043 0x177c4c98eb911de 0x2354165822113ce 0x5a455780210592) (w 0x343ae80131cd2 0x22d441040af8542 0x1d740098e6902d2 0x2c3206dc0210542)) (q (w 0x24d449b89210cae 0x10fc2c2c3950a6b 0x36c3478941184e 0xbd446a82e3015e) (w 0xb2432582030442 0x1bc41d180210596 0x3ae400989930bbe 0x343ae82a1155e))) (q (q (w 0x2be613843e8043 0xbd429a83a3072a 0xbd42c240db984e 0x1d741508eb9184e) (w 0x195c74f443f955e 0x25d44bb89790b83 0x36c5db86ef087e 0x2abc75c82f50a6a)) (q (w 0x36e613875d0542 0x1bbc303867912f1 0xe8c4028bb713e2 0x37642e5824b0d92) (w 0x25d44bb893d015e 0x1612057c26f1d1e 0xb2432680af0606 0xa845578eb901b6)))))))) (q (q (q (q (q (q (q (w 0x1a82057cc270eba 0x39bc41483ef0b52 0x206c40989f10f66 0x14cc22784330c12) (w 0x3fc15f8e830aaa 0x2ad40c580a7018e 0xdfc1c183a314f2 0x309c747800f0dde)) (q (w 0x9bc1628c5d0606 0x121c24683ed0c9a 0x172c01082030596 0x1b241258155125e) (w 0xbc474382151242 0x2abc75c80af07c2 0x34003875d0542 0x24e41d68c7481b7))) (q (q (w 0x3a1c10a892101b6 0x2bc17883e10606 0x1d741508aaf1d72 0x144473740af801a) (w 0x2a5c05740db8aaa 0xafe17a8ebe815f 0xeb415f826b0589 0x279c47788eb1206)) (q (w 0x2edc1be86ef02d2 0x1d741508aaf1d72 0x7ec100426b815e 0xa845b382c511de) (w 0xe5419c88e8887f 0x2bc477820103f6 0x2abc3ae82a11d72 0x5a474d420184d6)))) (q (q (q (w 0x80410e89e70596 0x2bc135843f14f2 0x1d741508aaf1d72 0x38fa057c021001a) (w 0x3446a82c503ee 0x3fa100c2a1155e 0x76c058818b00ba 0x884344820114fe)) (q (w 0xb24162848f090e 0x3c05788d51252 0x3400382a1155e 0x2be010846902aa) (w 0x80210ec4e112ed 0xd4410e4201877e 0xbc210ece8f1d92 0xb1417a82bf08be))) (q (q (w 0x195c743426b8406 0x25dc63a8978857f 0xb2417a82bf12ea 0x876135821d0c9a) (w 0x872135c1b307dd 0x3ae43448201152e 0x84234800d0eba 0x2bc4b489e71282)) (q (w 0xb1210ecaaf0542 0x2bc10e83a3197a 0x249215fc2a1155e 0x25d44bb89790b82) (w 0x26d406b88c085e3 0x10fe6188dd886a3 0x24d449b89390cae 0x3b2417a82f1072a))))) (q (q (q (q (w 0x53c75e42f19d1e 0x62c07f8357023a 0x123424380a70156 0x80c165815f07da) (w 0xe8c5db86b9001e 0x11a43448201043a 0x279c01082bf02aa 0x3ae4057894112d2)) (q (w 0xa84003875d155e 0x1d7475c89e705e2 0x11a43448201057e 0x2504557802112d2) (w 0x512010c2a1015e 0x2a5c01040af832e 0x24e20afcb710043 0xe8c1d68bb70dde))) (q (q (w 0x2a5c49089250272 0x22d43c5815f048e 0x23a209cc021130e 0x290c4c38139152e) (w 0x18bc5df41398042 0xca4082834e82bf 0x12842518ba4820b 0xe745d6892c8403)) (q (w 0x91e282899e843b 0xafe24f84a30ae5 0x1c6a05ac0b5069d 0x1e944d742cb8796) (w 0x128c37186dd17ae 0x11ac23684a108c6 0xfb61b08b9085e3 0x1134539842500c5)))) (q (q (q (w 0x127c042849d0a4e 0x8541b0828288bf 0x2e0c2ee826489c3 0x127c04784a30c2a) (w 0x15ce1b08b0c8a6b 0x16160178be30fd9 0x87419d833911b2 0x11ac23684630742)) (q (w 0xce45d68584843b 0xe8449688d90676 0x11ac2368463073a 0x128425182ca8b0b) (w 0x2ac46b585ac8597 0x8c43f645a98af6 0x92c62745c18442 0x1ae424f84a30486))) (q (q (w 0x177e1148e748b8f 0x1cc231ec24b031d 0x18a027c04f0e86 0x2d6a325c44d004e) (w 0x1bbc1ef468f8826 0x1284251871b1b9e 0x17021efc08f011a 0xe6c19c88d917c6)) (q (w 0x1cf6235846d08c6 0x14d21efc3df135d 0x1b4229ac9ab0c5e 0x18bc62f47438c5e) (w 0x18ac15f47499012 0x1d763d7869e857f 0x8043b7c38d12b1 0x1e2e1ca896d135e)))))) (q (q (q (q (q (w 0x2a1a3cecb1f1345 0x2b344d547af8862 0x1e644cd88591b1a 0x15ec18e8b331a46) (w 0x1fc6753899e8f9f 0x3c4cd8d8d04cd 0x2a8408181290e12 0x267c047808d14de)) (q (w 0x1fc442e87cb0ede 0x25b413787cf1286 0x1e2c2bd86c3072a 0x2c7c4d1850f0262) (w 0xbfc4d5476f933e 0x2c0445c47cf934e 0x1b4c28e876f0fe3 0x20860fe82648edf))) (q (q (w 0x1134539842700c5 0x3c3178266916b 0x2341ab83550252 0x9bc09884f1011e) (w 0x25a62e781f4811b 0x1dbc1d1808d0da1 0x1dbe28e899e811b 0x391a046c6d3011a)) (q (w 0x149c4cf899b021a 0x261e4a186c50a3a 0x2344c3852d1345 0x2363f8878b0da6) (w 0x236046836f0fe1 0x18d431787cf1335 0x1e2e36986d10a4e 0x25b41b885331171)))) (q (q (q (w 0x1b4c3c589af0596 0x1be23c5c6d30ede 0xda43f847cf9586 0x1e2e3ce878b1286) (w 0x1e760fb851d04f9 0x26ac17f8635134d 0x149c317899f1336 0x2c7c4d182ff8a3a)) (q (w 0xb2c4d786d30da2 0x210c50a8e168597 0x195c22147f18af6 0xc941a489a70aaa) (w 0x256436d85c70c6a 0x8046e78d0b0746 0x4343f889af0e36 0x149c28e899b133e))) (q (q (w 0x1e2c25084a30da6 0x2c0445c82cb1286 0xd2659582019346 0x15242e581bb1709) (w 0x16fc4d589a70366 0x14b46398afb0b8a 0x221c249849d0942 0x267c28682cb1286)) (q (w 0x266c06882011672 0x6ee58088b90692 0x2f8c18c85c10671 0x8040dd88d91832) (w 0x23c042846d08c6 0x234496826f08d6 0x1e941c58958811b 0x128425182ff135e))))) (q (q (q (q (w 0x2c7c4d1808d12da 0x1f846d141bb8da2 0x80651387a913da 0x15ec1d685331172) (w 0x1e2c0dd894307be 0x267c046896d0606 0x1b4c58f89a31606 0x6ee077833e811b)) (q (w 0x37d44cd855711b1 0x17044d380e701c6 0x118c19c833b183a 0x1c8c4d1846b08da) (w 0x92c0468721135e 0x8746e289a68597 0x197c34d882913e2 0x92c165891305fa))) (q (q (w 0x26bc36286250cf2 0xd0429a808d0e42 0x36cc684421d84de 0x34ec31386571336) (w 0x17044d38a5901ce 0x268c24f84a1183a 0x1c844d786dd0e46 0x250c19d8339011a)) (q (w 0x7dc53742cb843a 0x16141c8823b0202 0xcec01782cb1226 0x8744a1826f0672) (w 0x87439e896c843b 0xb2c1cc89128597 0x1f2210ec21d12da 0x14845d742cb9cba)))) (q (q (q (w 0x236217fc49f0942 0x11ac2368463073e 0x5721a4c21d125a 0x1fb41efc0e900ae) (w 0x269c08f89ab04c2 0xfdc08a82f514aa 0x75c1df8aa114de 0xe541c6896d0202)) (q (w 0x110e1a4821d125a 0x124e39087a51ab1 0x128c2218585935e 0x110e299808d0942) (w 0x23425084a30925 0x2c143ec8e168927 0x26bc293899b0972 0x22e410e892d0926))) (q (q (w 0x25b22dfc5090886 0x268c2e0c723072a 0x24b404685bf0b8f 0x18d445a45bf843a) (w 0x21424e85bf8b7e 0x1cf6221826f093e 0x1cf639e8657134d 0x212c4d5877f0e91)) (q (w 0x1a4c37c8a2f10a2 0x128c313821505e2 0x1cf410e892d06de 0x124c4d7857b0a1e) (w 0x269a249c4431172 0x21424e84930b7e 0x171c221826f093e 0x124e10e892d011a))))))) (q (q (q (q (q (q (w 0x87449685c70119 0x124c2aa899a8b7f 0x1b3422f873d8b7e 0x1d26221808d04de) (w 0x2a4a22fc45f1771 0x21424e86350c96 0x31a2325c599093e 0x201415788530d5a)) (q (w 0x172c2bd84130bde 0x13bc07a8062855f 0x1cf44d582af1d7a 0x117c31382150c5e) (w 0x12743a4864b134e 0x874496826f010a 0x143c24985490692 0x267c22188b90b7e))) (q (q (w 0x23425084a30b0a 0xabe61089a6810b 0xaba221c0850cae 0xbc42218a0f042a) (w 0x127c2508a111336 0x21417f88b906de 0x2342e3821d125a 0x232042c21d125a)) (q (w 0xabe10e892d0b82 0xbc610e83951259 0x141429089871171 0xd3c6998103133e) (w 0x127c25089ed10a6 0x874496831d06c2 0x92c36482af1346 0x19e436e80851286)))) (q (q (q (w 0xbc44b68721135e 0x12452d42ff811a 0x75c1fb82f5050a 0x2144a183610692) (w 0x91a1a4c21d125a 0xd2445c8987021a 0x250c24f84a10206 0x268c10e892d010a)) (q (w 0x25b439089af055e 0x16aa123c3a3011a 0x2f7c55d869f0cba 0x174442c8c690af2) (w 0x91c1a78d730f32 0x25ec44383b70772 0x189415789a3063a 0x19e436e824b0d92))) (q (q (w 0x250c1b08721135e 0x23410e892d010a 0x20a43ba82f112da 0x35a41f6424785fe) (w 0x26bc36e8247055f 0x234178896d0e42 0x2144a1821d125a 0x216042826f0a6a)) (q (w 0x2f0a046c1d707ed 0x2d041a7421d8496 0x19bc1e2871c848f 0x118c5eb84a10946) (w 0x2e0a178c46d08d6 0x21447b825d0c62 0xd263928afe85ff 0x23da221c5331b8d))))) (q (q (q (q (w 0x275c4894085810a 0xe541cc845f925a 0x37440424463810a 0x275c6a8837e88d7) (w 0x26ba249c08508da 0x14846e342f185e2 0x6cc5ef85ae8943 0xc4441a83f7097e)) (q (w 0xdfc49682a7063a 0xecc33a89590926 0x34cc73983a30772 0x213c42987ff16be) (w 0x221c047846d108a 0x17246e9825712f6 0x1b7436a85090d72 0x15ec17f89430d8a))) (q (q (w 0x26bc6c887231346 0x128c24f86151a16 0x214231896d0c62 0x1554293899a811f) (w 0x269c32b808f0df2 0x26bc36e86d5057e 0x364439189a31a16 0x118c4b680850c62)) (q (w 0x26ac31886d50ede 0x1a3c45c408f810a 0x142c2aa8ca909b2 0x277c042849d0972) (w 0x21743ff87cb10ae 0x19e4235899f1a66 0x17aa12bc6dd011e 0x269c32b85cb0c42)))) (q (q (q (w 0x149c22684130846 0x18ec40382571336 0x11ac4cf8d3310ae 0x127c24e86dd0cf2) (w 0x117a047c08f010a 0x25b4178838d0722 0x268a12bc08508c6 0x21412b808f0db2)) (q (w 0x6ea042c46312da 0x43e1408f845a 0x95e3ae83ee8377 0x28d215fc57b1b39) (w 0x18bc54442f18c62 0x26fc3b389b685ff 0x117e2618b268767 0xece06380d70765))) (q (q (w 0x26ec4e1851d1961 0x11ae3178dcc88c7 0x17b2199c4130665 0x6cc0a2446d8c4e) (w 0x127658189be8927 0x2a8224fca0b066d 0x30244b844a38206 0xe5436186c112ee)) (q (w 0x1e4439c8cfe897f 0x26f229ac0d70d4e 0x14d419b82151812 0x35c1b786c30d52) (w 0x195c4f283368a6b 0x1a9435482150c4e 0x26f423589c28b0b 0xdbc36185350b0a)))))) (q (q (q (q (q (w 0x3484231453581ae 0x14d425f86c30bc6 0x1e4c57a85f888c7 0x33fc65887df087a) (w 0x175406b86a70d52 0x313419b44bf8c56 0x30ac2fa82030826 0x12fc60d86150c82)) (q (w 0x175431584630a22 0x1a9c35480d70a6a 0x30aa231c36f0df6 0x316225fc2030c9a) (w 0x1612231c4630d86 0x272229ac0d706de 0x26fc4db85351842 0x118e36186c108c6))) (q (q (w 0x26fa29ac62b1511 0x1b0429a85ab9842 0x1d9a29ac4630d86 0x31c2f685af9d66) (w 0x85431385850cae 0x1a94351897112ea 0x1b0417f89be8b7f 0xbfe60486c308c6)) (q (w 0x195c1d98eb30bd9 0xf844e48e8f0b0a 0xcac35286a305fe 0xdbc13786c30d82) (w 0x32444df42ff8a6a 0x18c45ff43b391f6 0xbfc60483b288c7 0x26fa1d9c6c10d86)))) (q (q (q (w 0xbfc48086c31ba2 0xece36083b30a6b 0x33522e0c7cf19fd 0xefc44782630c52) (w 0x231c47688e714de 0xe7c1c6839d11de 0xbfc36188fb072a 0x29bc08042ff810a)) (q (w 0xe544b8838d0b8f 0x9741d9851d0d86 0xbfe360853505fe 0xecc361851d128d) (w 0x13ba17fc2ff0d8a 0xe5446843b38046 0x10b42fe4535873e 0x10ac277442d846a))) (q (q (w 0x199c216442b81ea 0x192e1ca8e48885b 0x123c347c02f0315 0x17b239ec075058a) (w 0x1d7610a87498cae 0x60c0c5853f02e1 0x24f4365897082e3 0x233436488e28edf)) (q (w 0x24f436489768f17 0x1fc61ca876e8fdb 0xcac3778ce10201 0x73e04281ce910f) (w 0x29fa048c0850121 0x21455f48b5810a 0x23b60428a9a9173 0x29da47bc08513f9))))) (q (q (q (q (w 0x21455a4913810a 0x250e0428b7e925b 0x4a4acc08514d5 0x21446a4013810a) (w 0x25b60428a8091ab 0x263a4bdc085151d 0x2140084987810a 0x2604280088023)) (q (w 0x33524c7c08518a5 0x2145694993810a 0x267e0428e5a9337 0x18a24d1c08519e1) (w 0x2146824629810a 0x26ae0428b96934f 0x2e3a0d2c0850349 0x2145d049af810a))) (q (q (w 0x279e0428dae93cb 0x1d621adc08506b5 0x2147274759810a 0x556042815493f7) (w 0xf324fec0851d71 0x21474b43cd810a 0x29ae0428a70946b 0x4e2010c0850041)) (q (w 0x2f4c27f4085810a 0x30ac11589188273 0x30aa538c64d0cbe 0x1a56326865f0d2a) (w 0x8365bd820d11cd 0x26fa539c6c7128d 0x29ca53bc94d0d96 0x1b1c4e44a738d92)))) (q (q (q (w 0x1b1c4dd4a79937a 0x1b1c47d4a7f938a 0x1b1c4bb4a819202 0x29cc53b4a8792e2) (w 0x14742968a7e94e7 0x26dc36389b094ef 0x2a3e0fb826494ff 0x25ba549c6c91291)) (q (w 0x26e46858a9b872a 0x2702557c2ff1512 0x1b1c56580c70b5e 0x27341b786570b0a) (w 0x1a8c48189b91396 0x16fc47745af85fe 0x1edc1ca86c712de 0x18bc2d78721194a))) (q (q (w 0x16be0988aaf0c6a 0x3534101841f0bf9 0x25fc31a83371756 0x23944e5836f077e) (w 0x1aa448187251632 0x30847364aaf85fe 0x25d445c8d5306ae 0x1bbc1ea85351216)) (q (w 0x195c4478aaf0e42 0x212c08086f90c9a 0xe341cf839d0f26 0x2d143ef87d9072a) (w 0x16bc06b85110aaa 0x4c435386a30b32 0x271c3918b508b5f 0x1c841ca8d30955f))))))))) (q (q (q (q (q (q (q (q (w 0xbfc2d78aaf955e 0x2ac636389c08b5f 0x1b2c4e68c091381 0xbfc2d7894f0d92) (w 0x25dc31585be956b 0x1dbc36486cb17fe 0x3b1c6c98395127a 0x18ae55a87210b5e)) (q (w 0x25d43eb84bf0df1 0x16143c9884b12ee 0x23bc3ef87d90d92 0xe542aa8b45127a) (w 0x18ac54d80d70a22 0x1a9c3518ab50e42 0x271a25fc5af1b26 0x2aba2c2c7230e42))) (q (q (w 0x270225fc2ff097e 0x1b2436589cd08c6 0x2ac44e64463929e 0xe5452e89788b5f) (w 0x18ae25f82ff1146 0x8a44b6864d1409 0x20dc0b486f91172 0x354c1c0884b111e)) (q (w 0x1f6448583d5010a 0xe7429a8d59110e 0x35c2888555168a 0xe546988a8b12de) (w 0x1a9c351862b0e42 0x1dba315c4bf05fe 0x18c42318bff0e42 0xbfc1ca862b097e)))) (q (q (q (w 0x1fb43908b5488c7 0x18c62c28d30897f 0x18ac1ca8463097d 0x118e3a182ff85fe) (w 0xbfc6b2462b94ee 0x136c10a849e910f 0x29fc53c8a8101ae 0x2a02353c6a70d52)) (q (w 0x1aa61b780c10a3a 0x29fc2aa863b0d4d 0x1424368851d0c6a 0x221c23182ff0da6) (w 0xbfc36981310d52 0xbfc369862b08c6 0x118e2b8809085ff 0x15c602180470a05))) (q (q (w 0x32922e0c5550b81 0x3d4276462b8182 0x1aa6130827c8d4f 0x102a215c5690855) (w 0x1a943ae4425884a 0x4c004881e8ebb 0x4c20548878022 0x10bc21484750022)) (q (w 0x2400980148853 0x2fc1ae4a5d8022 0x28c0f64a778702 0x29fe0c28189033e) (w 0x2972540c3d506b9 0x1145374aaf82da 0xe344ad41a5834a 0x25761c6895c9563))))) (q (q (q (q (w 0x2ad60058003103d 0x23143618c091179 0x231436088c2957f 0x1b0436189be9587) (w 0x14cc60345af8b5e 0x2b6e2998cb095a7 0x23143618beb1179 0x2bd617f8ac30e4a)) (q (w 0x2bd42908ad30b5d 0x22f257ac7250da6 0x370a582c8c50d86 0x37441b4b2785fe) (w 0x25dc23589709657 0xe544bc86c10d86 0x184c585446b95ea 0x1b0c4a3461395c2))) (q (q (w 0x253257acb530d8a 0x2d54585c6c10d8a 0x2d4e5318b269673 0x2425aac1d502b9) (w 0x1745aa4b5980ba 0x2d4e3178b5280bb 0x2d5645e86c71185 0x35625adc395150d)) (q (w 0x2d6c593811d155a 0x2fa25adc46b16a6 0x98430c4b718c76 0x17e420f801284c3) (w 0x17541e781f71816 0x1a1631784390d0a 0x2dee31785210dad 0x2dec35e870d09fd)))) (q (q (q (w 0x18bc29086190c36 0x15545b0470d8872 0x195c3ae8a9b1012 0x25d469886270b7e) (w 0x1a141ca8b7b11de 0xd7c37d86a30e1a 0x2d6c59387f109e2 0xe543f6446b88d6)) (q (w 0x2792235cb5b08d6 0x158c21445bf8012 0x1c3629e8ce48d0b 0x240088013102d) (w 0x7560ea80908ebb 0x29ca3f6c0111075 0x2d6c2358b531ba2 0x2c64361891688d7))) (q (q (w 0x1144cd81e112b2 0xe341ce810114de 0x1c8417f8b0515ea 0x271c36189ba8fe3) (w 0x279608e8aa09337 0x1fc62358c090fe1 0x16bc59c89e51bd1 0xbfc39087f11586)) (q (w 0x2c0c5aa446b88d6 0x11ac58082ff0e86 0x7840e8809085ff 0x1d0e244856a88d7) (w 0x1c723f8c6ef1aa5 0xd6c14a44fd89fa 0x1bb4009429584ba 0x4c3f6435b8dd6)))))) (q (q (q (q (q (w 0x2a9449c47ed8012 0x1b0c41749e585fe 0x3e464a4aa59002 0x3cc5524b0581ce) (w 0x2372593cbe30676 0x1aa25a9c8e50d86 0x177413046a9801e 0x374074884084c3)) (q (w 0x2d6e1ca88e896ab 0x2dee1ca83991209 0x21025aac0ed16a9 0x2dbc4484b7f80e6) (w 0x300a5c1c03b007e 0x15ec6d84b8f892e 0x2e5e07488309723 0x20bc1cc8231122d))) (q (q (w 0x2e9611880149743 0xd741bf82e704cd 0x5c40d38182975f 0xd740fe837e82e3) (w 0x5ac5c680909773 0x1045ac4bbf8016 0x2ebe5dc8bae96b3 0x39325e1c1cb0305)) (q (w 0xdfc1aa8bcb85ce 0x1aac37e860697a7 0x1a0433f8bfc8dfb 0x72c0ea467f8e06) (w 0x75620788548397 0x1a0610f822d105d 0x215610f822d1081 0x2f5e07480dd0029)))) (q (q (q (w 0x2fe610f822d0029 0x244a2a5c5790a95 0x4740ac8157014a 0x172c3118c429807) (w 0x2f0e0b48bc2980f 0x2172605c545099d 0x1040ac4c178e72 0x30660f5815a82b3)) (q (w 0x214c30386ab18d1 0x31c5cd4c3193e2 0x313614f8e4c9737 0x60c01a853f0e85) (w 0x17ba3a1c0730316 0x365c30c45ef882e 0x6ee0dd8436989f 0x13b2595c0e91655))) (q (q (w 0x88441b44298852 0x89411b881e98a7 0x17be10b85ee98b3 0x3176241803308a5) (w 0x1a7a646c24b1781 0x38640084c9d97be 0x1d5c4e94ca582d6 0x1c1c42f885b0f3e)) (q (w 0x24da4e9c3ad0cf2 0x1bf46024cd59812 0x1e6c3ab824b0c4a 0x42a37ec79910b2) (w 0x189460286fd144a 0x88440e410b8cf2 0xce406f80ef0f33 0x1abc56e4a258676))))) (q (q (q (q (w 0x31ea085c6fd0216 0x1aac33f46fd81de 0x129c4f888531a92 0xfbc12b87a90952) (w 0x19e4181857b0afe 0x19fe0d3816e84af 0x36625fac0cd17e9 0x1b9e38387050dce)) (q (w 0x30c266dc2bf10dd 0x3bc6294c318cf2 0x338e194872e98a7 0x19fe1bf867f0705) (w 0xdfc21582a30011 0x1aec26284c7081e 0x202c3ca415582aa 0x10ae32b86270df2))) (q (q (w 0x1d415c888b0ad5 0x274a15cc183030a 0x2e9419f410b8216 0x42a3caccd117c6) (w 0x3992085c365075a 0x3646aa480b8616 0x274c50584de93a7 0x237206cc0d9082e)) (q (w 0x37444b84a0b9ba2 0x339670a84da974b 0x20243ec8d9f09b1 0x34160d1859499e3) (w 0x34c65b787bf086d 0x34ee06f80ef1001 0x10a269fc237067d 0x10a635d86f30de2)))) (q (q (q (w 0x2e1e2098203170d 0x17f42fb8427196d 0x27647354cb78c6a 0xa4613682909a83) (w 0x36626adc5d70bed 0x35ae3818d698afe 0x35ce2a984a70b61 0x95a6bcc41509bd)) (q (w 0x43466d42578c4a 0x12e025814a99b7 0x5226c0c39b11bd 0x2e407f41338266) (w 0x15d45c489769b13 0x25c43828c050a3a 0x136c5c284b70d5a 0x1c0c6b487049713))) (q (q (w 0x2e262888b888e0b 0x2fec355857f1a91 0x1cec5668c050e0e 0x1f543ef89f110a6) (w 0x25c2383c6790c4a 0xb643034acd9842 0x364e32e8d989ad3 0x34cc6cbca4f12e1)) (q (w 0x195c392825112ea 0x3a7445886510cba 0x1b744b9887d12ce 0x215c3fc86dd141e) (w 0x144431585551a82 0x3a7445880d712e6 0x215c3ec8b889b3b 0x144437c8e6f1096))))))) (q (q (q (q (q (q (w 0xb2a5c4c5550dba 0x1c1c165cc650d22 0x8544ba8c2b12ee 0x35c43e896712d6) (w 0x137a383c2030a22 0x25dc2098c05182e 0x25d431b86950bfa 0x1974383865711de)) (q (w 0x35c5c4864d0ca2 0x80c2aa86dd0a22 0x1b7468f8d968d2b 0x144406b82ca8e0f) (w 0x1f6470b8d968597 0x1c1c328865d0596 0x25ac195821512ea 0xb2e2aa887d12ce))) (q (q (w 0x17dc35c8d53196d 0x22c431b87070c9a 0x1c1e4b7887f12e6 0x25d432b8d1f1749) (w 0x1c9416588ef0e0e 0x356429a86dd0656 0x367434a83a30406 0x22c44b9896f0c56)) (q (w 0x1132165c3951d3a 0x120c21880630152 0x1a5664f88a48c57 0x147421c8b7d09b1) (w 0x24c449b8d030d5a 0x12a42bd82570e0a 0x16c42d684a5094e 0x214c4ef87ff0a96)))) (q (q (q (w 0x289c3d487ab0f62 0x1444495892710e2 0x9bc7578371038a 0x1c1e66a893084af) (w 0x2df623c847d19e1 0x16b425d874d0ff1 0x1d365fe8a411b56 0x1c125c4c7b51971)) (q (w 0x137c5a1847b0806 0x277c3b185111932 0x1ea43d587ad10a6 0x11ee28885b10a96) (w 0xce44eb802f1a31 0x28dc1f74c1794da 0x1fca183c3070952 0x239c04280e301e6))) (q (q (w 0x305e60b8a37918e 0x100264cc0f31929 0x33c646980e301e6 0x2fec180876315f9) (w 0x7e464a4301838a 0x2bf619c888f005e 0x11ea6cbc2310671 0x11ee3d887ff038a)) (q (w 0x2bf26cec1f90671 0x31e257ec33b0176 0x37c44754c799c42 0x36ae06088e69b3f) (w 0x382a571cae307dd 0x2e5442786ff0ffe 0x1b7432b86270df2 0x2df45b04daf8aaa))))) (q (q (q (q (w 0x2a8c37c4b618cc2 0x15e418386570e0a 0x327a382c6dd1492 0x95c4744aa3810a) (w 0x24d212bc8ab0aaa 0x28f437c4b7d949e 0x1fe43d989f91d42 0x24ac49388711006)) (q (w 0x2d843824a3d8dba 0x28f42d88aff126a 0x15e42bf872504ae 0x144449388711492) (w 0x1b7474e88ab038a 0x8d465b42578aaa 0x1d3c026827e8e0b 0x44c1ae875b0486))) (q (q (w 0x40c5a7427f8206 0x12e45c284f5026a 0x36bc5be435d8af6 0x14441ae475b9d5e) (w 0x1d343b5816486bb 0x39c466786510e9e 0xe6c1f4835d04fe 0x277c4fc86910df2)) (q (w 0x1fe43f0873b0efe 0x249c43887f71006 0x1b740e285111256 0xebc1d883a30aaa) (w 0x5961d383ad1242 0x382c2bd875b1261 0x59645588e902ca 0x90c12e8df5126d)))) (q (q (q (w 0x59457f8355126a 0xe8c1d689210e4a 0x5962aa8e9d04ae 0x95e1b880c111d1) (w 0x59674e88ab02ca 0x34dc19d8aa31151 0x9fe1cd88a50732 0xd7674e82cb02ca)) (q (w 0x2b1a025c0d50095 0x214697474d942e 0x34623a7c8e11236 0x381a3adc9d714da) (w 0x1d6c51b830108f6 0xcec19c80c7005e 0x14441cc838b0202 0xf9426882cb02ca))) (q (q (w 0xd741cd85550df6 0xc0637d83e509a2 0x44c24086530e65 0x2e1458384df0e9e) (w 0x31c0178d1d18ca 0xe641cd833b0672 0x321c66386910df2 0x214c39d89df13f2)) (q (w 0x1b743fb88030ff2 0x205a23dc5110aaa 0x36bc1d18e5f0242 0xce401782330442) (w 0x48618186fb0676 0x245c3a7c51d1419 0x15ec37d83e50242 0x48c3f941219c16)))))) (q (q (q (q (q (w 0x23ac017822106ae 0x275c19c833b11f6 0x1dae6e889168eb7 0xe8c090875b11ce) (w 0xe64705857b075a 0xeb4165816508f6 0xc041d381010762 0xd7437d83e509a2)) (q (w 0x48637d83e509a2 0xc06060874f11f5 0xe6c19d8c171a6d 0x8fc180435d8732) (w 0x1bec1f28e9d06e2 0x59474e827f0242 0x1bec1f284d10596 0x137a0b2cbdd0243))) (q (q (w 0x1d844ef8e6f0bd2 0x95c4554301960e 0xf943928c1484af 0x1554180447b8df6) (w 0x179414243018a22 0x1d944fc87370df2 0x1d2c738804d0ec2 0x155410483011bf6)) (q (w 0x11ec49a43018a22 0x21c436e83e90602 0xec41d7892b124e 0xd5c08183550486) (w 0xc061d689210746 0xd2637d83e50691 0x15541a48df51269 0x23a412e89370486)))) (q (q (q (w 0x3a7445582570602 0x24841d183550242 0x13441658165075a 0x24c2090c6fb07ca) (w 0x484524857b0e9e 0x3a7445581c50a22 0x134416585550dba 0x4860b286fb07ca)) (q (w 0xbc05c81f70029 0xce41ab833b06aa 0xeb44a483a302cb 0x134416581211266) (w 0x3aa2180c6fb07ca 0x195c37c434984de 0xfbc3d583af93f2 0x2c544e186dd0692))) (q (q (w 0xb2c499817319a2 0xc042688d81010a 0x3a7409088bf06e2 0x48448c83e50df6) (w 0x540b582b90366 0x214668833d0462 0x2464165893302e6 0x48437d83e51b02)) (q (w 0x1334652430189a2 0x349c06280750d76 0xc021a4c16b14fe 0x8c400a83490a92) (w 0x24640428cd1067a 0x24cc74e8d8102e6 0xf9426882cb0242 0xc0669b83990df6))))) (q (q (q (q (w 0xd21d8c1c10e95 0x35ec499447b8916 0x1bec1f284d10596 0x486090830111fa) (w 0x239c11882210fe5 0x87c11687ee8603 0x10fa180c301044e 0x24d2266c2110cb6)) (q (w 0x102430245e594aa 0x37c20745e9880a 0xe6c471474f81de 0x1d9663981208eb7) (w 0x57250bc0dd172d 0x309c4744a3d80b6 0x10c4227435f86be 0x2a8e1cd88c694ff))) (q (q (w 0x2b1e181811f1d0d 0xcea57fc5670315 0x238448d802115a2 0x34945634b4f9996) (w 0x47c1cd8399169e 0x1332563c3030242 0x2b1c08044cd8c4a 0xe6448e4ac78716)) (q (w 0xce419d8cf90442 0x2b1c1cd8ec5169f 0xd745ad4ac787ca 0x10fa563cac716c3) (w 0x252a5bec65717ba 0xe644838b7d183a 0x2df6181810b0c4a 0x2df45cbc39b169d)))) (q (q (q (w 0x42c5b2892096fb 0x2df41f28ec507ca 0xcf2563cb61158e 0x2d864668d131a2e) (w 0x2d9665286f10021 0x2d925bec5610ace 0x1d403688ed0de6 0x5ac5be8d27030a)) (q (w 0xcf4118881f182f 0x860108ab519f2 0x305a394c04d0e51 0x1d945634ab58016) (w 0x2b1e3798d528ecb 0x305e0b58b7d0309 0x28964658a251191 0x614039816b1061))) (q (q (w 0x1d2a652c0850316 0x32d40db81c11712 0x27b43d9877f07de 0x17aa0e0c84510a2) (w 0x205a5c4c4030812 0x2b4419e8231156a 0x32d6470891b010a 0xc02667ca370679)) (q (w 0x2ad651b8ccf156a 0x35420f8c1f11901 0x2f4c1be86f1189a 0x8448e4c4d86aa) (w 0x1d45b2402191c6 0x28dc1808b7d1a4e 0x2df646388e7199e 0x125c24d84991825)))))))) (q (q (q (q (q (q (w 0x482609c99d0972 0xec2090c7651552 0x107c5b241b7836e 0x2fca1d8c5fd196e) (w 0x21cc1d886670cca 0x3bc3cc88c88ecb 0x36a43ccca590672 0xe6c1cc827f0676)) (q (w 0x157433086f884ff 0x198601089628abb 0x2bfe61e807315fd 0xd3261ec30b0121) (w 0x11f42554c818f6a 0x208223ec69b0d3e 0x3ac50b482185ce 0x219e17f8866942f))) (q (q (w 0x12fa437c2ff10dd 0xfc5c744bf9616 0x34766888d9e971f 0x8724c1c2ff1305) (w 0x8542b9421d8d82 0x2e463618b908ae7 0x391a646c6231919 0x21472b4d258d86)) (q (w 0x2be63918af89a5f 0x295a309c5210c25 0x1b0461844098812 0x2fbe1db8bee94af) (w 0x264a618c03f19b1 0x188421f499386a6 0x1ca601c8728887f 0x80250ec6c11439)))) (q (q (q (w 0x1b2c71b420186ce 0x35ee2878e0499b3 0x942002c0810009 0x142c5c842518cea) (w 0x32363648c8c9723 0xc1a085c6c10215 0xbf426641c7838e 0x133624a8728860f)) (q (w 0x1d921d8c6350761 0x119c00247298c6a 0x14de25d8536800b 0x48437d8abf1585) (w 0x300c3a786128ecb 0x4742908cbf0daa 0x36a41cd8b5311c6 0x302457a4613911e))) (q (q (w 0x184e309874f9672 0x300c50b839b1195 0x279408e8521197e 0xbfc3098921126e) (w 0x48436286c10df6 0x374448046138eca 0x4843608b968ecb 0xe6c5938b52957f)) (q (w 0x1bec60481310d52 0x184e55f86130242 0x48430986fb0e9d 0x27943608cd48c27) (w 0x48417f86130df6 0x240098c948c27 0x30e0618c0a8e9f 0x2afe4808a6d19f1))))) (q (q (q (q (w 0x2f12561c16b103d 0x5ac1ba80ff005e 0xfc01e8608964f 0x2d4e31a88c09673) (w 0x28925cbca8b114d 0xcac1cc839b1b52 0x15a42b18b64944b 0x2b72605c3491807)) (q (w 0x20ea56ec5cb1c66 0x3a2265fc0e501ea 0x184c4974cd584fe 0x2a6a6d7c27f1b3f) (w 0x36bc17f812107ca 0x3b42b28ca49b5f 0x35741cd88cb03b2 0xf9474e8399120a))) (q (q (w 0x33546d783950df6 0xcc2054cd584fe 0xeb40868d7a9b5f 0x3694072840a9af7) (w 0x159451d8dc389ce 0x37fc2638ba09477 0x245c46e80851412 0x2e864ed88cc9413)) (q (w 0xafc1008279031d 0x369471d42019af6 0x35ee0428a3a84f3 0x1a9a6d2ce031665) (w 0x52353c23d0066 0x35ea6e6c0e501ea 0xe9c0808d7b82aa 0x3d40c543a78746)))) (q (q (q (w 0x370e6e184e89b9f 0x48266dc2ff19b5 0x31326e9c92f13ca 0x33ac58a4c4d817e) (w 0xe6c48a88db010a 0x3756309892f0732 0x34761f283671a39 0x36964f687e11b49)) (q (w 0x36926edc10b126d 0x38345f64da5821a 0x149629284c31422 0x378607c80e70029) (w 0x26ca626cc4d06ad 0x95a6f7c99b0242 0xdb6098825786da 0xafc599874d1b45))) (q (q (w 0x1d361f28a0c857f 0x236a506c5270df6 0x18d45444da38736 0x37be37d8dee9bef) (w 0x279416586fb1ba5 0xd5a165c6fb07ca 0x310404582ed187e 0x374e6758da293cb)) (q (w 0x2a941cd8be311b9 0x1b0e37d81210d86 0x21041ed80b91625 0x36cc36189b119d6) (w 0x7dc4f2826718e6 0xce419d802f1882 0xf6e36e8cd50262 0x77403a80630f5d)))))) (q (q (q (q (q (w 0x210460b8d270b7a 0x33ac2a4833d0462 0x236c0e080850df2 0x316c1cd81010cfa) (w 0x195c31389150716 0x335409889b50732 0x260444689990dba 0x26dc5908303075a)) (q (w 0x14b409088f90216 0x7046ea8d368383 0x251466a8d1d0656 0x70637d8af50242) (w 0x36cc6f7857b0401 0x25141d6810d0382 0x2bd409089b111f2 0x1bec36e83db1a3a))) (q (q (w 0x30ca0e0ccd50262 0xcec6398c4113ca 0x13146e141dd8672 0x231c5be85651d32) (w 0x43450e886b11ce 0x2e843308a09075a 0xe2c1cc839b0202 0x70429386dd19aa)) (q (w 0x335409881dd1a3a 0x704293874d18e6 0xe546cf41c18df6 0xeca100c1c103bb) (w 0x113405480630b72 0x165c76043b388a6 0x2440e784c50966 0x2141e983d11476)))) (q (q (q (w 0x2dec43988cb1af6 0x1bec1ca8d370736 0x806100852d0382 0x2d6c1ca8ddb1241) (w 0x8060e0820118e6 0x7041008a0d0595 0x940118d428383 0x114c22680a900c6)) (q (w 0x34d446d40a98846 0x184c1cd8399122a 0x47c6048b4e8403 0x18bc21c8524823f) (w 0x47c5d0810b0042 0x37fc47088c70606 0x40410084c31842 0x4c41c583990736))) (q (q (w 0x42e0e0851d19aa 0x48c212411f83ba 0x2a441d9852504c2 0x15c43178d8d0872) (w 0x31d20eec51d0986 0x24dc49a88cb074e 0xe541cd8b7b1d5e 0x130c2b88c2103ba)) (q (w 0x3354098810b023e 0x14743a681c10a3a 0x207a085c6fb0382 0x47e48e808516ca) (w 0x70629386350151 0x2e42e5862115e5 0x275c42a89b504b6 0x71419c833b162e))))) (q (q (q (q (w 0x2aa46f782cb0cf2 0xf942d78121136e 0x335409880c10df6 0x9f20eec10b1516) (w 0x191c0ee420197c6 0x2aa408541dd8216 0x9862bd82be84b7 0x43412d8def1b66)) (q (w 0x3044a289b1075a 0x48466a81310216 0x48637d81dd15ea 0x42a0eec0850201) (w 0x982090c1211516 0x48212dc10d0a1e 0x2882085c10b1ba2 0x7dc62041218a1e))) (q (q (w 0x93c1268b4084c3 0x20ea15fc34b069a 0x3372165c00b0006 0x10e449843a78aa2) (w 0x21440f43ad926e 0xf4604289068767 0x36921e9c6f11c31 0x1b7464343db8866)) (q (w 0x12ce1808cce884b 0x131646389030fe2 0x14da14dc29b12d1 0x2aca292c6e10aa2) (w 0x21446645378e3e 0x3884262457196c2 0x245c7338ab2898b 0x7cc1a745979232)))) (q (q (w 0x5944a441f38d4a 0x16be57e894e82cb 0x38c57780f308c9 0x228c4a788e51a9a) (w 0x1bc4379833b1206 0xbc19c45bd8dde 0x2ec0fe8d5108e2 0xe041bf833b06aa)) (w 0xfec3530b7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(2,41542594117089027558991259578693460101),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(16,69521536504946989809893404),(22,8634035601530407985285),(37,693273021504043192437245681669),(39,193132549882357630730099539972),(40,1188972292932182020),(46,972863841443676305),(49,756688309946753156),(55,869294795788623926),(62,3791262811320206461029392480079714459777548292),(66,102815948365981),(70,869299193499590809),(71,99517144965253),(72,95668115996806),(80,130869171668525777130979336),(84,70126147119328881896915096),(87,693273020692386448246155976724),(90,767558489734897463723427012627),(91,130869245464505973024653331),(95,117658147291287),(96,11342643257),(97,117661972979867),(103,693273020434064477219677478917),(108,250091696476507745731731668997),(109,15385070999565540466708),(126,954862087519273109),(128,1523770),(130,93696104703966974746763283),(133,1040449),(136,6937351636592926365221033232228383),(137,10256777044239291965458),(140,855784545655709849),(143,569518312055557765267955957804),(144,106390158035981836828803097),(146,118210252169375),(147,819742003801809042),(148,963857191877664914),(149,963870386017198226),(150,963870386419859607),(151,963870386419851410),(153,58491711129414101500490109144608718865),(155,810717758425079833),(156,534855084482612888824553070738),(157,2068969203979851894350259825983492),(159,99517144924293),(170,534854480056560543610554261638),(172,972861642219094151),(175,130857387704535),(178,1008910782283120694),(184,57733070796056225020788876),(199,11437260579666835849238),(210,869297544702009501),(218,9224335911641188589720),(219,118477608307068424572575750),(221,30830228135087779023470596),(222,1008892082800304153),(224,1031441425945133208),(227,29319845722916825541836817),(228,1603336998385688581),(229,783714856385847430),(231,1013405584475791494),(234,66498779121444518171295876),(238,95118695833658),(247,564558693068900454946734325801),(248,49187399129987718734583328971937882120),(249,93695403727692174589190166),(250,124825206662251983023669283),(254,3854120869583544856185166381776924),(256,7896030721796440563864),(262,1026915284315185189),(268,1603338098971156525),(270,13208440770560342286377),(284,1026919682631073957),(287,4685909891720541577241),(288,1126006022265561242),(291,28317910073432023093210896719865356050531694542852),(296,479138676370731808349659148081957617999878),(297,6494042136800291741832),(298,127005875314838),(299,810731500172943385),(301,314472436869225418940884639769),(304,7896030713000146174101),(306,819750800968704162),(307,1035923583082487970),(308,1035927981128999074),(309,11806641322452408795184),(310,1035927981531652258),(313,963874786144116888),(314,421996660355358394052522362193109764456468),(315,102816619552937),(316,66498890031626628634001542),(318,963870936712544402),(319,12147236888),(324,116554944135252),(328,4706088535477877643381044008992904),(329,1044928033423917201),(330,574474000815766656490729963654),(332,562195986370959680856852267883732960378914),(333,562195986046418829164042496053483441258531),(340,1657384043479703561),(343,38387896242223311598559273),(348,4543784694318296559816068922818708),(351,3456776136164825906999493341162072378068566020),(357,89070643503128),(372,1022615245954348383699785392169),(376,127007888580761),(383,974901),(384,815242252061605928),(387,572013784303247401),(395,1044941227764777105),(397,15237289858851003482134),(401,11363649242107258019859),(408,229256362557532),(409,1044961022798831685),(420,4543804502870598945279965060563091),(424,8412670144302153113621),(425,12752183431),(429,140204578537635),(430,12147236904),(431,864791196094234681),(438,98960409042969),(450,1044930232648343685),(467,1531273906991308868),(470,896315288739037236),(471,229256362500188),(472,584376917589495111659084292230),(473,69520134489333801914761318),(474,1720444884563222575),(477,34897455101275552323140190044093742336648392548358),(486,9445881489758954430598),(487,8523427204578195865762),(488,6899902028320287932460),(489,129205167038618),(493,8377127902110334163875414367723545),(494,140200014782623),(495,972865490979594373),(496,8486529193584326156325),(497,1144019321196298385),(502,11437445230550093045801),(512,89070240825411),(515,6287752498754880331020211216056324),(516,250093812170447533423001124868),(517,887298196832829572),(518,109412279795844),(519,950348591616016516),(520,1022406185653944452),(524,1459212463857246212),(525,1459221259950268420),(530,210015244697679),(532,9261296970277437530260),(533,4501460468129593729065),(534,1044961021390069893),(536,1026937276964839556),(538,21878194247),(539,21878325319),(541,15436792007),(543,4685959440113609343012),(544,1049460773398134934),(545,15369314457),(546,2150175607069896720337866078683142),(559,125908847091925),(560,14942340130748496445506),(561,42540143930533009022108661473166475398),(562,923326993851793540),(565,869290396399902854),(566,13134568224772870971428),(567,986377388634980484),(568,1058434982672908420),(570,128657491853447),(573,71636418715908711663075461),(574,111233572112016556949897232),(575,12544182333624451440660),(577,70126110225840184721735812),(583,995408229403304106),(585,84630747620963331917135892),(590,140752924229718),(591,12580931688989460824084),(592,125908511170713),(593,106115422937111),(597,1513262256791060496),(601,56523960545023601475387420),(602,123159329734800),(607,1157551560286199872),(610,57430876329199257910575132),(614,237708971094752496350132379657),(615,981902380739747986),(624,732891939054745133107468615688),(625,139650057355329),(635,846786653429897556466059370521),(637,12544177830021266874388),(638,77078245444444386833711255),(658,1932095923296051226),(660,139650863104126),(663,1013416029299327112),(666,12886179893),(667,1148555359034204350),(670,121510733267131),(675,8191345281055680061594),(677,106390158035981287140532256),(679,106390158035981287140098077),(686,1711434935388774477),(694,123160135106716),(696,56523997497073395510460444),(697,32644797613767974376046633),(699,2393564522011669832017055712936006),(706,141300197212256),(707,12913288357382577635358),(708,1013430327178879174),(713,1008928926708973726),(714,1144037465621479582),(715,631424984909807290943185535020),(724,63477776684808270905388333564842147927),(725,126459205959766),(727,76776013732811358570790966),(735,631420150498008126055739801686),(736,36876222431862009693937684),(739,106115154362426),(745,108203214755541697383677987),(751,8707655931444424056965),(752,1053968771944571042),(754,118759336214580),(756,13208400242012188368963),(759,107598235323386772274356229),(777,8523522113),(788,869290396399935622),(789,4706083593994918269281531493286020),(792,141295700672576),(798,93695551328666912121233430),(799,4605269957576641661647759859619637851299495942),(803,15503646889),(805,12886310965),(807,1603340298196131876),(810,13134563722822712401961),(812,7971868418978875625020946746196004),(821,15906668716),(823,140204578537530),(825,61146678563865986124268795509522808838),(827,13577290085840837795881),(831,9224353924389289558162),(832,7896021708000048857174),(833,13503584176538450182190),(834,8634107672321068671133),(835,9445881521098727104687),(836,139654017663206),(837,131407344877742),(838,139654017663150),(839,8117310574342186303621),(840,12544200349672429264915),(841,4685909894469522219057),(842,6678451021395374866456),(851,4624934147632914761711193450365085),(852,1040449173949014168),(859,15938536383717355175986),(876,15101075625),(883,63473212956931658525613687957230845958),(894,99517413400709),(898,8707894622223131000965),(899,98962892308532),(900,103367511432038939215175702),(902,8191340772506908188829),(915,25390246427773483714920452),(916,567042431349766189812882317364),(917,14499438098204019703812),(918,14647012050793696116740),(919,1582191373794258791636246970105860),(920,14610172612439680614406),(921,10293760624173689438274),(922,140202028310681),(923,3481897),(924,3514709),(925,3547417),(926,61963942288379895728021637),(927,23575750763100529028571140),(928,1193500085842386948),(929,4543784690086724127251892030996613),(931,3219725),(932,1603338648727339044),(933,14462598659850004201478),(935,9224425999028039336070),(936,15089787958356128956422),(937,15385134061506068627506),(938,15532708014095745040434),(939,3481959),(940,797232802361991302),(941,126454307012673),(942,1053967671761666148),(945,3449113),(946,126458266435624),(947,120960709206164),(948,15101239489),(949,94569342091308),(950,3350811),(951,963875885588340800),(952,3481969),(956,3449129),(957,2109509264084285687177835008262164),(959,3547433),(960,3219755),(961,3547437),(962,1582186420220897410657437207363590),(965,1035927980323299356),(966,3449141),(969,3547445),(970,67706524398985723155054620),(972,6678424000347366588444),(974,8006711177442403483794),(975,3547447),(978,1148548761762881719),(979,89070240825351),(985,3547457),(986,14499438109751106387972),(987,126456722931765),(988,14499618272979467206722),(989,3252549),(992,3252551),(994,14352044320389790793794),(995,17114341545),(996,14610298737421724516418),(997,3514711),(998,15053020595190753755202),(999,187474920702044),(1003,11363446581224343371796),(1004,3449173),(1006,1482773),(1008,3383639),(1010,240188780772717486579109855257),(1012,815240603533221967),(1014,1053962173263577112),(1015,774708206148550700),(1016,1148522371134759059),(1017,756693807639068712),(1023,3514721),(1024,1144003375592931454),(1027,3416421),(1028,3449189),(1029,6899870508621260685452),(1032,292187098716354298092433571910),(1034,3449191),(1035,1026909785281298532),(1038,729668911339962396),(1039,1035916984536039526),(1040,100067035119783),(1041,2555776748051376657561661292544006),(1047,963859390498111574),(1048,810737003167514676),(1050,15237560108916392214578),(1051,864780198695960640),(1052,819744202422255670),(1053,729666712316706840),(1054,126456052408487),(1055,141303285129407),(1056,954852191243370580),(1057,12617996332616766644249),(1059,36876222431866958167867472),(1060,70125962651879894840049796),(1065,3383679),(1066,7822234731705210650708),(1075,11437260579666835972134),(1079,11437260579666835972118),(1084,982954919004746136508650536964),(1085,108203214755541699262816303),(1088,8412471988114417819676),(1090,527417468764034219185229938824),(1091,1053968771273293926),(1093,121510733242538),(1095,1499271),(1114,869299743993495686),(1116,75564763632451740893315206),(1130,58337570675921678262050950),(1132,1053962173263609884),(1142,9224214298506116071558),(1145,140200686084250),(1147,1013416030708703366),(1159,62870636635070970534658181),(1161,100616119697552),(1172,140200686084266),(1174,1148522920890466438),(1184,140200283398314),(1185,869299743725060230),(1193,8032705742153564118512365650313222),(1194,837758600931737658),(1195,7969817686545936883848),(1196,58337570702943275355152518),(1198,117660227125301),(1206,7010587004059828691102),(1213,869292046472691846),(1214,14647012061241271173124),(1215,986394433817075869),(1217,25691703047370651400871958),(1219,8043699254927503499411),(1221,8301904123015673815176),(1223,9445602261084298018950),(1225,7932969250889076678816),(1227,51513588722093454341485780639481536533),(1229,1144037465016688736),(1231,1148524019462701190),(1233,9445881489758753128582),(1235,9408708772936878891142),(1237,1148524019731210374),(1239,137454658732236),(1255,12081004603),(1256,13208337187768711438383),(1257,93091014735466093991051269),(1258,71333670855769177309012108),(1259,12148121769),(1260,3416373),(1261,14295670941),(1262,2150158270771006118228631549427716),(1263,3416405),(1264,3481957),(1265,17114603736),(1266,963870937316524181),(1267,9445602264932320256134),(1268,1053968771944571045),(1269,1026915284316102803),(1270,3383607),(1271,255035295425001064963810598944),(1272,3383655),(1273,2941285),(1274,137454121869459),(1275,17181614233),(1276,3416445),(1277,7121298993149788790918),(1278,8449590665596907053196),(1279,869299193298362528),(1280,12986944728738331598873),(1281,314473646200945482228935876656),(1282,8707655931444088512657),(1283,7261870194180952373614738944606230),(1285,92919202234396),(1287,302090014161813569120965525529),(1288,122060220833990),(1289,137454121869525),(1290,3449175),(1291,729669461565677620),(1292,77380661420844622813020374),(1293,140204578340929),(1295,14094316844858177667182),(1297,100065961246871),(1298,12147957825),(1299,96717644530288697490612249),(1300,3137893),(1301,14295670931),(1302,314473646569911892749279019088),(1303,38387896264763852340985897),(1304,202868083490908),(1305,972895731307823254),(1306,1067479020399337635),(1307,56523960545025250742829084),(1308,17181761765),(1310,7969754636150751002769),(1311,4685950429615417294919),(1312,2150158270771006118235229424582662),(1313,1040434329870999715),(1314,17181630677),(1315,89767095790219430734381078),(1316,2576168112700238546999185020272672),(1317,2576168112700718175857000131002448),(1318,17181769881),(1319,17181745367),(1320,954858789118541908),(1321,8449401514412490408072),(1322,1876184),(1323,15237582619218283315238),(1324,12147957907),(1325,87971199107208),(1326,1053965472738410592),(1327,1876121),(1328,12544177830023884120084),(1329,1900697),(1330,990912329042010260),(1331,1769641),(1332,1384601),(1333,869292046204256390),(1334,12148088995),(1335,106115422937254),(1336,8523427209525125292128),(1337,126458199982199),(1338,6896781864114308599321605406228500),(1339,75565759788164616927101080),(1340,1035953272983052388),(1341,196271013724252),(1342,869295345141883030),(1343,564565947730748943468252430468),(1344,1148520721598955670),(1345,70125667260751747770007684),(1346,9445881521099196866743),(1347,1035945574925262912),(1348,1900757),(1349,1745065),(1350,67708000341201092217249962),(1351,819750800968704165),(1352,1040450275608510614),(1353,1008906380075917408),(1354,864791196094103609),(1355,12148121763),(1356,1062977070912282820),(1357,116561118134325),(1358,959353042561581192),(1359,257522056795314166893839196185),(1360,106115422937238),(1361,92369446248488),(1363,1153061708312830135),(1365,17181253785),(1366,140200283398294),(1367,70730425507637967457575008),(1368,116560715481141),(1369,9445881521098324631742),(1370,4564005205106595245313469486268444),(1371,123156845822017),(1372,1126002723462176941),(1373,13577375654783514107984),(1374,1126002723462045853),(1375,8486317507359409504284),(1376,792728653582663789),(1377,69520134439794206617665638),(1378,725165861937872960),(1379,986392784549421203),(1380,127008022773910),(1381,1603338098971156521),(1382,125906966986816),(1383,1076457628526428294),(1384,8412530538214551486492),(1385,1892505),(1386,1004400035360940166),(1387,7010605014608906477714),(1388,732891636823294734149783724068),(1389,15504023705),(1390,20273120515099374454171971516088336425),(1391,114860497135799237289353236),(1392,118209782268057),(1393,1785012996066870552296478654775316),(1394,1044961022799282309),(1395,3514649),(1396,119859250946199),(1397,8707786537483153735837),(1398,732891937394506636878170759173),(1400,1062977070778040525),(1402,139652339515511),(1403,118210252169369),(1404,15101075609),(1405,17181745377),(1407,38884482958666480544794121893686845494),(1408,2097305),(1409,2097367),(1410,9224331403092080894086),(1411,693275741587177865995402526740),(1412,250093207596888775321025060889),(1413,126456052047991),(1414,267426182051991750787713015844),(1415,2793753),(1416,17281748935912820717339926705188552712),(1418,125906229502100),(1419,15369412777),(1420,139649520484405),(1421,12544457057050414456914),(1422,127006345191593),(1423,2097377),(1424,17181761752),(1425,14295670937),(1426,1612358492500041798),(1427,288591186260611489379531695316354353766545),(1428,107900983327660189825122374),(1429,7084279393766033498176),(1430,1031448572636504228),(1431,2211005499581961129507071178440710),(1432,869297543829512349),(1433,93694961032856553415655449),(1434,702645111263830040),(1435,89466672332408328712167432),(1436,13208400238713586335751),(1437,15101255873),(1438,122060220809366),(1439,11363649243207575085076),(1440,1582191373794443236556237485244420),(1441,12544339963460102823956),(1442,12544222867670566584340),(1443,108864805871769),(1444,1720444884563640414),(1445,999917328870326409),(1446,93696104703966975753502742),(1448,139650862661685),(1449,128103306002456),(1450,729669461565677652),(1451,89464237146016167670128678),(1452,95668116070537),(1453,98967321321512),(1454,8117346601489669456017),(1455,1720444884563509310),(1457,1044931881915957393),(1458,8043699253277296402579),(1459,6899875012220888047756),(1460,131403183644834),(1461,972895731105652759),(1462,129207650459860),(1463,103367511405016791560798230),(1464,17181630633),(1465,7969961814378463568008),(1466,9445746397715736297617),(1467,104465886863513),(1468,130857454854279),(1469,12081004609),(1471,64079451742694310860136532),(1472,1044956624082018502),(1473,12618536781614682906631),(1474,12544200349122673451028),(1475,1044961014946766885),(1476,1603340847951945795),(1477,1153045212618399889),(1478,6383294111765882896529),(1479,459406197741830160),(1480,12618144956902162473030),(1481,1067476271821963476),(1482,36876296250372299023884336),(1483,117108189233176),(1484,311984466277949303550063656966),(1485,972865490710093845),(1486,1040453574210543766),(1487,886403455877005073690317479977),(1489,8707908163811694452905),(1490,105564458369088),(1491,12483526709),(1492,9445881513952169935035),(1493,129205368479917),(1494,15369412771),(1495,75566350083974975632769174),(1496,1022603762377029074486142230629),(1497,57733107761610763644657804),(1498,130307900031163),(1499,1126004372998037667),(1500,9224227823600595656854),(1501,118210252169363),(1502,1130524467246309524),(1503,463042169349179571497212215443),(1504,108203214782563847118823462),(1505,6899798442230055862412),(1506,6494033130150792765585),(1507,117659959255191),(1508,415961757322706005379592093700),(1509,126455314186407),(1510,3023145),(1511,267426182051991750787713048617),(1512,1582191373794258791633498526580740),(1513,9224407969235226517672),(1514,841868748213791599531883995161),(1515,8264871014483444801632),(1516,1040449725382819976),(1517,8781695141207789469911),(1518,1482789),(1519,262472608100405034160608231430),(1520,130857387704486),(1521,12147990675),(1522,8117382631936224231557),(1523,636378257774015594384877731990),(1524,17181769943),(1525,17181761751),(1526,140753059455191),(1527,38387896030550280485855273),(1528,1053962173263904832),(1529,1053962173263806516),(1530,12544200349672429494291),(1531,732891937394475107832152924165),(1532,8264956589474239889504),(1533,693275741697817789794676277265),(1534,2576128492272046993798200480104454),(1535,1900759),(1536,137453047685283),(1537,8154420250116200046739),(1538,1720444884832018494),(1539,1603338098971090985),(1540,1892567),(1541,4543787171710048949956116472823955),(1542,1657456061760471088),(1543,131407344877745),(1544,1914161240520589360),(1545,7895778487776479715407),(1546,2097381),(1547,68008977214817165452148883),(1548,4543794599349214674518097890771080),(1549,9371999959316109738182),(1550,15369412781),(1551,12147990661),(1552,1876183),(1553,4685936897923196837929),(1554,954852741670437013),(1555,864791196093325353),(1556,24483625746459314582790148),(1557,129757876101284),(1558,12544222866021097381913),(1559,864790644794064940),(1560,314468810017993117254992379920),(1562,1035928530884796566),(1563,15385071003414905503780),(1564,19608019702233996458672799008914849812),(1565,14093884494345342271571),(1566,6530926617748053295238),(1567,963857191877664917),(1568,963870936712544405),(1569,13134550210374361522217),(1570,13134568225872584024105),(1571,31133566412661804620914708),(1572,68626101373420936270873794360755544146),(1573,10330573028832560971783),(1574,69521130690091471053586584),(1575,70126220951332925597876389),(1576,128105990373440),(1577,475423685362240215096080089152),(1578,116555078352980),(1579,115460237764688776348024891),(1580,8486533697737938059366),(1581,314473646569911892749278756912),(1582,70126110225840184721973384),(1583,3969935579210124275924335878846167041876238372),(1584,129757876101325),(1585,13577375654233758277680),(1586,12544222869320035377172),(1587,8117436673481881297029),(1588,1720444884832018526),(1589,7822230224806176006290),(1590,106114684551231),(1591,17181761761),(1592,108207679151342560238952546),(1595,815243902067245096),(1596,99508755431452),(1597,99517413359749),(1598,99517413433477),(1599,14130755464493819117618),(1600,65304613132084923109252828698909917188),(1601,534980375038277396597455464525082944225286),(1602,519972560624343499848986184128841321152518),(1604,14093884496544901898271),(1605,12544213862120780636180),(1606,13208364209366676987945),(1607,1720480069539807335),(1608,15503917225),(1609,1585320401054588960),(1610,1125988977083465860),(1611,943348697831724533325943808089),(1612,75564542176938467574038662),(1613,8264956587270854148140),(1614,500913923142756399646360110374221294845958),(1615,815240603533221912),(1616,89464347826477860678582277),(1617,84628054292737532555853841),(1618,544750141209241382111973376052),(1619,13134568226422339739683),(1620,871613163358842744930745098265),(1621,118479416146543790589607942),(1622,105564659392553),(1623,1153061709118554175),(1624,15504023768),(1625,208914457845852),(1626,68917073595139675088322588),(1627,1062975417147867270),(1628,421969742677092898114105378711087295365124),(1629,540417582215828345356596821566431277760518),(1630,104465886912675),(1631,7859042644861767557144),(1632,564532698138107373520033136656),(1633,425883413369146834369548369936),(1634,202317388120143),(1635,1531274456747122755),(1636,1585320401323098191),(1637,125906228445212),(1638,208915397312589),(1639,56523960545033497080037404),(1640,8264956585624875040796),(1641,140200686051478),(1643,14093884496544902504510),(1644,2474696634190365848155684715511833),(1645,2576106206630961551859265562910745),(1647,115457101795695841518247991),(1648,12886376507),(1649,1582191373794627735529869023510532),(1650,102765373127239085037625426),(1651,2576168112700718225402093925802073),(1652,1071983720075567270),(1653,815240603533221972),(1654,693273020434064473370916978693),(1655,12986944727638819987479),(1656,815240602995679260),(1657,2941239),(1658,8707732492637753811089),(1659,6287839147908280022822314355892233),(1660,8486317514509389709340),(1661,1040454672580345942),(1662,36876222431862008754413588),(1663,12544222866021097349140),(1664,1042400220956592903248971210820),(1665,128105185067060),(1666,1144037465621479585),(1667,17114529985),(1668,448171170443771055517668671573),(1669,17114661057),(1670,314467903545020866963161006102),(1671,1585320400852819985),(1672,864791187838803993),(1673,99516809453715),(1674,17114636513),(1675,55012803243485373355442204),(1676,6678496062888065990684),(1677,1035934024013185110),(1678,100059920670745),(1679,628927946120347834038656606233),(1680,15369773249),(1681,232759024658453856363122933785),(1682,38386973832974676332322838),(1683,8117409651884117090444),(1684,1866199587280140681274062388011028),(1685,70126220951332925597876386),(1686,12544601172238423203865),(1687,628940037776913478527738871934),(1688,970648358311206203257147531286),(1689,14093884496544365551703),(1691,1523777),(1692,2892057),(1693,9371761230047717007486),(1694,104465886879903),(1695,125906229297285),(1696,1032469801304868079467978063892),(1698,1764762774112797123438590556241924),(1699,93998336402091954315771942),(1700,3991994022093162792976291258330381132134219782),(1701,583960435153454624953173952919534204821524),(1702,1144042962843959422),(1703,12281438247),(1704,128654404575399),(1705,1126004372997906579),(1706,93091014604860055328292869),(1707,1153061709118038183),(1708,1573050),(1709,1062978720246833316),(1710,12483723329),(1711,1031443076219551892),(1712,117112082825364),(1713,8671001134076987064454),(1714,2097365),(1715,195724143550565),(1716,886400735498763035597200678959),(1717,4259615216634865357015042473605359731594100742),(1718,8707908163813372436644),(1719,693275741660924309344107044884),(1720,3991974965117418967746239495816759563348213764),(1721,12986944725439595782176),(1722,96768365985945),(1723,534854781217969167059611959432),(1724,102762421323925919114043412),(1726,292182262422707962826025648148),(1727,140202699317407),(1728,123155772080193),(1729,139650124816510),(1730,106115020169342),(1731,7969952812676565639318),(1732,7822230218758794944644),(1733,844304426379994259533095682068),(1734,17181761749),(1735,13577299091390623776813),(1736,17181761705),(1737,314470321691776464105018359814),(1738,2097321),(1739,12148121733),(1740,314470320990737138909272211462),(1741,103370499912668569821437974),(1742,12148105379),(1744,819754099502686233),(1745,116558702215233),(1746,8376927346756989315111820814901273),(1747,14093884494345342271579),(1748,12147990681),(1749,774702702617002024),(1750,990910679707459780),(1751,887299847174111366),(1752,103367511432038939215175750),(1753,1008923978503487577),(1754,12544222867120810532889),(1755,15436816583),(1756,1026942225304035460),(1757,819742003801809045),(1758,65289927305006456155340949),(1759,1008923970248548377),(1760,7896071203610115440665),(1761,66498890031626627358892166),(1762,13208400242012121243686),(1763,15369699497),(1764,534854781218009700555769921681),(1765,1044931881914916901),(1766,8265100700813488201824),(1767,8117526747124300087429),(1768,1761449),(1769,7822234727855845703745),(1771,1715941285204647998),(1772,1603340847884836900),(1774,1031421083302305958),(1775,120960574963860),(1776,8265100711259184210016),(1777,9445881505694423179319),(1778,628927946120316308841265012761),(1779,1657381293090267177),(1780,1523765),(1781,17114603673),(1782,124825944703176459411832854),(1784,11341864985),(1785,31133566511759140512366612),(1786,572013784303632422),(1787,1876181),(1788,65304613132084922887887386868919091204),(1789,118780098020886115820675078),(1790,17114661089),(1796,12986944728738130296857),(1797,12986944728738130567193),(1799,77682892794679637986435222),(1800,9371761230047985303678),(1801,633902377437122862257838407832),(1803,1891581668994244693),(1805,92918933798936),(1806,1612358492500041766),(1808,99517144072220),(1809,115457101795695840645857311),(1810,65139919988403118505392991128179048454),(1811,195719982784548),(1812,130870057148278909912268836),(1813,1153027620029784240),(1814,7969714099905545527432),(1815,139653614125156),(1816,126455917625409),(1818,105563585773613),(1820,8264956585624875040813),(1822,105563585773627),(1824,9371765743541136334873),(1825,98967388602420),(1826,12544601174987068031001),(1829,126455380754485),(1832,123155772080181),(1833,12148088897),(1834,954862637341638700),(1836,99517144998021),(1840,1008905833675989088),(1841,120409275457693),(1842,6899875013320668119180),(1843,1157548810836099116),(1847,15385070996816963215380),(1848,693275741697817789794676293649),(1851,12544222867670566469652),(1852,100062403936310),(1853,58337681342874771747242128),(1854,972894631594532997),(1855,869297544165146778),(1856,139654017663153),(1858,1603338648727093284),(1859,125356405981249),(1863,126459139391593),(1865,11437427216151650689062),(1866,129207784587451),(1868,959366238043398301),(1869,8744680016833405993100),(1870,139653010686105),(1872,792336032412773117558149021744),(1873,93694961032856553415680025),(1876,1008898681950707761),(1879,810740296265924657),(1880,123157382692929),(1883,17114603733),(1886,972895181216448648),(1890,126456723570790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afa2dec6491aa1 0xdfc2678b6903fe 0x1bbc7318d530e2e 0x354c63d8c9483ff) (w 0x14dc46f889719a2 0x1d45f244cf976e 0x16fc41786618ace 0x26ec7318d5302d2)) (q (w 0x2edc15184cf11ba 0x165e1bf83810b2e 0x354c6a686611001 0x23945db82a31cc6) (w 0xdfc2cb89c7123e 0x2ec07988008b2f 0x159c03a8d2f030e 0x247c4728d4d010a))) (q (q (w 0x1bbc37886f3138e 0x16bc29b82728b7f 0xdfc1c0834102ca 0x246473381fe8b5f) (w 0x224452041ff9192 0x16cc0c546a5930a 0x1e9438b80f300d2 0x1c742de835480d3)) (q (w 0x246448b89070b16 0x1d0c0538a048b67 0x1b0e0c582311726 0x2442de80690fdd) (w 0x241c1a98a811772 0x5a46a9837f1232 0x2bfc41c40698702 0x165a2dec9491a2e)))) (q (q (q (w 0xd041cc839b0216 0x1d0e26881fe8b2f 0x13c41cc839b0216 0x17843068dfc8e9b) (w 0x15d461c80c7162a 0x1c7c35f8de30e2e 0x1b2c086850d0972 0x13441c084f10186)) (q (w 0xe8c1bf82a3176e 0xfac2cb874d0187 0x1b0a306c3a307ce 0x334400a809100e6) (w 0x2edc14f860d112e 0xe6c26885970e9a 0x5a46a98e6306fe 0x73a2cbc3a30702))) (q (q (w 0x1c741758b69001a 0x183655b89170b16 0x162c55985bb0a09 0x73c0018047105e) (w 0x29423d8a048a0b 0x29740f687590462 0x14140f6c897002a 0x18345db82a3053e)) (q (w 0x354c731837f07ca 0xe040bb817502d2 0x13c41cd87428a0b 0xe641c08a230a0a) (w 0x30e1f580c28b77 0xe6451185050b76 0x4c408583e70682 0x7b41d183810b2e))))) (q (q (q (q (w 0x16ec5db82a3053e 0x5a42cb817502ee 0x42c1f28e631aa6 0xe8c1c0834106fe) (w 0x30c46e41ed8262 0xe6446488df0a6e 0xe6c0f683a307ce 0x7b62d9837e8187)) (q (w 0x2a0417381cf00d1 0xd4c0f684f1017e 0x1a61bf8381120e 0x16bc43b81cf0b79) (w 0x1a45db82a3053e 0xe641cd810b0262 0x5946a98e6306fe 0x1a42d788cc80d3))) (q (q (w 0xe6c08581310186 0x73c33040698746 0x398c6a988011a9a 0x23945db82a3053e) (w 0x1a445189c7123e 0xe6c1d1810b06fe 0x8c423240698732 0xdf40ba816b067a)) (q (w 0x35340e78085053e 0x228c4e3891f11ca 0x1bbc37886f30b7e 0xe6c1d1810b00d2) (w 0x307c3f740698732 0xdfc1cc8d9d1aa6 0x319459740c38746 0x1cec4ef8e6f1946)))) (q (q (q (w 0x15d470588030ff2 0x31c2aa85110e3a 0xb9e564868a83db 0x7b41738d29105d) (w 0x1e9c64a847508ee 0x14440638cf101e6 0x4c41a08a230aaa 0x208419d810b098a)) (q (w 0xe6c1f583e71c42 0x354c73180690732 0x30c14f82a3176e 0xd041d583a906fe) (w 0x3252034c3a30702 0xcec0798d1706a6 0x1a40f6cbb71aa6 0x1a61cd83a30186))) (q (q (w 0xe8c5db8d971039 0x30e1cd83991192 0xe0406180bb0675 0x3ea034c0690746) (w 0xce419d82310176 0x354c63e88008187 0x1a448f88e5176e 0xe641cd83a30216)) (q (w 0x21463e8e1080d3 0x1bbc48f88e505cf 0x42c1cd839900d2 0xd4e1cd88d680d3) (w 0x330c5db8c7d1929 0x1e403b8d530732 0x117422d845900f6 0x42c4d686ef1112)))))) (q (q (q (q (q (w 0x34dc1d1806906a6 0xd4e38f8b1e80d3 0x301c1088e29101d 0x146470943e78c46) (w 0x165e4ce86a48a0b 0x37ec3da81f30ea5 0xbac1728ac08b5f 0x24c04c80910d3a)) (q (w 0x1dc40a485af0e96 0x1f8c3f3873b0f3e 0x19c43848c390fd6 0x43436585750b1a) (w 0x5c03984b90a1a 0x20c449887190e2e 0x1c7c6a983a90756 0x232c4908bb70a6e))) (q (q (w 0x21cc4958871124e 0xfac1cd839516f6 0x4c454a83a307d2 0x404377806907ca) (w 0x1a7413d8c288133 0x1dc40a4834f0d36 0x1fac3f3873b0f3e 0x4342ba86711086)) (q (w 0x1c6438b80170a1a 0xea41d588311262 0x2edc6a985370e3e 0x1bd4465892b1242) (w 0xfac1cd839516f6 0x26435786a307d2 0xf940988a950746 0x26608086ef00d2)))) (q (q (q (w 0x113213dc3951241 0x2e5430f8621075a 0x14741d384130836 0x1d521d3c9310b0e) (w 0x12e408686cb03e6 0x1cac3da8671074e 0x1d2c38e87f50f7a 0x343c2ba84a50ea2)) (q (w 0x1a4470485b11ae6 0x213c4f687d90ffe 0x24ac08588451096 0x1554288892710e2) (w 0x195c382893483e7 0x2a540f986f90c9a 0x21cc13d83e50262 0x20c400b89330aaa))) (q (q (w 0x232c3778bb71aa6 0x7ce5bd83950736 0x1a0c050860119ed 0x11843a2882500ce) (w 0xec2033ca410f8a 0x2fcc49a86651ac6 0x163c0338477082a 0x1c742ba87e51262)) (q (w 0x136434e86a10ce2 0x27b44ef8e6f0ee2 0x1fdc40187f90ffa 0x1b8437a8bdf0b62) (w 0x1abc35186ad0dbe 0x1554418801703e6 0x249c4998d530a22 0x232c439892b10e2))))) (q (q (q (q (w 0xe641ca8b7b176e 0xeac1f483eb0736 0x1bbc04c827b0752 0x2a541d1810b0202) (w 0x19e03483e50262 0x19c1d283871241 0xadc058406780d2 0x329401880230922)) (q (w 0x2fcc41885670962 0x1b46a98e63039e 0x2ae445c8bab010a 0x2dec4a088cb0dde) (w 0xc6439839b1aba 0x26603380690746 0x262050c191015d 0x11ec5754099872a))) (q (q (w 0xd2057c96d0452 0x12bc2108191800a 0x2840a480c70092 0x5b45d58bf3032e) (w 0x1b40b58bb71062 0x5a44398ab90122 0x2dec08083a30702 0x44c328873283e7)) (q (w 0x1a445838c651cde 0x44e288855513be 0x14e0368053015d 0x12bc21080550321) (w 0x1cec0f98113018e 0x24ac1a088030ff2 0x20c428881c5124e 0x11dc036816b176e)))) (q (q (q (w 0x2440b68bab17e6 0x5a44398b7b1572 0x232c08083a30702 0x1a2a057c0690736) (w 0x1c74210805517b2 0x38242d88575094a 0x2fcc0488831015e 0x232c0b6816902d6)) (q (w 0xe045d58ab9176e 0x4041cd8b7b1282 0x71443980670746 0x24c449985550a22) (w 0x95c1c580690132 0x243a04cc0690262 0x1c44b685df090e 0x2661ca809880e3))) (q (q (w 0xe8c09881b51245 0x1a404c84f100ce 0x1a450d83950716 0x42c1f280690a52) (w 0x189c108828080cf 0x26625d84da80d3 0x2be32482eb0d15 0x14a089c5e10d7d)) (q (w 0x2eba029c07102ea 0x2f64227868b09fa 0x2f8c41c40718a3a 0x294a0c8c08518fa) (w 0x64446641f380be 0x37ec6414191920e 0x11c307846284af 0x14141ec83d70e2a))))))) (q (q (q (q (q (q (w 0x1c7c5f685190b16 0x131213dc6ef0a6e 0xf541aa42eb8556 0x1fc41eb81ce870f) (w 0x31f441780e3182e 0x99a1d2c893010a 0x7e464c43a793ca 0xdfc6a983390676)) (q (w 0xea644786ef07aa 0xe04121870f0c35 0x2f9c0818a23031e 0x18bc28e8be90872) (w 0x63c7388ce28757 0x4460868b330222 0x35e21d6c6cb1b49 0x34427d43e98aa6))) (q (q (w 0x106e3b089df07d7 0x11862808db70a0d 0x95c0c7824f036d 0xca4193879f13be) (w 0x348c61c87eb0fc6 0x143425c80671086 0x1a620dbc6cb021a 0x10dc5b74257894a)) (q (w 0x10243e481070f82 0x11de6c58b8488c7 0xd242658b6d0225 0x239c2598a37010a) (w 0x239c6678233118e 0x231c55a88e688f7 0x1ea4397831a8963 0x2dd4048431b81aa)))) (q (q (q (w 0xf640068575039e 0x24443f781b707ae 0x245c436890d03fe 0xe641cd810b09a2) (w 0x73e2cc838b0202 0x6cc2e185491cdd 0x18f457185750f2e 0x1e9c286810d036e)) (q (w 0x2141d28cf10fd2 0x19c07180f3039e 0x80c19e80c70a5a 0x1c7c6378021161a) (w 0x345465a8e530962 0xe2c08083990736 0x1c54608879a839f 0x6dc08685750c7a))) (q (q (w 0x234c43288d711ba 0x80c19e80c7039e 0x32d40108657161a 0x3454637861f0606) (w 0x6446fe827b0962 0xe6c03384d10e3e 0x4c472986ef0732 0x13fa010c38b0202)) (q (w 0x132c5f584390e22 0x1bbc25984c508f6 0x3a4c6b841918a3a 0x189431e8cff132e) (w 0x247420386c90496 0x1d8c3bc83ab0096 0x1eb44f689f113be 0x71c51387a90f56))))) (q (q (q (q (w 0x71428885550606 0x4c455b890d1222 0x6de377839900ce 0x2942f08db917b1) (w 0x2efc1e986bf015a 0x2c540b584cb0692 0x5449683d707b2 0x1bbc44b84cf19a2)) (q (w 0x44a052cc7d010a 0x2140b584cb07a6 0x1c443878bda815b 0x324c2038e448227) (w 0x277c3b187ff0096 0x1eac3d687b113da 0xc0c0e38a270f52 0x2940e285110aaa))) (q (q (w 0x19c26883e50262 0x35c2052c1b70736 0x189431e86b3064e 0x12c3c588e31972) (w 0x27b44f887630756 0x71c51387a90f5a 0x6f428885550606 0x29446f88d311ae)) (q (w 0x1bbc1cd80670262 0x2fac3178112814b 0x31f41198c95015a 0x241c2b881ed010a) (w 0x6440528877119a 0xe6c26883e50a3a 0x394c08586ef0732 0x841c581010262)))) (q (q (q (w 0x64617c873e814b 0x289c2be80cb0635 0xc0c0e387e508ee 0x6de0e28555021a) (w 0x2adc48b890d1222 0x6f66df839900ce 0x1af431783db1a55 0xfbc06289c50f52)) (q (w 0x195c0d9812d161a 0x80c64d82b907b2 0x1b2c19e816b1aa6 0x26ec7548cd1002a) (w 0xe6c03384d10262 0x36fc72986ef0732 0x3160de8c7d010a 0x4b637c86ab08d9))) (q (q (w 0x2c5410189bd0cae 0x33fc41780c71a26 0x12c64984070222 0x27e43b187ff198e) (w 0x27b43f089df100e 0x1ea43d587ad0f62 0x155418181c7144e 0x21463e80c5038a)) (q (w 0x3160de8dbf00ce 0x234c46b81b711b9 0xe6c03380c511be 0x27e409640c59b7e) (w 0x289c32b87ab100e 0x80c11983031296 0x252448385710aaa 0x84052835d018a)))))) (q (q (q (q (q (w 0x4041cc839b00ce 0x30c1c040218716 0x841d483d51192 0xe641c581010dde) (w 0x8626881310736 0xa14193804d1ae1 0x18944f7863d1d26 0x1402052c3030496)) (q (w 0x1ca2061c4c90b1e 0x202c14840c58456 0x20c4114807300b2 0x383c06180c5015a) (w 0x18ec5b880850dde 0x7cc49640598a3a 0x10e44458e63107a 0x13242c7854709fe))) (q (q (w 0x30e28e8873018a 0x1bbc6a981130159 0x191474d8668815b 0x1cc2ef819f058a) (w 0x2b441881270452 0x21402c8a230186 0x16628e863b16e2 0x24449681690701)) (q (w 0x4c402c83130616 0x21cc6ae86ef16f6 0x2d6c1ca839b1196 0x5240c88ea080b3) (w 0x714098875f0f52 0x1d2c1278436815b 0xeb40c78c810f7e 0x15f406a80ad13da)))) (q (q (q (w 0x15540e387e508ee 0x1b2c1a98933038a 0x164498850d021a 0x249c495887100ce) (w 0x1c1a02cc3951242 0x1de40258111014a 0x27b43f089f10ec6 0x144475087a90f5a)) (q (w 0xc0c1a98933038a 0x19c098892100b2 0x1661ca89271256 0x1c40638b851261) (w 0x1544ef8005006a 0x3a843d584af0842 0x20c42aa80531d5e 0xe04036893317e6))) (q (q (w 0xc45d58d531cc6 0x250455c88b9157a 0x232c042805907aa 0x19c098839510e6) (w 0x3574377839b16f6 0x32cc2f640218042 0x341cc87ee8063 0x612029c00b0006)) (q (w 0x233a02ac1890146 0x346202cc39b0716 0xbac0fe406781e6 0xe2463c407187aa) (w 0xdb41cd80710202 0x841b383711a3a 0xb9c48f40218216 0x1c6010810b0732))))) (q (q (q (q (w 0x28e07980e31001 0x1c4052c39b11c9 0x2592038c10b0042 0x42c01080710716) (w 0x86085802109c6 0x2152038c21b10f1 0x2b65f1833913b6 0x239a061c9db11f1)) (q (w 0x2dec0108399015a 0x15a42b18a5c815b 0x8454588da818b 0x2802088c0ad0736) (w 0x239a089c14516d6 0x2b408888c7072e 0xa4c61e828e815b 0x49e32b89b48223))) (q (q (w 0x2a6c01089d7125d 0x8447c80ad07ca 0x356a0c8ca8b0313 0x1a1427441b78cca) (w 0xa8c16241bd89d6 0xb60398035005a 0x3dc25984b11815 0x4c455182ab02e6)) (q (w 0x6440c480ad07ca 0xd669b819116b6 0x60a056cb031361 0x3a72015c02f0056) (w 0x4a20c4c1e308d6 0xd6c6004129833e 0x242c10888ee8323 0x10c0ac41c792ea)))) (q (q (q (w 0x18941258a0682b3 0x73e4f889ed0cf2 0x214c70e8d4f1809 0xbf403441e393e2) (w 0x7b628a8dac80d3 0x88448580f71c69 0x7ce01780e7106e 0x24920fec6b308d9)) (q (w 0x2146ac41ff8a6a 0xbc11c823d03fe 0x88c41b423983e6 0xbc29a864b01ca) (w 0x8e611c81f3124a 0x8e2127c0bb07a5 0x8446242399516 0xdfa13dc10b1372))) (q (q (w 0x3446b74291854a 0xa961d38c408527 0x11b215cc6371745 0x277c40384db0d62) (w 0x18a414f8e7e85cf 0xa8c46a82c885d7 0xc2e45a8bb485f3 0x754189ce63130d)) (q (w 0x1d40368073116a 0x15ec27c41d5810a 0xd2604288a88637 0x1bbc1bf80af0e2d) (w 0x3254119805286a7 0x151435f819113d2 0xe0c33f846708e6 0xbc52c8da90dde)))))))) (q (q (q (q (q (q (q (w 0x296a029c33b0672 0x10403f808703d6 0x14c0fc8c950086 0x296419c833b005e) (w 0x17fc1f28deb1b52 0x194c37c40538dde 0x296462941918dbe 0x23421adc33b0672)) (q (w 0xd6c48583a11b52 0xc1417b8a4086b7 0xd76657863c85ef 0x8e619d82390671) (w 0xd9e6f88d1111dd 0x277c67f80d50b5d 0x1fac3f1874b0f3e 0x210c1dc83b70386))) (q (q (w 0x12e412d810d0fca 0x155436286dd0af6 0x5c60d0817086db 0xa4a1b8c0bb0701) (w 0x1fec09043898836 0x188c5948c44874b 0xd3a1d3c2ff0b96 0x137a1d4c6b70f3e)) (q (w 0x1be442780d10e72 0x92c1d443ab8abe 0x19945f843a98b96 0x47455643ad8cce) (w 0xf6e3748cde87b3 0x182a1f7c3050509 0x139a124c67b0492 0x24008840b081e)))) (q (q (q (w 0x4aa203c4750026 0x78445a412b8172 0x140a20dc3ff07f2 0x1cfa21bc4cb022e) (w 0xb6413a801b012a 0xcdc0a381450142 0x1e4c39d8ea3069e 0xbfc3ea87df13da)) (q (w 0x6e08680d7063a 0x3a7204ac1071a61 0x132427f85890b1e 0x1cc0b5883688eb) (w 0x2cac042818b030a 0x11de6ac864b010a 0x13d427981070375 0x12be38f89f688f7))) (q (q (w 0x12c61cf8c1d126d 0x12ce37986f1110d 0x1c62262c2eb030d 0x1cc6e744cf8e42) (w 0x207c0728c1689bf 0x77c2b2808509be 0x1edc48e88e312c6 0x138e1ce839f071a)) (q (w 0x2a5c67c8c7b103d 0x88440f44f997c6 0x8446144fb8462 0x13f607b80eb136e) (w 0x141619f80ef103d 0xce452c84fb1239 0x29b461a4529872e 0x2964017814f103e))))) (q (q (q (q (w 0x25da0a7c3390676 0x230a29bc9cd0216 0x1516299851d17aa 0x1c8c4e6861312ed) (w 0xe3c4b145478e3e 0x42c4bb8a6f071f 0x291435f870b139a 0x7dc0fd827d0986)) (q (w 0x13ec40f891d197a 0x276c51580f111c6 0x3c619c833b005e 0x258c13ec3911239) (w 0x2e461a8aa113ae 0xce419d802f01f6 0x24722a9c17301e2 0x296427d85718742))) (q (q (w 0x34222a9c3390aa6 0x272474785110cae 0x36a41378bad1186 0x154c4718abf19f2) (w 0x3c44db833b0dba 0x33e45f1879c8aa7 0x53c19d833911c6 0xa2c61a45878da6)) (q (w 0x5cc07d80b906b2 0x1b44369814f0b0e 0x3c419c833b005e 0x151c2a989c4829f) (w 0x26dc0a78721139a 0x14a4461414f81e2 0x25dc27e802111c6 0xcec07889b7029e)))) (q (q (q (w 0x53e07c881e81e3 0x155c145c7d90749 0x23dc4e28bd5074b 0x14a64df889f0366) (w 0x27145ea81bf0749 0x74473d43a5937e 0x3ac0b7808b0102 0xdf410f84fb0de6)) (q (w 0xcec017881f03f2 0x67473d45538672 0x5be0b7808b0102 0x161e67e87231389) (w 0x1a844e280db1055 0x104c24884a5095a 0xbd4747866b0b0e 0x5f44db83fb07ee))) (q (q (w 0x5bc4ed817502f6 0x198c1be85531186 0x272448e821f03f2 0x1b6c62c84fb103e) (w 0xce419d802f018e 0xa9a06dc6f30966 0x7a20b7c2b305be 0xa9c041808b0e46)) (q (w 0x23dc682846082fb 0x227c0be829f0a52 0x273437886f30d76 0xfe446189b70dde) (w 0x33e41be816f07ee 0x28ac5f180bb0172 0x1bc406d800f01be 0x33e206dc33b0672)))))) (q (q (q (q (q (w 0x5be19d800f0726 0xce40b784fb04f9 0x273206dc0db12c6 0xe4c4b1416f8e42) (w 0x31645d6850482fb 0x3964536881e84fb 0x58c14e82b0854f 0x1cac3dc852500ca)) (q (w 0x38945fe87470f02 0x1a8420a867d0952 0x7246538e85172a 0xa9c4808e8f0caa) (w 0x214c3c188090ee2 0x2144425884d109e 0x1b7448e86f9108a 0x273410184fb0aaa))) (q (q (w 0xce45f189c50cae 0x227447185470e42 0x3c44a689a91322 0x26dc1fd83f705ea) (w 0x58429240658bc6 0x38945fe872b0f72 0x1a8433e84a9094e 0x7246538b9518c6)) (q (w 0x26a44c8889d0c4e 0x20244228853109e 0x1be442687711096 0x58632b855f0dba) (w 0x58448083110ae1 0x151c39089c5139a 0x19417a80f1129a 0x1964db83fb07ee)))) (q (q (q (w 0x58e1d084b11239 0x238c19c8be318b1 0x27240b1829d9392 0x3e419f406580ca) (w 0x207c07c833a82c7 0xdfc1c742b19456 0x24740fc88e305bf 0xac454b833913b6)) (q (w 0xb7a032c0db00ca 0x2a5c19c891d03f2 0x3e407b881f11c6 0xac619d8a2b01b6) (w 0x273216fc57b1399 0x3c44a681611a0e 0x7944e2853305fa 0x26dc48081d711c6))) (q (q (w 0x10221c7c0650562 0x1a4423684150a96 0x202468087ff0096 0x212c427873b0fb2) (w 0x144436e86f910a2 0x22740b7804b8aaa 0xda403281b31352 0xac44db80f1129a)) (q (w 0x12c38b89cc82df 0xfe4055831905ca 0x2274747865b02de 0x1940d980db1352) (w 0xaac15889b70bc6 0xe3c46183690422 0x36e48080f1129a 0x26fc5ea8b0f0525))))) (q (q (q (q (w 0x30c44e6416f8b32 0x2dbc23f8c8b0caa 0x1f844ef88070e36 0x1343af87610aea) (w 0x3a3c58881451872 0x143425c82f505ca 0x346c1fc8a73021a 0x238c06885471676)) (q (w 0x271447b81df059e 0xe3c461836901b6 0x3c44a6889f0422 0x26dc2f180650366) (w 0xfe206dc9010562 0x22c18681e90a8e 0xac44db80650106 0x1b5430f87488527))) (q (q (w 0x201c2a28c2d0d62 0x12a167c9c513be 0x273414085b10d2e 0x1b546838bd10c3e) (w 0x14740678bfb028a 0x5bc3b087770ff2 0x23dc4e28557059e 0x22740b980d10526)) (q (w 0x6cc4d48991113e 0x247415889b700ca 0x25341b4813101b6 0x238a149c90101e2) (w 0x144468d42cf89f2 0x2f7414942e58a1a 0xac44db82cf05ca 0x1412149c0db123a)))) (q (q (q (w 0xe3e52c8a9709f6 0x36c48e82931186 0x544129881e81b7 0x54619f80ef01be) (w 0x8b410f8a59103d 0x227c235830f02a2 0x7a20a8c0db00ca 0x22e04580830a8e)) (q (w 0x8b410f881f17c6 0x36c15889b700ca 0x5cc55f41e982a2 0xac44db80650116) (w 0xcfc0a880db04de 0xe92045c3f903d2 0x238c39089cd1ba2 0xfe4045862911ee))) (q (q (w 0xac44db8065113e 0x22e0a888c301b6 0x26ac4e68b710749 0x29ac4f381d311c6) (w 0x544461808b07ea 0x26dc032889f01b6 0x30544e440658562 0x30841d2408b80ca)) (q (w 0x26dc0458721139a 0x1944e4829d0562 0x151c57d408b8b32 0x26dc4e4808b138a) (w 0x9f2045c0650562 0x22c46180db94b2 0x2722032c0651392 0x23c40f408b81b6))))))) (q (q (q (q (q (q (w 0x29c6bb408f94da 0xffc17183190102 0x7943918b3b0a62 0x54658088c281b7) (w 0x26dc0b08da911c5 0x1c8459182fd139a 0x240406d89c502a2 0x29641c7891d011e)) (q (w 0x22c03280f1129a 0xf144e6408b9186 0x23e37186dd12c6 0x13ec54b814f067d) (w 0xb7c42140db9456 0x1f5448087e10f8e 0x26fc0b78bd506d2 0x2c0c4e280f1129a))) (q (q (w 0x2e2c45a817c829f 0x194045889f029e 0x53e06d89b7059e 0x2924687854f1ad5) (w 0x6fc3fc8857082a 0x27344e28e6f19fa 0x1c8425f87230cae 0xb94047855f029e)) (q (w 0xb3c06d89b701a2 0xf940788991113a 0x23e04580650746 0x22d4068c39112c5) (w 0x1b9a06dc89f0126 0x10540dc885717fa 0x33f42aa804b05ce 0xcec4db80c705ca)))) (q (q (q (w 0x26a44c8889d13b6 0x19f41b483390406 0x36c25f8c5b0cea 0xa9c747890105fa) (w 0x22c1d088e317c6 0x178c078894d0746 0x271439089cd0dba 0x24741f2865b0e46)) (q (w 0x1272025c065011e 0xa9c480836904b6 0x25341d088e317c6 0x34206dc0f11616) (w 0xe8c06d89cd078a 0x23c48e808b00ca 0x2c7c4e2408f8096 0x2722025c04b011e))) (q (q (w 0x2732047c04b1a42 0x26fc5398d0b04b6 0x24041b48c210c6a 0x23c4e28339045e) (w 0x1941d180f1129a 0x12e045804b1392 0x2c0a032c0c11201 0x149c683408b8e42)) (q (w 0x3461e28352811f 0x1be206dc0250161 0xdfa078c6e10a9a 0x13f43ad414f8d76) (w 0x12e19d804b12ee 0xbac14f81770591 0x12cc6a941518c52 0x1d445a881f02c3))))) (q (q (q (q (w 0x6120b7c06d00e6 0xf141fc417d9806 0x61426f8ac283cb 0x1cc17c41e9810a) (w 0x15a42b1881f110e 0x87e042889f1806 0x8b607a80e50765 0x238c025839f126d)) (q (w 0x128c0a24253845a 0x24dc1298e4a84fb 0xdbc03242538096 0x196461804b126e) (w 0x258c025838d126d 0x1d944df425384a6 0x195c5078d1f07c2 0x24dc4e686dd1392))) (q (q (w 0x1f646da42938096 0x3084149429d9c2e 0xa744df8065054f 0x844bb8721139a) (w 0x24dc12989b71186 0x3a41d942b18096 0x258c48e88e301ba 0x24dc1c6839d073e)) (q (w 0xac615882cf8096 0x269c4a642df9602 0x36d414e801b139a 0x25dc28889a9113e) (w 0x26dc1ce891d0042 0x22d214ec04b126e 0xb961ff83fb062a 0xff2173c17505d5)))) (q (q (q (w 0x3fc4bd802f1766 0xb9c05d816902f6 0x58407f40bb81fa 0x1b40398075116a) (w 0x258c48e80bb098a 0x24dc44f838d073a 0x25dc02580fd0562 0x26dc16f88c30042)) (q (w 0x147c5b940fd84a6 0x2904038864e82c3 0x195c56f417b8e62 0x8a440542538aaa) (w 0x18428f815c8563 0x12c76242df83ae 0x5a44bd83f6861f 0x75c5ae8185116a))) (q (q (w 0xe744718963123a 0x24dc44f839f071a 0x75c56b43198096 0xefc4ac8bcb022a) (w 0xc6208aca6f1542 0x1a9a18cc30f01fa 0xb1411a8229029e 0x18a4693829f103e)) (q (w 0x7a40ea83f307ea 0x7a6042804b113e 0xfd431482351cc9 0x227c693818b103e) (w 0x227c0b74353810a 0xd4c149416f810a 0x24740f489b702de 0xe341ce88e312c6)))))) (q (q (q (q (q (w 0x24dc1878721073e 0x19446180fd0096 0x22d41fc41e98632 0x62c0ce81db12f6) (w 0x258c48e816f098a 0xe7c1c6839d11c6 0x12c49b889f0f6e 0xbaa07ec1e901fa)) (q (w 0x258c48e82e502f2 0xe7c1c6839d11c6 0x12c49b889f0f6e 0x1ce45a141e981fa) (w 0x213c406812c8527 0x12a418286a0825b 0xd4e1df837e8633 0x26fa1c7c2350bf5))) (q (q (w 0x26dc390829d054e 0xe7c47181e9043e 0xe344b1839d123a 0x3f4187804b126e) (w 0x19a414e85aa854f 0x238c2cc84d116da 0x12340258937073e 0x253214ec0fd054e)) (q (w 0xe8c1df850f19b6 0x13ac2618155137e 0x227c3908527139a 0x8b40f4804b126e) (w 0x191446a82c51b5e 0x26dc2b18c03110e 0x5bc153848d053a 0x238c4b1891d010a)))) (q (q (q (w 0x227c1cf838d073a 0x3f4187804b126e 0x1214058809083d3 0xb342b5829f004a) (w 0x3f42cc821f0592 0x87e44f897b02de 0xa8c16280251109 0x25644bd848d110e)) (q (w 0x207c10f8b93113e 0x16645e1808502d6 0x24740b781830a7e 0x75c1c68963073a) (w 0xb3c07e839f11c6 0x3f602589370f6e 0x11aa0f4c1e91186 0x18408e816114fa))) (q (q (w 0x7a407e8064843f 0x1c8c38f853680cb 0x131207ec065138a 0x262a05dc18b0176) (w 0xff416288b5004a 0x221c08f82a311aa 0x5bc05d85670ac2 0x238c4b1891d03be)) (q (w 0xe7c1c6839d0f6e 0x12c49b889f09c6 0x2ee07e8065138a 0x1c5a025c04b1c61) (w 0x2be405d40fd8dde 0x1944e2804b12ee 0x19644788768097 0x11c02185131465))))) (q (q (q (q (w 0x47e2a48dde8177 0x35520b7c6351135 0x6439641e981a6 0x70c3d181450292) (w 0x222401b8823077a 0x18cc435422d9106 0x227c5c78b791ce2 0xd3c69986030ce2)) (q (w 0xedc1dc86b50d5a 0x15ec12d831b09ea 0x4ca14ec065021a 0x154404c41338386) (w 0x14cc01082ca854f 0x186c44f42cf9082 0x11c022861f0c4a 0x1f2c42c829c861f))) (q (q (w 0x20541b4873b0f3e 0x224c165881b1032 0x14742998607002a 0x114c2e484ad0a12) (w 0x2c20f85f508a2 0x1b14020800d0006 0x92c4518679061e 0x11c022861b0096)) (q (w 0x19404484690d1a 0x80c19c8872853b 0x204c4038e271596 0xc3e032824b1c3a) (w 0x12c451829d1136 0x1a3402380450c36 0x5ba022c08908d2 0x227a0b7c8a3061e)))) (q (q (q (w 0x116022816f0c5e 0xea207ec3c501f9 0x34436d8955064a 0x18bc025868b1432) (w 0x34001800b0da2 0x1b2c39084670112 0x22c44984b9021a 0x11a4022806506d2)) (q (w 0x22c2968d068117 0x23c528408b808a 0x224043807f0116 0x1ae450c408b808a) (w 0x107c527868b0bea 0x226c6308d150c6a 0x11a423380890116 0x341a045c0450e42))) (q (q (w 0x22c431816f8a66 0x327c0f54045808a 0x2b8a045c15b02b2 0x31c0e2871d0746) (w 0x1a2c086850f0d76 0x139c27780150b26 0x1214256862f1126 0x149c22784531466)) (q (w 0x10c0108a51083a 0x21c03f80470082 0x11a423380650112 0x34001800b1002) (w 0x195c2b941598216 0x21ca0f5c0650606 0x12c44d81eb0116 0x10c424862f0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x21c03f80470082 0xc0c0ac88630a66 0xc41b806506ca 0x37ac045c00d0016) (w 0xc0c400815910c6 0x11441b83650216 0x19400680030016 0x20046f58862808b)) (q (w 0xc420810b0042 0x21fa0acc00d0016 0x20020f5c1590db2 0x1da441b810b1d6e) (w 0x34001800b03d6 0x21220f5c04510d6 0x104001863b0a3a 0x7ac14ec07f008e))) (q (q (w 0x228a18dc04510d6 0xb2c0608d0b06da 0x212429385331082 0xdc18d88930c76) (w 0x11c02088831112 0x114435806500fe 0xc00581eb002a 0x149c16741eb801a)) (q (w 0x34001800b1092 0xb2e03f80470082 0x10c2958a9d1831 0xb3e043807f0082) (w 0x20dc01a8a6910c5 0x2c022886b03d6 0x113a022c00d0006 0x122c02380410a66)))) (q (q (q (w 0x7ae4318045090e 0x1b6c1d1832519b1 0x34438a871b12aa 0x92c2e58d0d1002) (w 0x226c08684b906d2 0x21ac045804b0d16 0x18d442088930b26 0x1474366863b0c5e)) (q (w 0x113c22885090a4e 0xc005801503d6 0x21c0238041001a 0x11a423380650112) (w 0x22e02284870916 0x11c020852d089d 0x22c02284870916 0x22e51c804a808b))) (q (q (w 0x10ea068c5ff04d1 0x175402541eb8bfe 0xc6e2ed804a84d3 0x12a1d2c5ff0d11) (w 0x186402543b38c2a 0x10ee30b804a87c3 0x12a230c61b0095 0x17fc136447f8c3a)) (q (w 0x12462ff868a84db 0x20f2133c5ff04cd 0x18b4025449d8bfe 0x12b6317804a8947) (w 0x12a258c6330095 0x1774025425d84ba 0x12fe308804a8967 0x12a21cc4390095))))) (q (q (q (q (w 0x97c025426384c6 0x138e548804a84bf 0x12a273cac90095 0x317c02544f997d6) (w 0x13f6615804a89f7 0x12a282cc610095 0x34ac025452599f6 0x14de624804a8a53)) (q (w 0x12a2a2ccb10095 0x363402545479b22 0xf3e1e7804a8a9f 0x12a2a9cc090095) (w 0x306c02545719532 0x16262ff8db68b0f 0x12a2c6c6470095 0x33a4025458f8d0e))) (q (q (w 0x16be521804a8b57 0x12a2d8c5ff1d1d 0x2f8402545b39922 0x16f65ce804a8b77) (w 0x12a2dfc5ff1795 0x57c02542f185e2 0xa5614a804a82bf 0x12a2e1cadb0095)) (q (w 0x17fc54345d594e2 0x1776354804a8bb7 0x12a2efc5ff14f1 0x17fc5e945e1989e) (w 0x17ee58e804a8beb 0x12a12ac2550095 0x17fc62646019642 0xa962ff82a48c07)))) (q (q (q (w 0x2ba025cad30095 0x17fc60740af8bfe 0x4562ff81148c0f 0x20dc08589e31001) (w 0x17fe001800d0016 0x34842ff460b9a0e 0x12b42a7862a8c1b 0x20043068817061e)) (q (w 0x1fcc02280470c16 0x14bc001800d0016 0x17fc39180430082 0x2002187c6d90087) (w 0x42c0ac883b095e 0x9bc1878837006a 0x34001800b0086 0x12d422740438a5a))) (q (q (w 0x11403f80470082 0x28411641598086 0x27441938329064a 0x27c439d834f031e) (w 0x2d143ea87df13da 0x172c686833b018e 0xda430f84ad0496 0x43436580210a22)) (q (w 0x19458488310972 0xc0068043002a 0x1fcc40b86d10016 0x1fc044808714a2) (w 0x305400680030016 0x10c428e8158845b 0x20bc5278003008a 0xc006800b045a)))))) (q (q (q (q (q (w 0x56431a8430845b 0x1140018533149a 0x2c001822d1076 0x18d453f4159801a) (w 0x14cc16584b5045b 0xc00580211076 0x1140238041001a 0x2240438a510086)) (q (w 0x8b4424430f80fe 0x12d402380410006 0x8b6022804300fe 0x20bc41d836906d9) (w 0x2004116851d0a66 0xdc18788370e42 0x5403288831112 0x34001800b0086))) (q (q (w 0x1fc044808714a2 0x3400587f302b2 0x1cd416741598006 0x2c40081590086) (w 0x20c2116c00d0006 0x12b42b98b0d17ba 0x20dc16583030cae 0x1fcc1b488010e42)) (q (w 0x205c021883b00ca 0x11c0ac822d0382 0x3594001800d0016 0x1d5c70e422d82b2) (w 0x2d2431a885b102e 0x10412586791092 0x1b2c3f9807f008e 0x20bc2bd852700ca)))) (q (q (q (w 0x10c00a81590176 0x340058003045a 0x2ec25688488177 0x10400181590a4e) (w 0x2ee021807f008e 0x20dc53180351075 0x9bc00680030016 0xdb452841598176)) (q (w 0x30414e8a8b105e 0x1fc4418889006e 0x540328089010e 0x20ec68588010086) (w 0x2c00180bb02b2 0x14cc22a4003801a 0x1fc25a80470082 0x18ec00180450086))) (q (q (w 0x4e428140038176 0x3617e869a8017 0x11c433780030e9d 0xc400846508de) (w 0x13fa01bc10b0716 0x1b342c340418a26 0x15fc64485ac8087 0x24ec1e888cc808b)) (q (w 0xdec0028090808f 0x1cf416689d5053e 0x1cc0b4817912f6 0x160018485091a) (w 0x17e2032c4350ba5 0xb203fc2690946 0xcc013866b12f6 0x9e00180f5085e))))) (q (q (q (q (w 0x22d2016c0030121 0xc47640338006 0x2260018ad4810f 0x24b2048c003159d) (w 0xc4a140bb8006 0x56600189588273 0x2352116c00308c9 0xc207429d8006)) (q (w 0xb3e00184708597 0x11ba187c0031505 0xc208437b8006 0x102e001840a87a3) (w 0x263a207c00312f5 0xc64a44118006 0x10c6001899e885f 0x358a227c0031345))) (q (q (w 0xc31444658006 0x11c600189aa88df 0x27ea257c0030eb1 0xc1e644ff8006) (w 0x14be0018a6a879b 0xa522d6c0031609 0xc23542958006 0x174e0018cb688d7)) (q (w 0x9e20aac00302a9 0xc1d842798006 0x17fe0018dc28763 0x106a088c0030221) (w 0xc6d7441b8006 0x72e00181ca8c17 0xbaa0eac00303a9 0xc18542eb8006)))) (q (q (q (w 0xbe600182f88617 0x13120c4c0030311 0xc0a844c58006 0xb9600182e482a3) (w 0x452173c00305cd 0xc10f41158006 0x87e633830a8007 0x3c15080850cfd)) (q (w 0x106c0e8840e8617 0x1343a841d185ca 0x1cdc3e1887b09c2 0x1e243c7843513e2) (w 0x311c3bd810d0212 0xbfc06b89830fae 0x92c2e58361063a 0xb4c04b804e8837))) (q (q (w 0xfb40cb8ad909c2 0xd8418e82ff069e 0x2ac016404f8496 0x38ac1fd82e1033e) (w 0x19c40064097877e 0x20141978834801b 0xcd42f840ab85fe 0x31c19d89330156)) (q (w 0x154a055c65709ba 0x106a0cfc51d1762 0x14cc30042e18c4e 0xfc408c852e87db) (w 0x90c636834a8233 0x17c6019838089bb 0x58a306c4330c09 0x58e515801517f2))))))) (q (q (q (q (q (q (w 0x10da307c51309c5 0x12b436844378872 0xd613780348c23 0x70230ac1eb0381) (w 0x151461081eb14ce 0x1b5230bc5270262 0x186e2938619895a 0x341c4b989db1b01)) (q (w 0x23f453681628c3b 0xcec54b8de082c7 0x271c0b183071232 0x186c30b89c30c3a) (w 0x1f3c1f541638a4e 0x359c19c46178abe 0x26ec1f587db13c2 0x26cc73088df1ba2))) (q (q (w 0x270a1f5c8fd02c6 0xfae47e83eb162e 0x175403f84130755 0x142473088df045e) (w 0x151c31886dd0b66 0x26cc01088fd07d6 0x185c4dd43ab82c6 0x270c32b85d58aa6)) (q (w 0x151c31886dd0756 0x23f473088df07d6 0xeae0b189b30042 0xfae0b185d51365) (w 0x2ac06a80cb0811 0x157439c855114c2 0x3a14425880d0df2 0x189c44a89a11a02)))) (q (q (q (w 0x26cc25c86570756 0x173423140ab82c6 0x2464006843a8197 0x33442598a9703ee) (w 0xeac313882d0676 0x195c1f58339095a 0x11ec2c080ca801b 0x344048ca708da)) (q (w 0x189c44a89891342 0x12e4390899b0756 0x36cc0558415082e 0x18c42a989bb0262) (w 0x195c19c82030c22 0x58c4d9802112e6 0x133404e8142801b 0x1a6c35083b51b32))) (q (q (w 0x1db444a82f702ce 0x2764d089890f9a 0x2742c1819516bd 0x1acc4ee8107016e) (w 0x11b4327855109ae 0x1dc442c812d194e 0x28543e5873b100e 0x343f587e30fce)) (q (w 0x12e40558417082a 0x154c4dd899b1b66 0x80c30886310e42 0x26244d083eb0672) (w 0xeac3138131112a 0x26cc01089730cae 0x12bc1fd400d82c6 0x163c1e288f307f2))))) (q (q (q (q (w 0x1b8c4e385850202 0x25cc00686db0dba 0x360b189b30042 0x1c5c0fc82b316d1) (w 0xf14494809d87f2 0x1b6c37181010672 0x24a4377809c8157 0x181a04ec339078a)) (q (w 0x22438c871b0dd6 0xbd41f38919061a 0xfe41fd83690496 0x2c0c4dd408982ca) (w 0xda41928add0972 0xe8c1e589491526 0x3404e81010112 0x271c2c280ab0756))) (q (q (w 0x58c4d9802112e6 0xeac00683070113 0x2a5c0b98794816f 0x195c53d8e268197) (w 0x32c46f855f0406 0x22436e80b71232 0xce40b189b3001a 0xcec71c8c9a801b)) (q (w 0x344e18bad0672 0x22631a8d0a801b 0x40205bca69117d 0x3bc19d40cb8722) (w 0x246206ac00d117e 0x36a454b88df0742 0x22fc52c80d5002a 0x5a4262400d801a)))) (q (q (q (w 0x35614e840f056a 0x33445eb8dcd164d 0x2140ed818b098a 0x41e46f803300da) (w 0x322a0a1c88b1519 0x15d46c985010a12 0x1c0c37c81991376 0x212c1a68b3316be)) (q (w 0x2f44f688530e72 0x1e243c8878d0172 0x80c0178337002a 0x1b743628989112a) (w 0x58e1b1831d018e 0x214c60282690d7d 0x19a437c853b108a 0x33d4326848d1726))) (q (q (w 0x2db40a1837702c6 0x373449988bf1366 0x25241d18cd117ae 0x1b740198093077e) (w 0x237c04283c5138e 0x21120a1c1070a92 0xd8437c85bb05d2 0x23f413289330c86)) (q (w 0x20fc11482310012 0x545e2848f0c9a 0x2efc1ba89d50a7e 0x41c2a481430306) (w 0xf041d1808500da 0x76c1df89490786 0x271c36e88df0066 0xe7448c4143878a)))))) (q (q (q (q (q (w 0x5962ec83d082c7 0x115a0b3c24307c1 0xa520cac489090a 0x28f20ccc4b100c2) (w 0x99c1aa429583c2 0xa140268730869b 0x3449943759976 0x2da0b1c16306ef)) (q (w 0x21c0c240b7806a 0x540b58c0300aa 0xdda02ac163010a 0x5ac0be4087871a) (w 0x5dc158801482fb 0x21423782eb02d6 0x50c1fb42b182c6 0x21c4af82b107fe))) (q (q (w 0x2dc4b9831102e6 0x36f205bce5102c6 0x2dc1bb42b18872 0xeae1018d74816f) (w 0x257a1dac22b1ae9 0x22fc0b18159010e 0x25241b5897306de 0x23f4006893306c2)) (q (w 0x2b1472843eb816e 0xdbc45f836b07d6 0x3449980b711fa 0x60c17c8aae86d7) (w 0xcc18943eb82c6 0x214039806d002a 0xf041fc431382c6 0xb940e6846f081e)))) (q (q (q (w 0x73c414847c88c7 0x18943a88b410fa6 0x15d40d8447b8cf2 0x1dd40e78a570206) (w 0xa1623d804d050a 0x58c1668aeb0625 0x545c9868e88f7 0xb0c1be816b02da)) (q (w 0x21c4af80850576 0x1d418942c382c6 0xfc40a1431382c6 0x37b43c4414382c6) (w 0x2a844a48b3f021a 0x10cc2c485250252 0x1b5422885090a3a 0x21c4af80b711fa))) (q (q (w 0x35c17f861312e6 0x3449989b3117e 0x3af40cf88048253 0x4a425686cd1596) (w 0xb141bf80250d76 0x270c562829f002a 0x121c1fb84ff02d6 0x35426286670916)) (q (w 0x2eac7318b9314ba 0x1b7405b88fd0626 0x50c042800d1266 0x25cc0b9816308c6) (w 0x21c4af89b30c26 0x4a600689331ca2 0x34228c39f1265 0x84c103828488fb))))) (q (q (q (q (w 0xc745f7824b0ef6 0x18942df8a6f1292 0x23f44d08989112a 0x24cc36e836b016e) (w 0x63417a8143001a 0x60c5eb88bf018e 0xa7415a840f02d2 0x184c4b9846307ea)) (q (w 0x21c4af80851366 0xa1623e88df02c6 0x212c3bf880909f5 0x85425686f910a2) (w 0x13f44e186570c4e 0x15245b68e81050a 0x23f423d82f501aa 0x1b7437d836b016e))) (q (q (w 0x237c094800d1266 0x184c4b9847d02c6 0xa16043895f1366 0xfda23dc2b30539) (w 0xa14244c47b02a2 0x11f446f84630286 0x58c30989730252 0x4a6043895f1366)) (q (w 0x62c015800507d5 0xbc23d807302a2 0x1c842c7402b82c6 0x11bc4a488bf0836) (w 0xaec1618941158a 0x24cc4e186270056 0x22541018231046a 0x26cc05b88fd1342)))) (q (q (q (w 0x2edc3f8801507ca 0x271c3778163078a 0xae043895f0252 0x734237840f1cc9) (w 0xa1614e82c48287 0xa1414f82b709fd 0x1fc400a80730056 0x271c37783c5176e)) (q (w 0x21c4af81630252 0xb40b488f28577 0xa1414f82bb19ea 0x1fc400a80730056) (w 0x1bbc0b183c5176e 0x21c4af8129138e 0xac22888de8057 0x34758402b801a))) (q (q (w 0xae0158973001b 0x50a043c52b14a9 0x10a40c58055046a 0x58c0428dcd03aa) (w 0x11940db40558056 0x6de33883ba8253 0x2a22094c24f0251 0xa7416341d58946)) (q (w 0x300c151866508ca 0xac0b18055018a 0x90c182824680ab 0x298c21d84fb117e) (w 0x329c1b589a11312 0x195c05b88fd0c4e 0x1dfc404821d095a 0x214442589ed13e2)))))))) (q (q (q (q (q (q (w 0x1b745f786f9108a 0x85432b82ff06d6 0x2dc47e80551386 0x252418e80170a92) (w 0x190c32086f106a6 0xa8c14e80730592 0x540068973018a 0x237c042802b1806)) (q (w 0x58c1c6895f073e 0xf143908ba8802f 0x1cc1648017138e 0x300c1518015053a) (w 0x344b9802b018a 0x257c1cf88df010a 0x13b200bc163071a 0x544013829f029e))) (q (q (w 0x35426f81cd08de 0xc4c0a1817c804f 0x41c013823d002a 0x373402a801701aa) (w 0xe3446f895f010a 0x2dc0b1832b073e 0x3600689730056 0xdda00ac0f918f5)) (q (w 0x284711400d801a 0xae53388ee802f 0x25aa02ac5cb1021 0x1c8c05bc9ad0216) (w 0x41e58f80c58e3e 0x1520a7c6dd1495 0x18dc4d280558cae 0x126c24b84950c3e)))) (q (q (q (w 0x1c840a789ac82a3 0x35f44ce851d0dae 0xbfc288855501ae 0x126424d8497092a) (w 0x53c5458998829f 0x54600682ff02a2 0x18d44d28657074d 0x26620b1c49b092e)) (q (w 0x340b18a89029e 0x22dc083815111ea 0x53e1ca896a820f 0x297c4d24107820e) (w 0x53c3908a4c82a3 0x5420a7c10702c6 0x2d2442b88071596 0x126c17f814f135a))) (q (q (w 0x15da0a7c1070932 0x267400685550972 0x14ac29085311332 0x126424b84950a12) (w 0x29a447a41518daa 0x542083c107029e 0x53e08384b105fe 0x1fdc4d688530849)) (q (w 0x15544b58cc90e42 0x546062800d0042 0x25aa0b1ca891331 0x2a2211ec9ad0e42) (w 0x14440a842478962 0x34123899902a3 0x14b40064247818a 0x22dc1238546849f))))) (q (q (q (q (w 0x53e08382ff029e 0x126c24a86dd1459 0x1c841f642478932 0x189c12389ad0577) (w 0x25ac52f89a50cae 0x23d408382ff072a 0x41c256414f829e 0x54400642478da2)) (q (w 0x91c0b180c5818a 0x12b417f814f116e 0x10e41f04107820e 0x5462468d6c829f) (w 0x320b1c5230019 0x77c00642478e3e 0xb0e28c800c83bf 0x32189c7230019))) (q (q (w 0x16d4006436b8a62 0x7660ec800c86ef 0x321f5c5650019 0x162c00643ed8ace) (w 0x10962dc800c8837 0x32214c51b0019 0x1584006443b8b6e 0x74e0e9800c88a3)) (q (w 0x320f3c1e70019 0x16642b6400d8b8a 0x11f62cc859288cb 0x12d224cc5990b29) (w 0x16642b544af8b32 0x13362cc856e896b 0x62226bc5990e49 0xd8c75140838106)))) (q (q (q (w 0xf6e36283da8313 0x34f221bc51f086d 0x189412441a18342 0x276390809c8493) (w 0x10a12dc6cb04b5 0x195c09640438e42 0xea636483a8825b 0xdb200dc3630035)) (q (w 0x1b2415f423f847e 0x44e0df8112857f 0x1021b6c36b0da5 0x125402a40418872) (w 0x1b4a02ac49b092e 0x91c05b449582c6 0x1b042a940b78626 0x1862047c08f135a))) (q (q (w 0x276c46b44978d8e 0x165c047896b0736 0x1ec03c8077092e 0x24ac22e845b08b2) (w 0x152047c527020e 0x154c61089a50c46 0x23c2938a6711ea 0x1b5430f8054892f)) (q (w 0x149c30c808f0a4e 0x15145458614811f 0x4c424b808f1982 0x116403d807900ee) (w 0x1de293845d08b6 0x24ac03b8b23116d 0x1b1c02a4077820e 0x187c31a84ad134a)))))) (w 0x1e6581899d0da2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725355524),(1,968380035039043737),(2,547231461933678811951114969221),(4,128657491853445),(5,65289927305006456155340946),(6,9445732883617782431840),(8,128657491853459),(9,128657491853475),(10,117110136479877),(11,519997982211214556927826553360643860406292),(13,844301706370777187001479634969),(16,5704785945),(19,4462657533597784466687618230419589),(21,118760141226024),(22,11678236816),(24,114861087431616193937244196),(25,106115691405456),(26,11341930521),(27,89070240825409),(32,999917329072144486),(33,77682118004399246631510118),(34,7748752016770491319457928920629279),(35,6715348961458999623708),(37,1253478),(39,28319894875150207070693977752442600052751813623812),(40,1188972292932182020),(41,9408681750238260420673),(42,531481937547403343),(44,12483526721),(46,972863841443676305),(49,756688309946753156),(50,886463599936530901492832714787),(51,54710239747192787537592348),(52,10920927385987764789286),(55,869294795788623926),(56,119989614136321549866778630),(59,1744975),(60,2097231),(62,3791262811320206461029392480079714459777548292),(63,125907236061286),(65,139648782508177),(66,102815948365981),(67,15369674905),(68,17114636481),(69,17181745254),(70,869299193499590809),(72,131403519107230),(74,7951551351285401217082552576319507),(75,9445602263283992420503),(76,12544200351321898524692),(78,140200686084277),(80,84628054283738580041015316),(81,9371761230047985442942),(82,139648446742593),(84,70126147119328881896915096),(85,1153061705292882043),(86,140751716139092),(87,16040419431),(90,767558489734897463723427012627),(91,17247764559),(93,140200551866512),(95,117658147291287),(96,11342643257),(97,815243902067572776),(98,1157489981125156889),(101,1523757),(103,693273020434064477219677478917),(104,819747502366670951),(106,8117436689976502100125),(108,250091696476507745731731668997),(109,62870636617056572025176197),(120,208914457829467),(126,1153061708312879291),(128,1523770),(130,93696104703966974746763283),(133,1040449),(136,8560068465856641007774),(137,479164099986066680689821200067739160616980),(138,58337570702943275892023399),(140,77680605177708426292412569),(143,117112082432093),(144,106390158035981836828803097),(146,118210252169375),(147,125358553538644),(148,8671014675663671369877),(149,963870386017198229),(150,1927596172026126372),(151,963870386419851410),(153,7140101456227307312071546056654865),(155,810717758425079833),(156,106115691372688),(157,2068969203979851894350259825983492),(159,99517144924293),(161,58337570657902331346264204),(167,1044959372793659494),(168,1044961022464073892),(170,65289853522529363233710237),(172,7121285486199130292377),(175,130857052069990),(176,968374535937269896),(177,14564368480),(178,125909316288644),(179,1044959371652284455),(183,17114341529),(184,57733070791552625393418380),(189,32519571206851945155663202848094240698946925232134),(190,64382199755973277928030355),(196,11437373172956055117849),(199,11437260579666835849238),(200,208914390753372),(202,1044956624082018440),(204,869295344739098726),(207,15237978994261219033189),(208,12282241183),(210,869297544702009501),(218,9224335911641188589720),(219,34897455253722883552367432703341379125680617627654),(221,30830228135087779023470596),(222,70730610029136197289484436),(224,1031441425945133208),(227,8412580083309285474341),(228,1603336998385688581),(229,95668317429913),(231,124826276812106736150585366),(232,1153027620029702297),(233,106113677910112),(234,15369674854),(236,88521223381088),(238,95118695833658),(239,106113677893728),(241,15237834833443074924645),(242,1153061705292931248),(243,106113677795424),(244,93091014604860055328333829),(245,14362927207),(246,120960709206212),(247,564558693068900454946734325801),(248,49187399129987718734583328971937882120),(249,7859177766045600620608),(250,124825206662251983023669283),(254,13134568224769716854820),(255,105565197140032),(256,7896030721796440563864),(262,1026915284315185189),(268,1603338098971156525),(270,13208440770560342286377),(271,586854611130609299741358588037),(278,112710814679172),(284,117110874742848),(286,141295700533312),(287,2576106206328656382042405026865158),(288,1126006022265561242),(291,17249067104),(292,13208400238161615511593),(295,1777760),(296,479138676370731808349659148081957617999878),(297,114860497104276788676829204),(298,100616656568422),(299,1657439569220305000),(301,38386973832962032150175769),(302,100616656707686),(303,96218475946086),(304,7896030713000146174101),(305,100617059360870),(306,819750800968704162),(307,783718705347706983),(308,15369789542),(309,11806641322452408795184),(310,819750800901554279),(313,963874786144116888),(314,421996660355358394052522362193109764456468),(315,102816619552937),(316,8117540287063797440674),(317,139652205051969),(318,5679552590401665847153788717309972),(319,12147236888),(322,58337570657905630082474124),(324,116554944135252),(325,103065612032041606598361113),(328,1126029112211103907),(329,15827860408580403011604),(330,7969862727489610219665),(332,562195986370959680856852267883732960378914),(333,562195986046418829164042496053483441258531),(334,7121285482900595490973),(338,64684283614407446584533095),(339,1531273906991308820),(340,1657384043479703561),(343,38387896242223311598559273),(344,65289927304997658049028198),(348,1062975419295572137),(349,140200685805670),(351,421967250374600801396880600083942627999748),(353,14564384864),(357,116009349562500),(359,129203489095812),(367,7932969239342459592852),(368,17115859179574143443727028005953019910),(370,1153027620029702304),(371,7121285480700766822549),(372,1022615245954348383699785392169),(373,7121285480700766822554),(376,117109331009638),(379,2150158270771006118236879430336518),(380,71335294196275308827746444),(383,974901),(384,815242252061605928),(387,572013784303247401),(389,1126019766160826531),(391,8560262116790984835204),(393,17248559200),(395,1044941227764777105),(396,13577290084191100542993),(397,15772442726),(401,11363649242107258019859),(408,229256362557532),(409,1044961022798831685),(420,6899816456628497383448),(422,7010587002410225647719),(424,8412670144302153113621),(425,1126006022265561258),(429,105565264224320),(430,51512777764949011583034989241547694102),(431,864791196094234681),(435,864791188308697113),(437,14563876960),(438,17181122656),(440,1126004372997841043),(442,1814552549549953487026964233193374961482530781430680797190),(443,141302077005920),(445,120407396073604),(450,1044930232648343685),(451,140200283398310),(452,29319661241960341291900953),(455,8707894651363544899717),(466,139654017663079),(467,33249445000048515221987369),(468,2474709017821999043587487962570774),(469,96768365895717),(470,8744788135112649056320),(471,229256362500188),(472,71335072947936414997446813),(473,1071984269831225446),(474,1031421083302305945),(477,34897455101275552323140190044093742336648392548358),(486,1153061705292841117),(487,8449577159745693040742),(488,124805442584708),(489,129205167038618),(492,1148536115030319257),(493,1720444884026351671),(494,140200014782623),(495,972865490979594373),(496,1044959371652808806),(497,1144019321196298385),(499,31133566349607561010159654),(500,102762421346443917250895892),(501,121510330343520),(502,121509793472608),(503,89464347826474012186386440),(512,89070240825411),(515,8634067138275356352716),(516,250093812170447533423001124868),(517,108312768168068),(518,109412279795844),(519,106114751766686),(520,1153027619761266848),(524,1459212463857246212),(525,140202699579488),(530,141302076940384),(532,119311441272928),(533,4501460468129593729065),(534,1044961021390069893),(535,137449826304132),(536,140200685969568),(538,21878194247),(539,118207768846438),(540,14430036070),(541,121510598811744),(543,4685959440113609343012),(544,1049460773398134934),(545,15369314457),(546,2150175607069896720337866078683142),(551,1153061705292816544),(552,121510732996704),(559,125908847091925),(560,1071984267951915110),(561,1153027620029702301),(562,121510263226465),(565,106114550341785),(566,13134568224772870971428),(567,106114550341789),(568,140200686002345),(570,8080646800015084748953),(571,66498004349191171386900533),(573,7121285482900595450013),(574,1004422578033639521),(575,1071980969417031782),(577,70126110225840184721735812),(580,71333744656262318343364765),(583,995408229403304106),(584,131407344418919),(585,84630747620963331917135892),(586,17181614176),(588,1144036915529629793),(590,100067035111527),(591,12580931688989460824084),(592,125908511170713),(593,15638241382),(597,1513262256791060496),(598,1908838),(599,114912656490593),(600,15637749862),(601,15235047526),(602,995415378645057633),(607,131407277252710),(610,66498041364285305107202188),(614,995415378107793505),(615,1148555358832697534),(619,141304291393633),(622,6288024875186079984414876961792050),(623,8117526754271327133829),(624,732891939054745133107468615688),(625,972895731106103398),(627,118208641286246),(635,846786653429897556466059370521),(636,17181630566),(637,3969935579210123971389877215036028492678766628),(638,129757741351014),(639,869299193499730077),(642,129757741686886),(660,70126036357782601903390822),(663,106114751733918),(666,12886179893),(667,68626101361011614779427016810047397970),(670,121510733267131),(674,15369699430),(677,106390158035981287140532256),(679,17181614182),(681,1761382),(696,1062977070777794662),(697,32644797613767974376046633),(707,9371999959315773964390),(708,14564253799),(710,12282306662),(724,63477776684808270905388333564842147927),(725,1071980970692100198),(726,1126017016979013781),(727,842268249416818790),(728,125355600715879),(729,14496899174),(733,130857051668582),(734,999917878961684582),(735,94019519832167),(736,36876222431862009693937684),(737,15369183334),(739,106115154362426),(745,129757741351058),(749,963875881360351296),(750,963870936511217766),(751,1026938370771443812),(752,70126036357782601903415398),(754,118759336214580),(756,13208400242012188368963),(759,107598235323386772274356229),(760,1126006022265323664),(762,9224227823600595697767),(765,104465886945382),(767,8117540287063797285021),(768,17181638758),(769,64684541954404417384153191),(773,108312969625746),(774,108206203191135883687157858),(775,968391031967105126),(776,2097254),(779,4501491990579346907161),(780,1769574),(781,1744998),(792,141295700672576),(799,4605269957576641661647759859619637851299495942),(805,12886310965),(807,1603340298196131876),(812,7971868418978875625020946746196004),(825,61146678563865986124268795509522808838),(827,13577290085840837795881),(832,7896021708000048857174),(833,13503584176538450182190),(840,12544200349672429264915),(841,4685909894469522219057),(842,6678451021395374866456),(894,99517413400709),(900,103367511432038939215175702),(902,8191340772506908188829),(915,25390246427773483714920452),(917,14499438098204019703812),(918,14647012050793696116740),(919,1582191373794258791636246970105860),(920,14610172612439680614406),(922,140202028310681),(923,3481897),(924,3514709),(925,3547417),(926,61963942288379895728021637),(927,23575750763100529028571140),(928,1193500085842386948),(933,14462598659850004201478),(936,15089787958356128956422),(937,15385134061506068627506),(938,15532708014095745040434),(939,3481959),(942,1053967671761666148),(947,120960709206164),(949,94569342091308),(951,963875885588340800),(952,3481969),(956,3449129),(959,3547433),(960,3219755),(962,1582186420220897410657437207363590),(966,3449141),(969,3547445),(972,6678424000347366588444),(975,3547447),(979,89070240825351),(985,3547457),(988,14499618272979467206722),(989,3252549),(992,3252551),(996,14610298737421724516418),(997,3514711),(1003,11363446581224343371796),(1004,3449173),(1006,1482773),(1008,3383639),(1014,1053962173263577112),(1015,774708206148550700),(1017,756693807639068712),(1023,3514721),(1024,1144003375592931454),(1027,3416421),(1028,3449189),(1029,6899870508621260685452),(1035,1026909785281298532),(1038,729668911339962396),(1041,2555776748051376657561661292544006),(1047,963859390498111574),(1048,810737003167514676),(1050,15237560108916392214578),(1051,864780198695960640),(1052,819744202422255670),(1053,729666712316706840),(1056,954852191243370580),(1057,12617996332616766644249),(1059,36876222431866958167867472),(1065,3383679),(1066,7822234731705210650708),(1075,11437260579666835972134),(1079,11437260579666835972118),(1088,8412471988114417819676),(1090,527417468764034219185229938824),(1132,1053962173263609884),(1145,140200686084250),(1161,100616119697552),(1193,8032705742153564118512365650313222),(1195,7969817686545936883848),(1198,117660227125301),(1214,14647012061241271173124),(1215,986394433817075869),(1219,8043699254927503499411),(1225,7932969250889076678816),(1239,137454658732236),(1255,12081004603),(1256,13208337187768711438383),(1257,93091014735466093991051269),(1259,12148121769),(1260,3416373),(1261,14295670941),(1262,2150158270771006118228631549427716),(1263,3416405),(1264,3481957),(1269,1026915284316102803),(1270,3383607),(1271,255035295425001064963810598944),(1272,3383655),(1273,2941285),(1274,137454121869459),(1275,17181614233),(1276,3416445),(1278,8449590665596907053196),(1279,869299193298362528),(1281,314473646200945482228935876656),(1283,7261870194180952373614738944606230),(1285,92919202234396),(1287,302090014161813569120965525529),(1288,122060220833990),(1289,137454121869525),(1290,3449175),(1291,729669461565677620),(1295,14094316844858177667182),(1297,100065961246871),(1298,12147957825),(1299,96717644530288697490612249),(1300,3137893),(1301,14295670931),(1302,314473646569911892749279019088),(1303,38387896264763852340985897),(1304,202868083490908),(1306,1067479020399337635),(1311,4685950429615417294919),(1314,17181630677),(1315,89767095790219430734381078),(1319,17181745367),(1322,1876184),(1323,15237582619218283315238),(1324,12147957907),(1327,1876121),(1329,1900697),(1330,990912329042010260),(1331,1769641),(1332,1384601),(1334,12148088995),(1335,106115422937254),(1338,6896781864114308599321605406228500),(1339,75565759788164616927101080),(1346,9445881521099196866743),(1348,1900757),(1349,1745065),(1351,819750800968704165),(1355,12148121763),(1357,116561118134325),(1359,257522056795314166893839196185),(1360,106115422937238),(1363,1153061708312830135),(1365,17181253785),(1368,116560715481141),(1372,1126002723462176941),(1373,13577375654783514107984),(1379,986392784549421203),(1381,1603338098971156521),(1382,125906966986816),(1384,8412530538214551486492),(1387,7010605014608906477714),(1391,114860497135799237289353236),(1392,118209782268057),(1394,1044961022799282309),(1395,3514649),(1396,119859250946199),(1397,8707786537483153735837),(1398,732891937394506636878170759173),(1400,1062977070778040525),(1402,139652339515511),(1403,118210252169369),(1408,2097305),(1409,2097367),(1414,267426182051991750787713015844),(1419,15369412777),(1420,139649520484405),(1421,12544457057050414456914),(1425,14295670937),(1426,1612358492500041798),(1430,1031448572636504228),(1432,869297543829512349),(1434,702645111263830040),(1435,89466672332408328712167432),(1436,13208400238713586335751),(1438,122060220809366),(1439,11363649243207575085076),(1440,1582191373794443236556237485244420),(1441,12544339963460102823956),(1442,12544222867670566584340),(1443,108864805871769),(1445,999917328870326409),(1446,93696104703966975753502742),(1448,139650862661685),(1449,128103306002456),(1450,729669461565677652),(1451,89464237146016167670128678),(1452,95668116070537),(1455,1720444884563509310),(1457,1044931881915957393),(1458,8043699253277296402579),(1459,6899875012220888047756),(1467,104465886863513),(1469,12081004609),(1471,64079451742694310860136532),(1472,1044956624082018502),(1473,12618536781614682906631),(1474,12544200349122673451028),(1475,1044961014946766885),(1476,1603340847951945795),(1478,6383294111765882896529),(1479,459406197741830160),(1480,12618144956902162473030),(1483,117108189233176),(1484,311984466277949303550063656966),(1485,972865490710093845),(1487,886403455877005073690317479977),(1490,105564458369088),(1491,12483526709),(1493,129205368479917),(1494,15369412771),(1496,1022603762377029074486142230629),(1499,1126004372998037667),(1501,118210252169363),(1502,1130524467246309524),(1504,108203214782563847118823462),(1505,6899798442230055862412),(1507,117659959255191),(1508,415961757322706005379592093700),(1510,3023145),(1511,267426182051991750787713048617),(1521,12147990675),(1524,17181769943),(1527,38387896030550280485855273),(1528,1053962173263904832),(1530,12544200349672429494291),(1531,732891937394475107832152924165),(1533,693275741697817789794676277265),(1534,2576128492272046993798200480104454),(1535,1900759),(1538,1720444884832018494),(1542,1657456061760471088),(1545,7895778487776479715407),(1546,2097381),(1550,15369412781),(1551,12147990661),(1552,1876183),(1553,4685936897923196837929),(1554,954852741670437013),(1555,864791196093325353),(1559,864790644794064940),(1563,15385071003414905503780),(1565,14093884494345342271571),(1567,963857191877664917),(1569,13134550210374361522217),(1570,13134568225872584024105),(1573,10330573028832560971783),(1576,128105990373440),(1578,116555078352980),(1579,115460237764688776348024891),(1582,70126110225840184721973384),(1585,13577375654233758277680),(1586,12544222869320035377172),(1588,1720444884832018526),(1589,7822230224806176006290),(1592,108207679151342560238952546),(1595,815243902067245096),(1597,99517413359749),(1598,99517413433477),(1599,14130755464493819117618),(1602,519972560624343499848986184128841321152518),(1606,13208364209366676987945),(1607,1720480069539807335),(1611,943348697831724533325943808089),(1614,500913923142756399646360110374221294845958),(1615,815240603533221912),(1616,89464347826477860678582277),(1619,13134568226422339739683),(1620,871613163358842744930745098265),(1621,118479416146543790589607942),(1622,105564659392553),(1625,208914457845852),(1628,421969742677092898114105378711087295365124),(1631,7859042644861767557144),(1634,202317388120143),(1637,125906228445212),(1638,208915397312589),(1641,140200686051478),(1643,14093884496544902504510),(1648,12886376507),(1650,102765373127239085037625426),(1651,2576168112700718225402093925802073),(1653,815240603533221972),(1654,693273020434064473370916978693),(1655,12986944727638819987479),(1657,2941239),(1658,8707732492637753811089),(1662,36876222431862008754413588),(1665,128105185067060),(1667,17114529985),(1668,448171170443771055517668671573),(1669,17114661057),(1671,1585320400852819985),(1676,6678496062888065990684),(1678,100059920670745),(1679,628927946120347834038656606233),(1682,38386973832974676332322838),(1686,12544601172238423203865),(1687,628940037776913478527738871934),(1689,14093884496544365551703),(1692,2892057),(1693,9371761230047717007486),(1695,125906229297285),(1696,1032469801304868079467978063892),(1698,1764762774112797123438590556241924),(1699,93998336402091954315771942),(1700,3991994022093162792976291258330381132134219782),(1701,583960435153454624953173952919534204821524),(1702,1144042962843959422),(1705,1126004372997906579),(1707,1153061709118038183),(1708,1573050),(1711,1031443076219551892),(1712,117112082825364),(1714,2097365),(1716,886400735498763035597200678959),(1719,693275741660924309344107044884),(1720,3991974965117418967746239495816759563348213764),(1721,12986944725439595782176),(1722,96768365985945),(1727,140202699317407),(1729,139650124816510),(1730,106115020169342),(1731,7969952812676565639318),(1732,7822230218758794944644),(1735,13577299091390623776813),(1738,2097321),(1739,12148121733),(1740,314470320990737138909272211462),(1741,103370499912668569821437974),(1744,819754099502686233),(1745,116558702215233),(1747,14093884494345342271579),(1748,12147990681),(1749,774702702617002024),(1750,990910679707459780),(1752,103367511432038939215175750),(1754,12544222867120810532889),(1757,819742003801809045),(1760,7896071203610115440665),(1762,13208400242012121243686),(1763,15369699497),(1764,534854781218009700555769921681),(1765,1044931881914916901),(1768,1761449),(1769,7822234727855845703745),(1771,1715941285204647998),(1772,1603340847884836900),(1774,1031421083302305958),(1775,120960574963860),(1778,628927946120316308841265012761),(1779,1657381293090267177),(1780,1523765),(1785,31133566511759140512366612),(1786,572013784303632422),(1787,1876181),(1788,65304613132084922887887386868919091204),(1789,118780098020886115820675078),(1803,1891581668994244693),(1805,92918933798936),(1806,1612358492500041766),(1810,65139919988403118505392991128179048454),(1811,195719982784548),(1814,7969714099905545527432),(1815,139653614125156),(1822,105563585773627),(1824,9371765743541136334873),(1825,98967388602420),(1834,954862637341638700),(1841,120409275457693),(1847,15385070996816963215380),(1848,693275741697817789794676293649),(1851,12544222867670566469652),(1852,100062403936310),(1854,972894631594532997),(1856,139654017663153),(1859,125356405981249),(1865,11437427216151650689062),(1866,129207784587451),(1868,959366238043398301),(1879,810740296265924657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2461390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c3518a311989 0x18d425689a500aa 0x1e405b85550c3e 0x8f202ac0771332) (w 0x142428e80211826 0x1a8c53186d5116e 0x15403c80771332 0x31453188b680f7)) (q (w 0x266403c805500f6 0x84485405580ee 0x2a5c41d40779152 0x3ac01080f301c6) (w 0xd6203cc0eb00ee 0x52c081809b166e 0x1dfc39d804d028e 0x1e454b883680f7))) (q (q (w 0x38c07980eb00ee 0x195c3138d0880f3 0x5cc665891b011f 0x26e07588a90a22) (w 0x31a205bc06d0065 0x7dc13340c58af6 0x51e02a873e820f 0x2e620b9c0551681)) (q (w 0x154398423d80aa 0x116e02a87c888b3 0x1d4222ec0550e95 0x1543dc449780aa) (w 0x146602a86588937 0x1f228dc0551955 0x15465c407d80aa 0x148e02a8d488a3f)))) (q (q (q (w 0x3512292c0551ae1 0x154411452b80aa 0x14c602a872e8a5b 0x1e122a3c0551c49) (w 0x154204455180aa 0xafe02a82be8813 0xbda2aec05513b9 0x15400d42f780aa)) (q (w 0x8fe02a823e8037 0xb820bdc05502f5 0x15402742e180aa 0x15602a8374809f) (w 0x116a028c74100a1 0x1021bac4190f76 0x7e430540418986 0x62c0b58b7e83f3))) (q (q (w 0x10665aa8085030a 0xb941fc81e70065 0x14cc25684568ac3 0xbfc52384e08acb) (w 0xefc0974567863a 0x5741bb842907f6 0x31ec420437782a6 0x25bc6d18ceb02d6)) (q (w 0x1bbc2a1830b013a 0x15ae08589b88853 0x15ac4b7840f0ac1 0x150c0d484290932) (w 0x215c2ad83ae8353 0x118c4da8b5f11b6 0x15d436e8c1d0ac2 0x1b140d7840f0746))))) (q (q (q (q (w 0x23cc4dc83bf128a 0x79c01643af8352 0xdf414f82e503a6 0xb920e9c1a9075e) (w 0x1bcc0e984990346 0x6a447983af0702 0x79e2b5896e83a7 0xa844b78dd30675)) (q (w 0x6a40f386ef0706 0x33ac5c641a983a6 0x79e52c884083a7 0x1ecc0b5826b03a5) (w 0x1a6c1cd883311b6 0x26d43138303024e 0x8c411982211082 0x2ec1d187150ce2))) (q (q (w 0x1c641ea894506ca 0x275c47c81a90dde 0x6a619c809d12de 0x68420741d38ad6) (w 0x6861df82e507f2 0xacc207819d06f9 0x25bc19c82e507f2 0x96c056419d83a6)) (q (w 0x275c47c856106d2 0x74c4b781a1128a 0xf0c20781a91372 0x74c4b7819d0746) (w 0x74c4b781d11176 0x119c2398668815b 0x68637e81e6833b 0x256c5f1839311b5)))) (q (q (q (w 0x365c42040ad815a 0xfe2056ca97015a 0x6a61e583dd081e 0x12a0e9c24f0da5) (w 0x93c36b405380a6 0x2f3a135c63b03cf 0x2c0c100894506d2 0x23e417e89b50cb6)) (q (w 0x22ec11d81f7122a 0xcec0178b0101f6 0x3654056833913d6 0xdfa056c6d1095a) (w 0x305405643af8066 0xf7655588f8815b 0x1de40c78ca10a49 0x1ea43d689ed13e2))) (q (q (w 0x289c04986b3064e 0xd941d180bb13de 0x24e0e286250496 0x29ba0e2c0a10a59) (w 0x14a21b2caa718e2 0x37440044298d7a 0x20c489446381d2 0x9aa041c161023a)) (q (w 0x1341f7426b8626 0x149617f8b4c87df 0x296437e8a971001 0x85e10b8bf68ac3) (w 0x195c0968293141d 0x14442aa80d7042a 0x127c5a1429386de 0x155406b8a0f0d5e)))))) (q (q (q (q (q (w 0x1894291449f8a22 0x27040b983cf0cf6 0x147c00d82750142 0xbfc4ca88a1129e) (w 0x81c1b7826f01ae 0x308405f42758426 0x2d0c13a82411542 0x35c09886db0d56)) (q (w 0x922120c02112f2 0x1f0c0dc807d086a 0x14746a587d900fe 0x212c42784130002) (w 0x33f425b84bd1382 0x9042e08d1f0df2 0x80c1038213065a 0x204c3b08bfb093e))) (q (q (w 0x26544508e6f0f2e 0x14442aa80d705fe 0xdbc1cf88e5010a 0xe7448f838d12ca) (w 0x649c82931396 0xa8c4008ac71a99 0x2bac16682c700e6 0x158c6a641b9810a)) (q (w 0x1440042418ad2 0x5b46a6808502d6 0x9d629c8b3c800b 0x121424c8b4b0161) (w 0x270413a8d4d07da 0x1f5c3c489ed0312 0x2f405c88c51c82 0xbc49c880101ba)))) (q (q (q (w 0x253c0c180c70146 0xcc1e183bf00da 0x80c23d84890746 0x62600282eb010a) (w 0xfb414983b11395 0x6e4188890308ce 0x353213accf50066 0x118c46282751cc6)) (q (w 0xad40c180a31272 0x33d401981b906fa 0x9044dc80850312 0x37720c4c00505d6) (w 0xadc000890309ba 0x127c3cb8203050a 0x1444720819d1cde 0x24e446282ff063a))) (q (q (w 0x31c051818108c6 0x9044dc8549010a 0x1144326800505d6 0x12346a6897f129e) (w 0x2dc0c140018312 0x14ec29c80010e1a 0xbac0c4848d1a9a 0xa4c4dc4001800a)) (q (w 0x24e44e58903004e 0x200411882350452 0x23140b583c10286 0xbac0ef846f02ee) (w 0x40428d2f03ae 0x121c058802c800b 0x1cf401182cd053e 0x5ac0b48801005e))))) (q (q (q (q (w 0x9e0428075030e 0x5b4262806d0be1 0xb9c0138d4d0de6 0x600080d5000a) (w 0xa1417c802f043d 0x2d9440082a300e6 0x214000846908e6 0x9e0bc82ea800b)) (q (w 0x93c25683130d9d 0x134425a82e10163 0x1bc41a9894f1142 0xbe433289cb0406) (w 0x8a448182311272 0x20041518073050a 0x4234847316ca 0xfda05bc005010a))) (q (q (w 0xba440240d58782 0x16ec0aa8acb0746 0x35454785271ac2 0x190c14e80b71372) (w 0x272c305802f0c82 0x240c1b082f90cca 0x1bc41a9894f0452 0x1cc14282311272)) (q (w 0x11cc5b288010546 0x9c042800108d2 0x12d41bb40b7800a 0x9c05b88c5110a) (w 0xa140178025000a 0xd4c598880100e6 0x11cc37882a316ca 0x6042800108d2)))) (q (q (q (w 0x17ac2f784150ab9 0x64465386f90d56 0x28c69f8800800b 0x192012cbad17c6) (w 0x42422c81730f82 0x34c3eb4065821a 0x447240b78426 0xe341cf8b1912ca)) (q (w 0x1be03788cc8003 0x9a42fb40d59242 0xd146cd84608287 0x30c46341818486) (w 0x22941a48cbe8187 0x21420c4189915e 0x130408784f4833b 0x6e626382ca821f))) (q (q (w 0x46608c80610519 0x1846ba89570a5d 0x14cc08c825908d6 0x133420341199556) (w 0x84e167837b045a 0x297c29981eb18b9 0x184001863b1516 0x37ca001c1190332)) (q (w 0x91c36941198aaa 0x87e5aa88da8333 0x2d8a120c561123d 0x9d61e481390a5e) (w 0xe341fb83bf0201 0x1c6c376847c853b 0x242a15bc3cb150a 0x2d62163c91f0216))))))) (q (q (q (q (q (q (w 0x2b8404182ed035e 0x145c261850115ee 0x93c3004083823a 0x91c18982c685c3) (w 0x142c2bd8536858f 0x297c48d432d8972 0xdde5918b7a8693 0x19e40418d33122d)) (q (w 0x40c22043b1923e 0xd840e78bff0986 0x34cc2ba8907122e 0x1bec4298c690762) (w 0x21c48d43b18cf2 0x12c1d888051596 0x21e18986dd11ce 0x242c0438b231209))) (q (q (w 0x242a043ca690216 0x21c48f873506ee 0x21e45489f71152 0xd521bbcb011151) (w 0x1c6c375849105de 0x2dea177c3cb099e 0x135c1c5810100a6 0x14e454837707ca)) (q (w 0x387471382710d35 0x20243b886190cf2 0x212c426853313e2 0x195c31386f9108a) (w 0x24542aa8a6911ce 0x247c36e88a9010e 0xddc029890b0e42 0x21e610891680a7)))) (q (q (q (w 0xb1c45480530691 0x58c0cc405386ee 0x1dc0858915123e 0x66602981311216) (w 0xcea0f3c31303cd 0xb1e48288c900ce 0x93c1a4c3130da5 0x1fba0ccc19906ef)) (q (w 0x24521d8ca2b01f2 0x14c01083c19aca 0xf3e12585248787 0x2741d483251211) (w 0x43411f891f0156 0x664029890d10da 0x7dc10040ab8972 0x14c0988339058e))) (q (q (w 0x2aa100c9051192 0x12b4100890706d2 0x14c14989050da2 0x239c1e1890b0332) (w 0x2ae1e089171b2a 0x1b74080809d123d 0xa4c30b89050726 0x8060cc80530cae)) (q (w 0xb1e36e86931405 0x245c05582010781 0x242c6ca88e71606 0x305448d40ab8786) (w 0x6c6da40ab8156 0x37dc48a401b8a22 0x75422f86028403 0x23240d280530262))))) (q (q (q (q (w 0x273c08083bf073e 0x7a21e0c9050c96 0x17cc65387270d66 0xc8c313880708da) (w 0x98c17a84fe83d3 0x204c3bb8e1d16ae 0x7a21e1c243077e 0x246c10683c313b2)) (q (w 0x15242ac86f70782 0x239c53784d110da 0x23244e78101034a 0x1c8448f8137073e) (w 0x14c05589050c96 0xcc41e1420d8332 0x246a198c6dd0cae 0x4dc10683311bee))) (q (q (w 0x694537891f11ce 0xe7c08087211192 0x14c48289cf0c96 0x242a106c0ab0332) (w 0x7dc1cd83930b8e 0xcec4ed83b11192 0x402106c20d0672 0xf061c980b91542)) (q (w 0xcec01788c901f6 0x83448a80770672 0xc021e1c0530262 0xcec1e1809b17c6) (w 0x247c36e81990672 0x83448a80770e42 0x26e05580530262 0x40c48d8d25010d)))) (q (q (q (w 0x29bc55088e70662 0xe7c08088c9034a 0x26c48289cf026e 0x1dc2aa8721123e) (w 0x14c098820d122a 0x343a04dc0ab0332 0x246a0d2cbfb1a72 0x6c14989171842)) (q (w 0x26c48380530332 0x3872100c201041b 0xcc61258acb13e6 0x83448a891b0c36) (w 0x241c0558721123e 0x241410089050136 0x245400d876a8403 0x241c02981991516))) (q (q (w 0x2e1c56f420d8136 0x1f5442287d71cee 0x239a1e1c5550f12 0x8064828201041a) (w 0x161c2f0864109f9 0x2e7a106c2690766 0x80432544078c4a 0x8fc0434201920a)) (q (w 0xcec11283b1122a 0x1be432b83391236 0x241c029890d10da 0x80448f86dd0136) (w 0x246a043c1990ab6 0x154c61088e7043a 0x1ffc09089171ba2 0x241c422884f13e2)))))) (q (q (q (q (q (w 0x6fc2ad891f0136 0x21e04380530332 0x80419d8bad00cd 0x307c46440679192) (w 0x32121d8c201010e 0x264687864f002e 0x31c313851107d2 0xcec47389150406)) (q (w 0x346453689db0672 0x1f6440487ff0762 0x212c42788530e76 0x21b437c884510a2) (w 0x1b1436e8053121a 0x232404d8907123e 0x21c033891b0cae 0x2452033c2010332))) (q (q (w 0x2324033855513b6 0x19e1008199010e 0x4c403383691b55 0x19e04d890700a6) (w 0x19c390839b1215 0x276c46440878156 0x1c8403b8915010e 0x4c4055820100ce)) (q (w 0x7e41bf405380a6 0x13a45de84ef098e 0x1de18d8e9480cf 0x21e1218bc104b9) (w 0xeea04cc65703d1 0x27c2a8409b871a 0x1a6c34c82d3013f 0x12c413a40ab8776)))) (q (q (q (w 0x27c34c419984ba 0xca405a409f8d36 0x6400f8282816b 0x1b7c370845a8033) (w 0x7a60cb823c803f 0x1e0439580710535 0x219c0cb845d08b2 0x65e4f6831d0a4a)) (q (w 0x65a0fcc59d0d31 0x2d5c05a8019060a 0x1bc4148401993da 0xa601480fe816b) (w 0x369a0cbc2dd1ad1 0x32a447242018af2 0x9764eb8052847b 0x9d639084710799))) (q (q (w 0xf8c0d582e30059 0x24ba0d5c3fb07fe 0x104c2a485551b5a 0x201442285eb0df2) (w 0x1b742e5865703c6 0x389c1388e1c83c7 0x215c42d88070eae 0x78c4988a031a66)) (q (w 0xc4c49c86dd0cf2 0x1b4c32b861f0e42 0x18ec31a88e9126a 0x24d20f1c6d51a06) (w 0x18ec31a88e9043a 0x34cc42d87570daa 0x17ac20981ec84e3 0x15242aa8807125e))))) (q (q (q (q (w 0x195c10e8df51026 0x16c449a824b0b96 0x24c47218c2111d2 0xc4c0f1892104e2) (w 0x1c8449c86790dba 0x120f1c6190da6 0x201c4fc869101e2 0x12138c55513be)) (q (w 0xd72002c6f90dc2 0xfbc10b867100ca 0x204c3bb8c8d13a2 0x189412586c90f2e) (w 0x10b400440658b96 0xdfc5db842f0546 0xa4635d84c90996 0xa6e029829f06fd))) (q (q (w 0x232c02e8085142d 0x2ec04988ab0736 0x55473e405d924e 0x57414d81ca8127) (w 0x844558a1700ae 0x354c4188093125e 0x14c1cd8bb71196 0x1bbc369824700ba)) (q (w 0xe2c1f3810100a6 0x18ec474835f0496 0x2494490810b1272 0x3abc2f286d503c6) (w 0x1760f1892514ce 0x17d2049c1e31ab1 0x24c1ea86ef14ce 0x2494085893900ba)))) (q (q (q (w 0x5ca02ec61903c6 0x24e1a283ef042e 0x84497852700b9 0x35fc17740bb924a) (w 0xcca0aac921056e 0x1d4c26c86f90b92 0x27e44ef85550dc6 0x78e04480ba8397)) (q (w 0x43419286e30751 0x78c49a815506d2 0x2ec39080fd1246 0x23a4498892f0972) (w 0x78e0d68cd282ab 0x11cc2488d5706a9 0xbbc38981e308fa 0x72a0f1c7210796))) (q (q (w 0x1d5c6e289350c6a 0xc941a787970f36 0x1c642a1847c8397 0x1bbc1e28b3106fa) (w 0xe2446581cb0202 0x24846d0810d0496 0x55433880af03c6 0x12e405d872111d2)) (q (w 0x365449886c7125e 0x149c28480bb0e42 0x342c05d40af8a3a 0x17412780af1a06) (w 0x2ee299805c815f 0x3792057c0af1156 0x93c05789390dba 0x149c49780bb1156)))))))) (q (q (q (q (q (q (q (w 0x55602e851d1262 0x1fdc2b8885318d1 0x1364654864d0826 0x15543ec8a151a3e) (w 0x22ac2848e170dba 0x2bc49c857b0176 0x147449884b9049e 0x18d402e8527125e)) (q (w 0x37e202ec155126a 0x1b141dc851b0a62 0x2ee2aa86f8815f 0xeca0aac4a30419) (w 0x104402941cb8c82 0x8361c7805283c7 0x40215bc5591999 0xbbe17282e38726))) (q (q (w 0x56c006844b0dad 0x308c170400d86d6 0x3417788a48653 0xffc1fd840f035e) (w 0xbbe172844f0356 0x5c43f68073059d 0x11441f68be3193e 0x6ac54b800d05de)) (q (w 0x103c0d782e5089e 0xcfa006c3fb07fe 0x2f8c64f8171057a 0x320b8c40f152e) (w 0xffc172817108ca 0xe4c06a400d87f6 0x23941b4832882e3 0x6ae08082e3118e)))) (q (q (q (w 0x6be19f82bd0305 0x10346118e8108fd 0x28c07983d1059e 0x31dc5f18369035e) (w 0xcac15581710356 0x69c1728101089e 0xc3413283fb081e 0x3454b83ff0622)) (q (w 0xdec25a400d8822 0x6bc0798171845a 0x2a5c006846517c6 0xfec1ff840f034e) (w 0x6ae07b81ae801b 0xcec07c84e50425 0x3e624a8a2b152e 0x103c0d3800d0356))) (q (q (w 0x3e2006c3ff07f6 0x8c40b840f993b6 0x77c5f1817f067e 0x10ec369417f952e) (w 0x3407c817f08ca 0x2f8c63e8170801b 0x133207cca9708ca 0x8c4116837b13b6)) (q (w 0xc4c07c8a2b0672 0x20da006ca97001a 0x22c201bca2b006e 0x3401b40f986b6) (w 0xde19c82210462 0xc4470d850b0b51 0x214c3ff839d00a6 0x195c37c8845109e))))) (q (q (q (q (w 0x9d446286dd0aaa 0x22c4610817f9182 0x172459641a79176 0x136419784130eaa) (w 0x8ac70b87d909b6 0x142c25c839d00a6 0x22940bf81a7117a 0x1b7445882ff073e)) (q (w 0x22aa0bfc55509a2 0x1f640bf8b450fba 0x386c28584b91c2e 0x195c163417f87ca) (w 0x6ae1158052834f 0x6be2e58c7f18d1 0x7846e480e10529 0x18420e8455095e))) (q (q (w 0x386293863b168e 0x7846e48e2d0529 0x18420f8455095e 0x78631d8533168e) (w 0x186c18982531361 0x202439c884b0da2 0x12b432b846d101a 0x4f44b882090b9e)) (q (w 0xa041418303026a 0xfbc10b81730412 0x189c086898506d2 0x82625983d0827b) (w 0x14a109c0211181 0x1cb400f4037806e 0x24008840c803f 0x88c02940138026)))) (q (q (q (w 0x2e4408781ba842f 0x2d9441b410f8d8a 0x11dc042845107da 0x25d20ddc1d91ab2) (w 0x8ae4e582238216 0x94e32882f71939 0x182c27686bb075d 0x5ac0bb828504cb)) (q (w 0x11bc17582e7053e 0x9e042802703b6 0x17445fe8a3f0491 0x129c2bd857f0a46) (w 0x92631286790952 0x9d635082d50d31 0x2b92142ca9700a5 0x14a11bc2370946))) (q (q (w 0x6642fd42338466 0xa5617e8d8e8333 0xce419d82610549 0xb1e056892e84c3) (w 0x335a000c00116a1 0xb1402942d58dca 0xb6c16e8866858b 0xa7e14f805285b7)) (q (w 0x55a171c36b0691 0x75c06e8521022e 0x3860f580e0822f 0x63a0eec1dd00a5) (w 0xb9e7388531015e 0x210c37f819b0779 0x1acc1928609086a 0xb743d087bf0042)))))) (q (q (q (q (q (w 0x5cc17d805485d7 0xb74175834f0212 0x92c082820f0e56 0x43421a4055840a) (w 0x154749818f0c12 0x83c102872b0f7e 0x1caa02ac24b020a 0xc9c1758dfb19da)) (q (w 0x4261258105069e 0x14a0b9c31500a5 0x8d40294205844e 0x89e1188052841f) (w 0x14a110c22100a5 0xb3402942298452 0x8d633380528463 0x14a03ac07500a5))) (q (q (w 0xaac11d42c98592 0xb3618880528477 0x14a150c2a100a5 0x1994029407380e6) (w 0xbbe155866c85d7 0x14a151c2a300a5 0xad402942f7861a 0xace1598052856b)) (q (w 0x14a15ec2bd00a5 0x1ac02942c18582 0x1b6036805280d7 0x14a17dcab900a5) (w 0x2d9c02943039756 0x5660ac8052861b 0x14a188c48f00a5 0x27fc0294315881e)))) (q (q (q (w 0xc9e4c38052864b 0x14a194c2ab1959 0x3074029432f9326 0xcfe21880528667) (w 0x14a1a7c38500a5 0x2edc029435593fa 0xd7e74c805286bb 0x14a1bfca3500a5)) (q (w 0x2140294385885a 0xe2e155864a810b 0x14a1c7c3d300a5 0x202c02941118222) (w 0x71e15581c68753 0x14a155c3ad00a5 0xbe402942b98572 0xb96172805285f3))) (q (q (w 0x14a1d6c4df00a5 0x16bc0294115822a 0x5f60be8052875f 0x14a185c30b00a5) (w 0x7440294015802a 0x4a6094805283a3 0x14a0d0c1a100a5 0x67402941a98352)) (q (w 0xa461488052833b 0x14a006c00d00a5 0x9c02941bb8376 0x14e1da8052804f) (w 0x13a21d8c3690711 0xed61f580f702c6 0xcf21dec27b12dd 0xd7c26384ef0c16))))) (q (q (q (q (w 0x58c1da83eb01ee 0xcf61bf85f682c7 0x1b521afc36701f1 0x58c052437f849e) (w 0x9ea052c10b1372 0x29426881638482 0x2ec421c40a58216 0x1be416188450a06)) (q (w 0x157c05c80bd12e2 0x195c46880fb0c2e 0xce41158079005e 0x3e41ad83330676) (w 0x29426889790dba 0x10a415842418626 0x21144f8821d0872 0x195c30b86f912e2))) (q (q (w 0x157c49e86dd11de 0x90411c896e8587 0x185a052c313014a 0x2940e942418cae) (w 0x84e1098974814b 0x296052824703a5 0x130c3b385150561 0xed635e8dde8563)) (q (w 0xdc1da82850b59 0x1bb450940378d72 0x5418581b8876b 0x16437786bf0d76) (w 0x6e201bc037076a 0xda02cc2270442 0xa14400403793b6 0x42c00a833b01ce)))) (q (q (q (w 0x34e46b74015806e 0x153a01bc1bf0242 0x25c408f850f034e 0x7cc11584d7148a) (w 0x54052897901f2 0x39e19c80590466 0x156c09087ff0259 0x145446c882f037e)) (q (w 0x8b4167883b13b6 0xc0440b880106f6 0x345918a2b04f2 0x89c110805901ce) (w 0x29419c82030466 0x149c6838238801b 0x2b92006c00d002a 0x340b140158c6a))) (q (q (w 0x81447f40598216 0x84c4da40e78466 0x212c4048dd8823f 0x155432b86f90096) (w 0x20bc28e800a82c7 0x1e43908801047e 0x10043d3840d0596 0x29407d828519d6)) (q (w 0x4c41a0833b001a 0x25c428e81128017 0xd041af88d10712 0x4f2089c5110042) (w 0x321417385310cee 0x1141b48627019e 0x270447d86dd0a96 0x343c32b8555130a))))))) (q (q (q (q (q (q (w 0x6fc6b9834115ea 0xda448140cf8a22 0x6fc06783890242 0x8fc46e40cf8aaa) (w 0x2e0c06788d311ca 0x8146f9855315ea 0x44c39083390406 0x1ddc3fc882b10ae)) (q (w 0x39bc3cb87e30ec2 0xd0406385550cae 0xcec07180bd0166 0x287a059c0a50a22) (w 0x352c280867910ba 0x8fc4de851d0aa6 0xda40df86dd0d8a 0x2b444e5898d1132))) (q (q (w 0x1c8419c833301ce 0x2f405c800f018e 0x155405985110676 0xccc10940cf814a) (w 0x2ce0598131019e 0x3152067c39b12dd 0xda44f88037043a 0x1b7437c88f9108a)) (q (w 0x26e409382050ab6 0x26d406787210672 0x38c05988db0666 0xcec063800d014a) (w 0x2ce0cf89b0806f 0xdc00582270671 0xde1c988dc8017 0x33e37186570b81)))) (q (q (q (w 0x2292073c0211c79 0x3cc07781138726 0x44a0f9c00b0676 0x44e19d8285193e) (w 0x44c52c83931039 0x2c19d8285193e 0xe6c452411383e6 0x164377842f01be)) (q (w 0xa1464f8339044e 0xcec00581130202 0x142c2bd810e80b3 0x87445e81c9194e) (w 0x212c4f8819f1012 0x4b437c87cb108a 0x1b743138657017a 0x229c460883b166a))) (q (q (w 0x22ec43088b3118a 0x205c36e8162817b 0x34ec52c810f8342 0x16407c8721017a) (w 0xa141018227193e 0x2c12e83330672 0x2e19d800d014a 0xa1469d8203021d)) (q (w 0x29439083390666 0xcec07780df001a 0x16451280f880b3 0x8445640598262) (w 0x3ea05ec93d128a 0x89c37783d506e2 0x30bc07383390202 0xcec00680f912de))))) (q (q (q (q (w 0x8472a8da281bf 0x2f406f827f001a 0x164005800d0e42 0x142464b861881cf) (w 0x195c31386f91a12 0x5fc36e88c1114e 0x3e446285550666 0x39c13d80a51176)) (q (w 0x23ea077c059001a 0x2d0c5c28d090c4e 0x240a07dc5550a22 0x212c09686f90dba) (w 0x154c07d87d90e72 0x155428886571be6 0x205c1e08ad081f7 0x89c10180c701f6))) (q (q (w 0x29419c825d0666 0xa1407780e70676 0x37cc1208e7881f7 0x31c10182331296) (w 0x155436e85110676 0x253c06a8339014a 0x39c005832b01f6 0x315c08040d581de)) (q (w 0x2a8409088530746 0x2e43ff884506ae 0x49c420812d0df2 0x23e40df855b136a) (w 0x236c1998203044e 0x395419c825d0dba 0xa1406a89451372 0x39c005833b014a)))) (q (q (q (w 0x2e1206ac0ef001a 0x41c2a989710516 0x2e41ab835905da 0x89c2ab81bf106e) (w 0xce461288d104ba 0x2f44bc83bd185e 0x39c13d80ef01aa 0x34052800b00b2)) (q (w 0x2292005c33b018e 0x2b4010833b0f32 0x2c0202cc00d0016 0xe6c02c40d58016) (w 0x2c056833b00f2 0x14440474059801a 0x23e47780ad01f2 0x23e047833312e9))) (q (q (w 0x34005825d0db6 0x23a073c0a500b2 0x34005825d0dba 0x192047c059014a) (w 0x25d430f865704e2 0x25c45278be909f2 0x37c1af80bd0712 0x23bc073808f12f2)) (q (w 0x21f4468851104ba 0x1641ad80f912ce 0x2b419d80a500f2 0x361402cc00d0016) (w 0x27041d888e480cb 0xa9448180a3129e 0x1e609886d1095a 0x31c06784b9006d)))))) (q (q (q (q (q (w 0x73418a4037815a 0x2740808037079a 0xcec0528079067e 0x164142800d015a) (w 0x2c0a01bc0650016 0x252a01bc0370016 0x2b444de88ff0762 0x6a403ccb030c6a)) (q (w 0x2b419d80a5067e 0x1643688285001a 0x38bc01b80650016 0xde00586d1006e) (w 0x37d44a3824b11f5 0x18ec1528555034e 0xa1419d86d1095a 0x2b458185110262))) (q (q (w 0x294006800b006e 0x214c64783f8806f 0x376421f880505ea 0x1b4431d807880b3) (w 0x2b419d80a50682 0xdc142800d0016 0x252c152861080cb 0x19419c8333040a)) (q (w 0xcec0988b03006e 0x2d4a01bc2850016 0xdc00586d101aa 0x1b4408c84ac80cb) (w 0x2c0c45e850b018e 0x29419d8065015a 0xce4101800d0016 0x2e0058b01006e)))) (q (q (q (w 0xd32006c4ad1a15 0x6c4534037801e 0x2c02e406591f6 0x23e1c6839100f3) (w 0x237443288d3047d 0xdbc10a8098814b 0xcc408a88cc8133 0x7445d340ad84de)) (q (w 0x98c23540bd873a 0x23345378159015a 0xe7c1ce8ba70002 0x13d46778b8e815b) (w 0x280a067c4451b62 0x6aa06ac6dd0cae 0x37e117805d073a 0x234401a8a691149))) (q (q (w 0x10c0e584fc806b 0x39e13485450116 0x229415c864d1a3d 0x1b7402984471416) (w 0xb3414b8d0b11ca 0x236c19c805d073a 0x18dc01a80df1516 0x14e01a826b1b8e)) (q (w 0x1d5c6ec8dcb1c39 0xbd442b885b100e 0x1b7433c80d51a66 0x18ec5058d0b11ca) (w 0x14e02988e10cae 0x29a447280a51149 0x233446d8dd11a16 0x18ec029858d0c36))))) (q (q (q (q (w 0x234201ac03504d6 0x2382029c10b0162 0x294149843902aa 0x239401a88c700a6) (w 0x172029c8a5119a 0x342c46840b18a6a 0x229446d802100a6 0x237206ac5331512)) (q (w 0xefc1288bbb1a66 0x197440e87f910ae 0x83c10b8d41119e 0x35c1c68555093e) (w 0x14244698865073a 0x128c2a280d50406 0xc4c01a88c706de 0x22c39088e50dba))) (q (q (w 0x37e54488da81ab 0x229405884a301aa 0x37a058ca5f0656 0x229425188d10042) (w 0x35421e80e681ab 0x1514058807f14be 0x162436a40b18946 0x15d4148850681ab)) (q (w 0xba452b81030746 0x29412583c3039e 0x14441ce8625119a 0xdbc1c688cf01ae) (w 0x3544728035118e 0x48c56b40a58162 0xefc55085bf0c06 0x18d405240e794de)))) (q (q (q (w 0x22941c688cf01ce 0x2a2052c0b1006a 0x236c31a852701aa 0x2960588035014a) (w 0x224052863503cd 0x2372044ca5f0a6a 0x39c46640a59842 0x231c19880ad174e)) (q (w 0x2244708535006a 0x186c46d40a991ca 0x25c1898a0f015b 0x14d44408a6f1542) (w 0x2e9c05486dd0cae 0x239404488e106de 0x2b204bc035118e 0x2a4452809700a6))) (q (q (w 0x14c054804a80a7 0x14d439080bc80a7 0x3429a409780a6 0xbd40f2400d80a6) (w 0x23340068ba7161a 0x14c39086571102 0xdbc04488e10a6a 0xd44638097114a)) (q (w 0x27c41b28de8801b 0xbfc56585cb100a 0x342a04bc7210c4e 0x2e9c1c380fd097e) (w 0x14c390800d012e 0x231c04488e10a6a 0x1ce411e400d806a 0x4b43f187f90e42))))))))) (q (q (q (q (q (q (q (q (w 0x842aa827111a2 0x236c284824f11ba 0x219430d86190aa6 0x844313865f11a6) (w 0x231c006805d0016 0x2292029c611006a 0x14e02980898096 0xe44468809d119d)) (q (w 0x14c18388e50732 0x231c006805d0016 0x297c4704053806a 0x15ec052409780a6) (w 0x231c17e86dd145e 0x174005865f006a 0xd602988e1001a 0x23440108df711b5))) (q (q (w 0x229401a88e50e42 0xd602988e1012e 0xc4c472810b11a1 0x238201ac035048e) (w 0xd601a8053182a 0x2ec422832d0149 0x239436e81d511b6 0x3402e800b0cbe)) (q (w 0x151412784a304d2 0x3602988e1006a 0x1c8446880210111 0x238401a808b001a) (w 0xd425180df00a6 0x9b2006c05311c2 0xb5c00c402185da 0x173c122886703ea)))) (q (q (q (w 0x6610a831d13da 0x201c62186631965 0x130c307403593f2 0x2260a3814880a7) (w 0x219a045c6dd0189 0xb6c34d82d105a6 0x2961d0800a812f 0x2a60528da90019)) (q (w 0x18644158c0d0b55 0x7ec0fb82710232 0x28c4dc85110672 0x196c19d80c701ee) (w 0x944e582110c4e 0xbf44ca88a1001a 0x2940058d831206 0x28e4ed800c804b))) (q (q (w 0x74a056c3990015 0x9405680b18c62 0x9405488c4804b 0x2b60ef800c804b) (w 0x601280011271 0x52a012c32f04e5 0x17fa05ec1c30552 0x3b400640c58372)) (q (w 0x37e2a4855b09de 0x10d42d187c112a5 0x301410086990ce6 0x69c02286050e02) (w 0x27c442987710ffe 0x21344278c97007a 0x37c37c8df5108a 0x1b0436e84130806))))) (q (q (q (q (w 0x18842e586570cf2 0x1c040fc86f881cf 0x2024429884b105a 0x188407385eb100a) (w 0x1b0436e86570b96 0xc07040e78cf2 0x1a7a070cdd105e2 0x21344f887710492)) (q (w 0x189433c86c1108a 0x20bc0398bc281df 0x9c0ac817d025e 0x361c076895d010a) (w 0x2c02e839f001a 0x108c06f40278cbe 0x1dc4124869881f7 0x1be4422884d13e2))) (q (q (w 0x261436e802701f6 0x189433c86c11122 0x3ec37c40fd8a8a 0x215c4fc80270dba) (w 0x26f42a280fd18d2 0x2ba2013c6dd11f6 0x2ef40c280c50616 0x186a062c3ad14ca)) (q (w 0x3ee42288530116 0x3f60058de900b9 0x6e416781bd102d 0x3f607e808502fa) (w 0x240c182f915d1 0x15a42b180fd00e6 0x3b40eb8d87018a 0x2062c65f0c9a)))) (q (q (q (w 0x31400640fb81f6 0x197c005805d073e 0x1b7407d86f8818b 0x112453140fb8002) (w 0x3b607681d702ba 0x37c076855b0019 0x37c06280fa81bf 0x135c0708001004e)) (q (w 0x340818d86804f 0x217c3cf839f079e 0x351c1e740c586c2 0x140450881030866) (w 0xd8406287010aea 0x2ffc30f84c30dba 0x31612586790d82 0x252c0628b2300b9))) (q (q (w 0x12b452f808311fe 0x384000802717fe 0x39c30d402789ae 0xc52013c0270002) (w 0x2a041c29d073a 0x2a402e40c58722 0x15240eb819c8153 0xe7c37c839d001a)) (q (w 0x2b2c14440df8dba 0x212c42988090116 0x49c06f408b908a 0x23e430c808b14be) (w 0x9c04781010152 0x27a045c00109ae 0x31a410c89d10afe 0x16cc33c86210b96)))))) (q (q (q (q (q (w 0x27c442988090ee2 0x37c422884b109a 0x223436e89b5024e 0x2a4001894504de) (w 0x3540f040a98216 0x2a42e186370942 0x23c080808b0006 0xe00084d7004e)) (q (w 0x25bc163839d03a1 0xb1c0008ab10216 0xe00189f70006 0x9e18989f7058d) (w 0x162045c31313ed 0x18d44da8127042a 0x22c00086dd095a 0xc01383130dae))) (q (q (w 0xc18983dc804f 0xc18989f7004e 0x22e0cd809e804f 0x4085835b03fd) (w 0xfac0ec8476813f 0xd6c4b78925013e 0x40858003004e 0xc5404640038a66)) (q (w 0xe7c1ce83a3001a 0x94a013c6dd055e 0x2e6a046cde70cba 0x345a2870903ae) (w 0x385c1cf87d9142a 0x425c850b0af6 0x16c4306409f85fe 0x1ac427185030cf2)))) (q (q (q (w 0x1840638b45096e 0x1862054c15b02ae 0xf8206ac6dd18d2 0x12b421c820904be) (w 0x2d6447f894b004e 0x57416f811d0236 0x75c1ef881702ae 0x197c0ee4027822e)) (q (w 0x2aea06fc0bb071a 0x19e42d88201011a 0x23fc05485a10b7a 0x263444c8061029a) (w 0x120a030c57f0aea 0x212046c4ad0872 0x19e41ed8101073a 0x1840b0894b011a))) (q (q (w 0x214c3ec877101aa 0x2114425884d13e2 0xf7c40b802701be 0xbfc268811703ae) (w 0x32013ca5f0dba 0x27c4de8027073e 0x9e000800314be 0x197c05d80ef145d)) (q (w 0x23fc030c2fd0dba 0x2c5348899131a 0x9c02e8a5f0096 0x9e17180010006) (w 0x14cc0138a5f0455 0xab42bf863e804f 0x17a40cb82010d36 0x2aec6348c051672))))) (q (q (q (q (w 0x1b042e586791bb2 0x1dc4534804b0b62 0x21344f888531012 0x1b7405d88451096) (w 0xb8c005865b0bc6 0x216085813101f2 0x172046c1d90019 0xc042809f873a)) (q (w 0x6ea054c0270002 0x42c29a81d907be 0x2a41b5808500ba 0x3560008003004e) (w 0xc4c0e8808f0201 0x1542054c0a901aa 0x15fc06ac1970952 0x31a46028abb0d36))) (q (q (w 0x19e410c8acb1672 0x1dc402585cb0c42 0x21344f888531012 0x195c05d88451096) (w 0x17417f80a90dba 0xc000810b010a 0xb4c34d4003804e 0x12e0b78002804f)) (q (w 0x21626185131abd 0x30a054c0c50201 0x30e00584d10742 0x8fc256814f11f5) (w 0x23c418985110232 0x1bec00188a710d2 0x1b7402c8610818b 0x23ac062800b0cbe)))) (q (q (q (w 0x7dc5d688ff14de 0x31c19c820303f6 0x16606188f90676 0x1b7430b8c2111f5) (w 0x1fcc11d8be3001a 0xcec19c802f00b2 0x30c47c800b0cbe 0x2a437d8003114e)) (q (w 0x404e80a880b3 0xe64477405980b2 0x3202cc00b00b2 0x8a41d4409d81ee) (w 0x11b435580ba8153 0x1e3c3c689e11096 0x1dfc00c40c38cae 0x142ae8805101e))) (q (q (w 0x195c17f80f10322 0x2cfc06685550c4e 0x2482002c2150186 0x251200cc2ff0d8a) (w 0x832062c9b1021a 0x158c00640cd884e 0x120423c884681bf 0x39e2828bf081c3)) (q (w 0x32076c6271181 0x398c00640ef8316 0x3ee20d800081ef 0x3f601c803d0505) (w 0xf940058a9b00b9 0xa3401084b0821f 0xe640874021852e 0xf42928874821f))))))) (q (q (q (q (q (q (w 0xa8c1be41138076 0x45e0d58b2c822b 0xa087c10f12dd 0x34741b3411b8e6a) (w 0x4861ec8002823b 0x8da001c2bb0005 0xd841e7412384d2 0x4be37989f4824f)) (q (w 0x2da00ec01d00a1 0x1b04203405186de 0x51e10b833c816f 0xdd20a4c6270529) (w 0x11dc29a414d8806 0x55e1b0856682ab 0x3820adc1bb0a69 0xd1c0c040e18ab2))) (q (q (w 0x58e36081ae82c3 0x2620b7c6c10491 0x85402740998526 0x24e1a18092809f) (w 0x20bec6ef0001 0xf5400041818e42 0x6461e280008317 0x20cbc5910001)) (q (w 0x91c000419b87ae 0x68638b8000833b 0xe92000c7190001 0x1bec24c41a78df6) (w 0x6be37d84d68353 0x320b5c16b0019 0x5a4006417782ee 0x5e60bc800c82d3)))) (q (q (q (w 0x320b6c16d0019 0x1d400641b98ad2 0x3ae075800c80eb 0x32071c0e30019) (w 0x37400640e581ca 0x6ee0eb800c81bb 0x320dec1db0019 0x3cc006417582ea)) (q (w 0x3d607a800c81e7 0x32074c0e90019 0x1b4006407380e6 0x6fe0e6800c80db) (w 0x320c2c1850019 0x60c0064187830e 0x4263648108801b 0x1cdc4f08c5109f5))) (q (q (w 0x13dc4b841838c4e 0x10e46e084330872 0xc1c52a89748387 0xac058824f0016) (w 0x15434d402b849e 0x27c43bf87710502 0x1f7c3ed89ed0fc2 0x15612586250faa)) (q (w 0x31c101811912e9 0x144419d83391842 0x34b2058c0f90056 0x98449e811d00aa) (w 0x155405889710bb6 0xd6c4b3887d0cbe 0xca413780f90056 0x424503402b8016))))) (q (q (q (q (w 0x1f844f88ae7031e 0x92c3ba877d13da 0x3cc07188368163 0x29b41d0833b0213) (w 0xae005802b11de 0x24f441487e10385 0x1f9c33881828233 0xac08c81c30292)) (q (w 0x2c194865b127a 0x4663b780f9023a 0x2c1d9864105dd 0x15120c1c2690946) (w 0x1fc2458183087a 0x1fe01584a30286 0x46601584390231 0x42403484b302cd))) (q (q (w 0x144413883a10eee 0x189c32d896710fa 0x1a45e681488287 0xf841d982430ce2) (w 0x93c161863080d3 0x12cc084835b0286 0x47447784ad00d2 0x464015800b01f2)) (q (w 0xac308406991de 0x1fc4ba81c700d2 0x25c203fc33b0016 0x4242a9824f0712) (w 0xac03f85b314da 0x3e408e893d0676 0x29b4052810880ff 0xcec03f820300d2)))) (q (q (q (w 0x422034c02b0c22 0x25d407cc2250742 0xcec005807f00d2 0xce407c800a80d3) (w 0x2e412a407f8676 0xbe017823b106e 0x1fc01785530bb9 0xd6c19d80690672)) (q (w 0x6d2015c02b0016 0x1f6470b817d0316 0x13c400d8db5127a 0xbe458802b124a) (w 0x1a62218d59174a 0x1a6034863706fd 0x56a03fc24f14cd 0x2ac38140f98716))) (q (q (w 0x179c0bd8d99012e 0x33f41f486910716 0x29d40228c651a1e 0x1ffc06b8511071a) (w 0x1e4c3ec88090ee2 0x22c406089ed10a6 0x2144425884d109e 0x6bc37c8aab108a)) (q (w 0x21f42aa86570dba 0xac49282ff12ce 0x2ae03f806912ea 0x172c15f89d10389) (w 0x7c67e41098c42 0x1a742f38105094e 0xb4c16e809705b2 0xe3417f80a10a5a)))))) (q (q (q (q (q (w 0x127c105831d01b2 0x343c41587610f2e 0x195c2888e6f0ff2 0x139a00fc0d70aaa) (w 0xd2c43782430206 0x1fe46878109003e 0x25c43cb88130ec2 0x6c1c68e6f01b2)) (q (w 0x22c406080d70a22 0x2ac17f896710fa 0x25d432b807f0aaa 0xac492831d00d2) (w 0xd3c41b401f94d2 0x25c45dd8125005a 0xbc0c5827706ba 0x29a46ac838b02fa))) (q (q (w 0x1fc055801f127a 0x7e01589250c76 0x3ec0c5817d0001 0x57c0db8630805f) (w 0xba034c6bd05c2 0x254204402f8c62 0xa9c622846d0a32 0x1e3c3f0873913c2)) (q (w 0x189c17f87890f22 0x1fe28680d7042a 0x11640a281930e11 0x20b425582750a56) (w 0x20243f0873b00f6 0x11b43e88805101e 0x24f4359832112fa 0x105403f8b3f066e)))) (q (q (q (w 0x21f42868a9f082e 0x85431382ff12ce 0x2494149836f01ae 0x1ee00f88ef0056) (w 0xeec33c8069033d 0x20240178853105a 0x11b44a8893d100a 0x1abc359831f063a)) (q (w 0x85431382ff10fa 0x7c477802b124a 0x27846228552805f 0x25c401783370f1e) (w 0x35c10a829300f6 0x249400f88ef06de 0x13a017c6570056 0x24f4613831d13a6))) (q (q (w 0x22c2027c92510fa 0x1592034c02f06da 0x104c4048c4500ae 0x109437c842b1096) (w 0x23407c81550a92 0x18c436e8657073e 0x23bc015892500d2 0x1a601788b1003e)) (q (w 0x22c429981af0dad 0x1ee2568069005e 0xc14222850b09e5 0x1ac4350827512e2) (w 0x193c25284330872 0x1dc42b2845308da 0x213420984151012 0x21f405d842b1096))))) (q (q (q (q (w 0x14cc31382ff12ce 0x1f2c32b802f1162 0x8540348555025a 0x7c477802b124a) (w 0x15f424b407f895a 0xc1428584f3104e 0x1a8413a89710d06 0x129421984390d32)) (q (w 0xbfc43e856508a6 0xbc45885330c4e 0x1a42aa812d0f96 0x1b7c356807b095a) (w 0x1aac2368809105a 0x249410a865700fe 0x23600f88ef0056 0x11d4294831b17e1))) (q (q (w 0x142c4b884390242 0x234209842109b2 0x1c256807f0d5a 0xbc45880570a66) (w 0x1a42aa812d0e72 0x23bc0158925042a 0x62c2fa4007803e 0x1fe36d86dd00af)) (q (w 0x1dfc425804f0df2 0x2014407880913da 0x30c6ac80071596 0x85431385550cae) (w 0x7c477802b124a 0x25c2003c069005e 0xc142e4814f019e 0xa1c236864f0486)))) (q (q (q (w 0x20243b8809709c2 0x212c42689ed0efe 0x134c26a884510a2 0x21f41b08b3f000a) (w 0x195c31382ff12ce 0x4b43ff87cb0186 0x105420b82150aaa 0x62c5bb8b58800b)) (q (w 0x124002893d05f6 0x7c4778413011a 0x3384034838b095a 0x22c46ac807b02fa) (w 0x160158925005e 0x10dc23a830b106d 0x136428589710872 0x1ce4002842b0d5a))) (q (q (w 0x155403d812d02fa 0x249410a838b1ab2 0x1a400f88ef0056 0x1c01788b10a66) (w 0x2ec03f8d58800b 0x1dfc425804f0cae 0x203c40489ed0f26 0x23bc313802b100a)) (q (w 0x140178069003e 0xac49280051596 0x22c2002c01f11de 0x5ac1c7400794be) (w 0xaac1c780e6805f 0x126134812f02d6 0xaac0a380cd106d 0x561078014809f)))))))) (q (q (q (q (q (q (w 0x5b41c182a1106e 0x128c024804f0de6 0xe2c6ac839f04d2 0x144ba802b124a) (w 0xaac5788bf08093 0x18d40b5838f025e 0x20da034c00512ea 0x1bcc0b683830542)) (q (w 0x5431a8069009e 0x24941cf800512ea 0x24941c58d590056 0x36d400340158056) (w 0x144ba802b124a 0x1452f8974800f 0x62c1338a76809f 0xe7400d893d05f6))) (q (q (w 0x12400f804f1162 0x385c27885d90d72 0x1c3ec838d12a2 0x24940028975002a) (w 0x144ba8acd0056 0x25d431a837e800f 0x43a002c007000a 0x43a003c0051bee)) (q (w 0x6a200ac0051516 0x584292401f835a 0x27b4086857b04b6 0x19c461d402b8fc2) (w 0x15ec287802b09ea 0x214c3f082ff021a 0x1261d080a28057 0x13e002861b021d)))) (q (q (q (w 0x2c0028049021d 0xc2c0b68382800b 0x7a409340498542 0x21f449e81ef0ae6) (w 0x311440289ed0bc6 0x15c32b8005124a 0x23bc1c6895102fa 0x26a02bc005124a)) (q (w 0x15c36e83310cf2 0x20144048853105a 0xbfc43e88ef188a 0x195c3108005124a) (w 0x31a40458c04800b 0x27c4429877113a2 0x15e33c8845109a 0x126a002c0150009))) (q (q (w 0x9343c387810532 0x27c404b8dc50612 0x1a6c2e582ff13da 0x740a540158c42) (w 0x389c00ec5eb066a 0x169c00a875f100a 0x172c34c84a90b4a 0x3c41c68621073a)) (q (w 0x5632b86f9056e 0x114c226805f095d 0x14003897480bf 0xad41be4005809e) (w 0x1b40c34007830e 0x14c00f8040809f 0x14e24983f6803f 0x123424280db0461))))) (q (q (q (q (w 0xe5402e406980d6 0x47a03dc00b00d7 0xa6a03fc0eb013a 0xcea045c17d0336) (w 0x2c1cb83e500fe 0x2366e888fe80ff 0x92c08680b10501 0xda428e84ad137a)) (q (w 0x142430f898d1132 0x25e6e889bc812b 0x2c19d83a101c5 0x4fc1d080f28137) (w 0x2c536809b102e 0x230465489bc8137 0x1f643ff804b0aa6 0x2114425884f0fc2))) (q (q (w 0x226436e80610176 0x197c03f8975131a 0x18604d88ff0016 0x25402a820319c9) (w 0x177c25c894b06d2 0x2c0c46089bd04c2 0x1b44284804b095a 0x155403081810da6)) (q (w 0x197c4c68899136a 0x2c04d88ff05fa 0x294051807f12ea 0x15603f897506ee) (w 0x32030c1bd0059 0x1cc40b407f82d6 0x6e403a80ee812b 0x2760c881a08137)))) (q (q (q (w 0xb92050c0551d0d 0x2860508975015a 0x258402a838d1269 0xc4c11140a18142) (w 0x205a050c0a1033a 0x5b40b580f50616 0x296036804f01de 0x614077816b0129)) (q (w 0x1e0b48006812b 0xcc0528379009d 0x39407a8816809f 0x26f204ac095014b) (w 0x252c18a801b032e 0x15449a81e307fa 0x23040be81910002 0xfe2055c18103a2))) (q (q (w 0x27405581bf0122 0x2844da817d0322 0xe344b040ab8302 0x15449a80ab015b) (w 0xb944ba40ab92ea 0x1934101849e8163 0xcc18a83f88183 0x25d405881bd037e)) (q (w 0x2c602a8935015a 0xa061c2a102e1 0x5644a586dd055e 0xe8c02a89350376) (w 0x205c06e807e819b 0xc3402d80210452 0xcc03680cd11fe 0x860dd815907e2)))))) (q (q (q (q (w 0x61c07480dd02e1 0xdf415082b5001a 0x6ec1fb831502d2 0x2b4050802100b7) (w 0x154a010c055126a 0x6c4de86dd055e 0x15449a88c11296 0x252c00d89bd011a)) (q (w 0x26d405083a3077e 0x15449a80211182 0xc4403480c280ff 0x340b6816b096a) (w 0x1f2034c06d01de 0x277c6a08051040e 0x1f640d88130f26 0x154a046c5110349))) (q (q (w 0x1f0421a807d016e 0x6345f7808d08b2 0xfdc166831511fe 0x252c18e801b137a) (w 0xd4436e85551132 0x144402a8137126a 0x2844da80211182 0x34944de401b80fe)) (q (w 0x6c550832f0206 0x28402a893500fe 0x6e01088c1136a 0x5dc16280c10591) (w 0x6fc016829f06fa 0x6c1f983f5037a 0x230409b838d0202 0x15449a80b10042)))) (w 0x28405589b512ea 0x37 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1153058958460043390),(1,12953264230),(2,1572928),(3,544751048161878524514430976028),(4,128657491853445),(5,1482796),(6,720660612707876892),(8,128657491853459),(9,128657491853511),(10,2329668603553827069956096324800949284503751592390842187801),(11,519997982211214556927826553360643860406292),(12,100067638763639),(13,8412670115712434798620),(14,17878902218211732035738986096766463510463049247960101300674576),(15,8043748807163761180769),(18,58337681383400570451329068),(19,13577299093589848481839),(20,7822230218758660702349),(21,68626101115891930292144352374854950937),(22,11678236816),(23,1058448726634627100),(24,114861087431616193937244196),(25,106115691405456),(26,15385052987366524166185),(27,7010587002410225524839),(32,122060220833894),(33,77682118004399246631510118),(34,7748752016770491319457928920629279),(35,6715348961458999623708),(36,1126002722118926364),(37,1581209),(39,37887460537403700199118669832987705372),(40,11363442076524398977029),(41,5679552591308101957447728194830356),(42,15302303844),(43,4248464844035397238681816794493205120568066054),(44,12148080680),(45,524944914338402647674005585948),(46,1474612),(47,70125667449931523448709217),(48,869290396399943708),(49,756688309946753156),(50,529889117306813666386657058856),(51,66498890031615633920401556),(52,4300333878747486549859366242451484),(53,1474625),(54,79724055724060),(55,869294795787780124),(56,119989614136321549866778630),(57,77524495597596),(58,112709404557340),(59,129206710657126),(60,426028),(61,532524),(65,869295344135159861),(66,125908511531156),(67,886420382720331309042683936869),(68,381130873595333553532128223816323623419908),(69,102816082280492),(71,59),(72,131403519107230),(73,402911604447023141743598675672598952747031),(74,4624934147632066130414607108767772),(75,125355667783766),(76,8458527406315902316957739451097094),(77,7859236301294742634524),(78,9445858996500970299518),(79,1474605),(80,1026875697064673308),(81,14295670812),(82,8412674653402627342364),(84,6899870506420291018796),(86,125356808634421),(87,3456788380182051319373970375968583368340193284),(88,9445759841434207617052),(89,1022602553266368217600611762260),(90,129205368479907),(93,1711434935858634837),(94,61150167148221636757310647594874208273),(95,117658147291287),(98,7896161326729886113815),(101,1523757),(104,819747502366670951),(106,267898183850559459647858739942414512432752294061391878),(111,121510733455388),(112,4501442454831938248773),(113,99515802738716),(114,117107988783132),(118,1026904284970950680),(119,990879888884989980),(120,208914457829467),(121,99515802624028),(122,117107988668444),(123,120409275457564),(126,10920940896786378424327),(128,1523770),(131,783718705347731559),(133,1040449),(136,8560050449808729817132),(137,1396215943801511943),(138,1058450378587324460),(139,1031448572636504108),(141,14295769241),(145,125906229174374),(148,8671014675663671173164),(149,963870386017198229),(150,1927596172026126372),(151,124259512311955),(153,7140101456227307312071546056654865),(155,810717758425079833),(156,106115691372688),(157,2068969203979851894350259825983492),(158,49185776532267364175423467641679061015),(163,8560320698775344799788),(164,1657385142790234153),(166,3911115113777477492740),(168,1044961022464073892),(171,257522055577684927996519170056),(172,7121285486198257819692),(175,130857052069990),(177,38387896242244754692784178),(178,125909316288644),(180,102815008776220),(181,102814740275228),(182,120409073868828),(183,7261417106010695449676440490287110),(185,106114751537196),(186,88521089130524),(187,88521089064988),(188,121506840666140),(189,3969674219586419081429885365080316408299126790),(190,16845856894),(191,58336906480519740366954520),(192,17248559230),(194,990879889287708700),(195,990879889287643164),(196,64380908375745644525223960),(200,106115691405438),(202,1044956624082018440),(204,106115154387046),(211,131407344033895),(212,1004422574275289185),(213,125905424130092),(220,121510330736668),(221,106113677860892),(222,106113677795356),(223,106113677910044),(224,1031441425945133208),(243,15570837600),(245,14362927207),(246,120960709206212),(248,49187399129987718734583328971937882120),(254,13134568224769716854820),(260,124804368728166),(263,125905155432492),(271,7822149154515123339292),(282,130307497500716),(285,8412471993069535789101),(295,1777760),(299,1657439569220305000),(301,38386973832962032150175769),(305,100617059360870),(306,36558090515232143029514933017351700624),(307,783718705347706983),(308,15369789542),(309,12953395296),(318,5679552590401665847153788717309972),(328,70126147114824182221201452),(329,3726679198785985650713),(334,869295345208918069),(335,102816082649132),(336,102815814148140),(337,129205167022124),(343,38387896242223311598559273),(344,8117535783462290784358),(345,97318256025644),(350,97317853175852),(352,130304007315500),(354,792727003912568876),(356,1062946280492335148),(358,106114751733804),(359,129203489095812),(362,1720444884563615806),(373,130307900350508),(379,106114751782956),(383,974901),(385,129205368479788),(387,572013784303247401),(390,6899875010021461950508),(391,8560262116790984835204),(393,17248559200),(394,106114751643692),(395,1044941227764777105),(396,13577290084191100542993),(401,11363649242107258019859),(402,869299193029853228),(403,8043699254927503286316),(406,8377209638795363132254274714263637),(408,4685936921012873895977),(420,14497095776),(422,7010587002410225647719),(425,1126006022265561258),(426,8449590663947169660972),(430,1126004372997955628),(440,1126004372997841043),(450,1044961021389742124),(467,33249445000048515221987369),(469,96768365895717),(471,842266049990410284),(477,34897455101275552323140190044093742336648392548358),(517,108312768168068),(518,109412279795844),(533,4501460468129593729065),(535,137449826304132),(540,14430036070),(558,1765436344710070278),(566,13134568224772870971428),(589,1769972933713297474),(590,100067035111527),(591,32644576180782045579214873),(598,1908838),(599,114912656490593),(602,995415378645057633),(624,732891939054745133107468615688),(642,129757741686886),(653,14462819345579271913478),(655,51509978324425546537373823031492870148),(660,70126036357782601903390822),(670,121510733267131),(675,7951650389209365051915210374381574),(681,1761382),(686,262470491963644302907209203716),(729,14496899174),(733,130857051668582),(736,36876222431862009693937684),(745,129757741351058),(750,963870936511217766),(768,17181638758),(769,64684541954404417384153191),(776,2097254),(780,1769574),(781,1744998),(807,1603340298196131876),(832,7896021708000048857174),(842,6678451021395374866456),(915,25390246427773483714920452),(917,14499438098204019703812),(925,3547417),(939,3481959),(942,1053967671761666148),(947,120960709206164),(952,3481969),(959,3547433),(969,3547445),(1004,3449173),(1008,3383639),(1023,3514721),(1027,3416421),(1028,3449189),(1047,963859390498111574),(1050,15237560108916392214578),(1052,819744202422255670),(1065,3383679),(1066,7822234731705210650708),(1193,8032705742153564118512365650313222),(1239,137454658732236),(1263,3416405),(1264,3481957),(1270,3383607),(1272,3383655),(1273,2941285),(1276,3416445),(1297,100065961246871),(1300,3137893),(1302,314473646569911892749279019088),(1303,38387896264763852340985897),(1327,1876121),(1334,12148088995),(1335,106115422937254),(1349,1745065),(1368,116560715481141),(1373,13577375654783514107984),(1381,1603338098971156521),(1398,732891937394506636878170759173),(1419,15369412777),(1421,12544457057050414456914),(1426,1612358492500041798),(1436,13208400238713586335751),(1439,11363649243207575085076),(1472,1044956624082018502),(1476,1603340847951945795),(1483,117108189233176),(1494,15369412771),(1502,1130524467246309524),(1507,117659959255191),(1508,415961757322706005379592093700),(1527,38387896030550280485855273),(1530,12544200349672429494291),(1538,1720444884832018494),(1552,1876183),(1563,15385071003414905503780),(1567,963857191877664917),(1573,10330573028832560971783),(1585,13577375654233758277680),(1588,1720444884832018526),(1589,7822230224806176006290),(1611,943348697831724533325943808089),(1619,13134568226422339739683),(1620,871613163358842744930745098265),(1651,2576168112700718225402093925802073),(1657,2941239),(1662,36876222431862008754413588),(1668,448171170443771055517668671573),(1689,14093884496544365551703),(1732,7822230218758794944644),(1740,314470320990737138909272211462),(1754,12544222867120810532889),(1757,819742003801809045),(1768,1761449),(1771,1715941285204647998),(1775,120960574963860),(1780,1523765),(1803,1891581668994244693),(1806,1612358492500041766),(1811,195719982784548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2461390 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc543ae81690229 0xff404a80df0372 0xb2010c01b12ea 0x840de81bf0116) (w 0x25d40be819106ba 0x60402a8935015a 0x130c03b402192ea 0x96c06f89bd0eba)) (q (w 0x24d41d1804f055e 0x8436e80a100aa 0x1de4ba801b0136 0x1dc12d809711fd) (w 0x230401080a10746 0x1de00d89750236 0x1f60b4831507ed 0x1d74151807706fa))) (q (q (w 0x25d400d809b01be 0x2d40b6875c80ef 0x1dc04a804f030a 0x1de00d89750136) (w 0x6e40c3804f00f9 0x1bcc378875d00ea 0x13e00d89750092 0xd4c4a580a500ed)) (q (w 0x6e43ae86f10546 0x25d4027809501be 0x149c033404f8036 0x5e40bb8175058a) (w 0x19e016829f06fa 0xfcc1fa81bd037e 0x2c400d8975009e 0x13e02a8935015a)))) (q (q (q (w 0x13c08d81371181 0x1544ba801b0042 0x14845e3401b8142 0x34053815d02a6) (w 0x6a010c06d00d2 0xe7402a8935072a 0x24d200dc055126a 0x6e00d8055073e)) (q (w 0x229a027c075030d 0x1ac00240558006 0x1de1cc807a80d7 0x3c635407b800a) (w 0xfe40d18090801f 0x64404e800107f6 0xe34080800182fa 0x1ec00080ca80fb))) (q (q (w 0x182000c07b0302 0x15640a6407f837e 0x2bb432785f301e2 0x1dfc40389f9006a) (w 0x196c10888331056 0x1b4201ac2fd0c4e 0x60403e408b8302 0xc203dc07b00ba)) (q (w 0x262018c9f9100e 0x1e4c01881130ab2 0x20a4419882b13da 0x195c313836f042a) (w 0x2360bb837c80fb 0x6000800b00f5 0x10406f85430309 0x6f4019401f803e))))) (q (q (q (q (w 0x152020c3ff07f2 0xcea02ac6270c42 0xd24002407b8d2a 0x24612780010216) (w 0xcec19c80e30d01 0x1f843ec87ff1952 0x2ec422884b109e 0x38c42a40958dba)) (q (w 0x1ec04a833b0672 0x12c02c8a6d1ba2 0x42c002865b013e 0x2c6a025c0010036) (w 0x385c25c833b0fb2 0x445d88bd0aaa 0x1b7432d8d0880f7 0x256000801b0c4e))) (q (q (w 0xda433880350291 0x17740fb806f0b76 0x38c079823b0412 0x1ec04a833b0672) (w 0x1742a986190a12 0x9bc1838003073a 0x42c002801b0096 0x28c02e40358002)) (q (w 0x27a01ac035073a 0xc1c300404b80b2 0xc4c135824f0096 0x42c002801b006a) (w 0x389a01ac3a10002 0x2ec42588090756 0xd416680010dba 0x12e00d8657000a)))) (q (q (q (w 0x1b4034830d043d 0x6ec55883250066 0x2c02e804b073e 0x42c0028035059a) (w 0x42c00280030002 0x1c44a9404b8002 0x389c34d85a317ea 0x19e464b8c0518d2)) (q (w 0x20243b887ff1576 0x15400188530fb2 0x2114425884d109e 0x23e432b85550176) (w 0x1b7402588f110d2 0x6c098800b00ba 0x40858005006a 0xb414f837c8097))) (q (q (w 0x5ec013870280ab 0x312c00b80bd1b32 0x100c20a84bb097a 0x1cec40487710bce) (w 0x127c67e85c110a6 0x2114428884b109a 0x2ec288813701ae 0x2c00086dd02fe)) (q (w 0xbfc00d8657006a 0x34cc25b80b2804f 0x544148853106a 0x172c310867900ae) (w 0x6c32b86dd0216 0x4dc4c0888d05fe 0xc7400080350016 0x1c628485b280df)))))) (q (q (q (q (q (w 0xac1d1875f00a5 0x406289b104b6 0x6cc04440538682 0x1d7c3fb83f70266) (w 0x34c1d183b9076e 0x14c12d857b0056 0x1c46e880c51362 0x4dc166863b00de)) (q (w 0x1402e80271176 0xd4005804b0216 0x30da029c3410002 0x195c34c882b066a) (w 0x21c5378ab080df 0x26c4699885b0eae 0x1b7431086791ba2 0x9c17f801b0002))) (q (q (w 0x9c02989450332 0x1401a800b00ba 0x9e02580010216 0x2f2416a82d318c5) (w 0x12f400b80bd0aba 0x82c2f384150976 0x214c39d87710436 0x213424f8cfd0b82)) (q (w 0x35c17f884510a2 0x17405d8511026e 0x21a447c88a70cae 0x1b74013805911e2) (w 0x5e000801b0096 0x20e2013c29f05e5 0x102a025c0e501ea 0x13bc0c2807302d6)))) (q (q (q (w 0x42c002405381de 0x2ef4024805280e3 0x20b401f83ba80a7 0x201440483a710a6) (w 0xc1428d403f8cf2 0x157439582d518c6 0x61a03dc0010036 0xd4005408782d2)) (q (w 0x1e00383148113 0x1e4c40481fd066d 0x195c37c88511096 0x25600086dd0036) (w 0x25e26880170121 0xcc01080c70129 0xe34080805b02b2 0x17410a80910aaa))) (q (q (w 0x6c04b80350016 0x134408580050376 0x5bc63440218002 0x204c41588571576) (w 0x195c31380310006 0x2442aa86dd10ea 0x854000810b000a 0x25c01a800b00ba)) (q (w 0x5646f4405b8036 0x174000810b000a 0x16a04dc0350016 0x841b0809b127e) (w 0x42c00280970376 0xd4005805d0002 0x19c412b844c8043 0x22f428e815f0872))))) (q (q (q (q (w 0x11b425685c9065a 0x212c41588091596 0x2ec0188413108a 0x8407686570856) (w 0x155400086dd073e 0x2c02e82150122 0xa4c00d8097006a 0x6c04b800b00ba)) (q (w 0x7c2010c091006a 0x1dcc22e804d060a 0xc30d88ba809b 0x104c21540038042) (w 0x130c3b384eb0a92 0x22f40c4805b8a2a 0x174010801b1176 0x436e80350016))) (q (q (w 0x26e0368032812f 0x276048861b002d 0x2c02e8331002d 0x24401a80010036) (w 0x46c050c021128a 0x12dc6ef40a38006 0x1d9c45e857b02c6 0x1be41c685490312)) (q (w 0xcc432b862100ae 0xd4005805d063a 0x1b7400d88610b96 0x28c45680910002) (w 0x28600183e50142 0xd40058ab100b9 0x2840dd81590042 0x25a050c11b006a)))) (q (q (q (w 0x201404788531a66 0x24436e801b1596 0x19e401a800b00ba 0x8445d8b970002) (w 0x24a001c0030142 0x202428f80af194e 0x34c42587970eee 0x25437c80310192)) (q (w 0x189c10a86570d8a 0x1b7418e8bef0036 0x126a049c00106d2 0x214c4f085470c9e) (w 0x400d87890f1e 0x4d427040978122 0x1ec28f80af048a 0xc8c3cb877710ae))) (q (q (w 0x25c04c8051167e 0xc64049854d0ab2 0x189c18e807d17de 0x2c02e8657042a) (w 0x5c36283690dba 0x400d888d128a 0x1ee0108091006a 0x24c018877701f9)) (q (w 0x189c32b821506de 0x149c02940938036 0x27b40894053806a 0x436e8789012e) (w 0x2bc1a2813c812f 0x2643cb87770a3e 0x1b7418e8bef05fe 0x24c2ac800106de))))))) (q (q (q (q (q (q (w 0x6c19180510122 0xe401e815680a3 0x31c02d80510076 0x15342ac8097167e) (w 0x1b7418e8bef0126 0x1f418c821506de 0x400d86570c4e 0x202465340398122)) (q (w 0x34c070884b0e4e 0x25421586f90192 0x24400086dd0042 0x189c32b821506de) (w 0x994162403b8036 0xa7c1be817702d6 0x6f418a802d0066 0xec2a48053037e))) (q (q (w 0x16c4a3850f0af6 0xe443a80470096 0xd400d838d0202 0xc04880010dba) (w 0xa7c04682c88073 0x6f418a8033005a 0xe403d403b837e 0xe601a80790006)) (q (w 0xf600d83310001 0x19e42368a290775 0x21d432b807d071a 0xc1f28215007a) (w 0x1b042e580910dba 0x1e400d86230002 0x201cc0350072 0x23ea00fc091003e)))) (q (q (q (w 0x12b4015801f1516 0x14c2a486f9108a 0xd8c04880010dba 0x7e00d86570006) (w 0xfda015c4e50c31 0x412d83a3000e 0xf61b180350122 0xac447d83af105d)) (q (w 0x3d4072802b007a 0xc0988035003e 0xc540198066803f 0xd400f81bf037a) (w 0xe4005805d1bd2 0x7e001803500f6 0x166c2cf83350289 0x30146348e27068a))) (q (q (w 0x214c39d88071c3a 0x20a4419882b13e2 0xd402b86f9002a 0xd8c04886dd0042) (w 0x6c31086570b96 0x2ce200ac0010cf2 0x188400a811319e6 0x7c00d85cb06c6)) (q (w 0x2c02e801907ca 0x401a80030072 0xe8c6eb86f8802b 0x1b7402983f70a92) (w 0x6600d86570002 0x5dc0b580a91071 0xfcc016829f06fa 0x12c00c81bf037a))))) (q (q (q (q (w 0xb341b98041008e 0xe3449d4019806a 0x54475861b0032 0x1ec01c800b00ba) (w 0x9f200ac0350006 0x20cc04781010e76 0x16742cf869900de 0x4dc00d865700ba)) (q (w 0x401a80910016 0x201c00e85ec8033 0x215c25485a70e76 0x646348a2d10be) (w 0x17417f86dd0042 0xd400581370cae 0x18842e580910ab2 0x339c00086790036))) (q (q (w 0xc04e86210cf2 0x17417f80010dba 0x195c01a80910016 0x35200cc01b002a) (w 0x2aec59c869b008a 0x188433c8c97180a 0x1dc43ff861b0b96 0x213442789f110a6)) (q (w 0x195c00c86f9108a 0x5c005805d05fe 0x1b7400d83e5006a 0x20a00bc0910002) (w 0x1c14e401980c2 0x29bc1318019037e 0x1741c68101077e 0x542a480350016)))) (q (q (q (w 0xa0c0a080448033 0x19f4395813b009a 0x202407e83bb194e 0x212c3bb882b10ae) (w 0xc43ff80c901a6 0x189c09680950df2 0xdbc10a838d0cae 0xd4005805d05fe)) (q (w 0x541a0800307ca 0x24400086dd0036 0xfa001c019002e 0x17432b8acb071a) (w 0xd041f280350016 0x436086dd002a 0x6c00b80030c46 0x8430d89808007))) (q (q (w 0x2c944f98b88802b 0x101432b80150c42 0x1c4000801b0006 0x22402e839f0002) (w 0x2001c6350003 0x108c00040158c72 0x6620f8000802f 0x200dc5d70001)) (q (w 0x8d4000401d8bfa 0x862138000803f 0x2015c5f90001 0x2c5c000402d85d6) (w 0xd661080008063 0x201ccbad0001 0x174c000403d870a 0x1060e08000807f)))))) (q (q (q (q (q (w 0x2022c5050001 0x544000404784d2 0x13652f80008097 0x2028c1290001) (w 0x48c00040538522 0x16e0a3800080af 0x2030c3550001 0x83c00040678356)) (q (w 0x1c6042800080df 0x203dc1170001 0x5b40c3400182ca 0x6fc019805480fb) (w 0x6400e4055837a 0x7600f80448033 0x32022c04b0969 0x1bcc0b683810136))) (q (q (w 0x5cc01980068097 0x20e1df80f6800f 0xaa004c03d0011 0x10ba015c02100de) (w 0x1ec29440498092 0x1bcc02d80130816 0x12b402380490de2 0xbc09780108093)) (q (w 0xac6f480470092 0x1742568047003a 0xcea008c05d073a 0x1034021402b81c6) (w 0xe436a802b059e 0x15c25680470c22 0xbc1cc8004805f 0x46008802f8016)))) (q (q (q (w 0x20c18180130085 0x1b543688047077e 0x17400e8de9095a 0x1741ce806b0022) (w 0x1741cf8011805e 0x2c1d08010803b 0x6c4d74011803a 0x7c00c401b8d72)) (q (w 0x9a00cc067002a 0x6fc03f8033062a 0xa40c2401d837a 0xc9200fc16d00fa) (w 0xc5c12c813900fe 0x541668067051e 0x6c02d840c802b 0x6e406f80f501ca))) (q (q (w 0xc0f581ed00e2 0x17a00dc011002e 0x149c00d80410032 0x37a200bc003002e) (w 0x19c19283170066 0x1cc6c440198006 0x12d200dc187030a 0x9e006804b00ea)) (q (w 0x8c01e84af08ad 0x36ec07f80810042 0xd403240218172 0x5c00c88f911d6) (w 0xd4301402380ba 0xe340808023077e 0x66008805d0032 0xacc0d885390089))))) (q (q (q (q (w 0x5a4013837d0256 0x37a4003c315000e 0x5c001851d07ee 0x5ac039840c8047) (w 0xe02014c18501de 0x21a017c5430a82 0xbc00981a900ea 0x1402009c02900a2)) (q (w 0x288c0b4816d0352 0x140400985028053 0xdf415080530036 0x6e00180208027) (w 0x65401e808100c5 0x140429c84b50352 0xa400980270036 0x4e00b800300a6))) (q (q (w 0x402d8063061d 0x3bc0b5816d00e6 0xdc2000c069030a 0x13a00dc01f0de6) (w 0x2407f832702d6 0xc00080510036 0x14f425a4001802e 0x7ac00380011702)) (q (w 0x4400b80030026 0xe34080826f0046 0x36d2000c05d0032 0x25144a3885713be) (w 0x1b741578c05115a 0x41d180350022 0x600c801700ba 0x1e15e82c1007d)))) (q (q (q (w 0x94006800f0699 0xfdc17b8037000e 0x41c1ac40078022 0x3bc29f80bf008a) (w 0xd62004c011001a 0x240078c3f04ce 0x4e41e383c900da 0x9bc0008035000e)) (q (w 0x4400b80030032 0x5dc02a8de88003 0x19c088849d058a 0x440df83150006) (w 0x69c068801c800f 0xb40b6817700c2 0x40401d8055053e 0x4403f8007071a))) (q (q (w 0x443018de8800f 0xd400380150272 0x27c02e8001037a 0x20ba000c0030116) (w 0x28bc19d857b01e6 0x4417e865f0dba 0xd4005803100b2 0xc04580390056)) (q (w 0x13400181e70002 0x1e2001c39f0003 0x1400080030742 0xee) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h30 h56 h58 h62 h64 h89 h92 h100 h122 h123 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z859 u89 89),Z1659,Z2601⟩,⟨⟨(R u71 Z320 71),Z3912,(R u71 Z320 71),(R u71 Z320 71)⟩,Z992,(R u37 Z1911 37),Z2824⟩,⟨⟨Z492,Z3994,Z492,Z492⟩,Z1199,(R Z2219 u123 123),(R Z3232 u64 64)⟩,⟨⟨Z696,Z4085,Z696,Z696⟩,(R (R Z1496 u89 89) u94 94),Z2394,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R u100 Z1751 100),(R u56 Z2648 56)⟩,⟨⟨Z360,Z3937,Z360,Z360⟩,Z1054,(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z532,Z4017,Z532,Z532⟩,(R u57 Z1244 57),(R u124 Z2259 124),(R u124 Z3297 124)⟩,⟨⟨(R u71 Z739 71),Z4118,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u62 (R u30 Z1520 30) 62),Z2440,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z916,(R u100 Z1852 100),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z428 65),Z3954,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1118,(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨⟨Z561,Z4037,Z561,Z561⟩,Z1341,(R u101 Z2316 101),Z3352⟩,⟨⟨Z775,Z4146,Z775,Z775⟩,Z1581,Z2483,Z3645⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3895,(R u100 Z187 100),(R u100 Z187 100)⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u62 Z2770 62)⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,(R u71 Z1161 71),Z2148,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z606,Z4059,Z606,Z606⟩,Z1396,Z2359,Z3433⟩,⟨Z801,Z1604,Z2537,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R u37 (R u1 Z1678 1) 37),Z2618⟩,⟨⟨(R u71 Z328 71),Z3919,(R u71 Z328 71),(R u71 Z328 71)⟩,Z999,(R u101 Z1936 101),(R Z2853 u120 120)⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1203,Z2223,(R Z3236 u64 64)⟩,⟨⟨(R Z703 u94 94),Z4089,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1502 30),Z2409,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1755,(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u71 Z367 71),Z3941,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),(R u56 Z2031 56),(R u57 Z2922 57)⟩,⟨⟨Z541,Z4021,Z541,Z541⟩,(R u57 Z1251 57),(R u100 Z2264 100),Z3318⟩,⟨⟨(R u71 Z746 71),Z4122,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1558,Z2453,Z3614⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z924,(R u100 Z1860 100),(R u101 Z2742 101)⟩,⟨⟨Z443,Z3961,Z443,Z443⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨⟨Z571,Z4043,Z571,Z571⟩,Z1362,Z2329,Z3382⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,Z1585,Z2488,Z3665⟩⟩,⟨⟨⟨Z284,Z3899,Z284,Z284⟩,Z967,(R u101 Z1892 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z477,Z3981,Z477,Z477⟩,(R u71 Z1169 71),(R Z2166 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z628,Z4066,Z628,Z628⟩,Z1402,Z2373,Z3439⟩,⟨Z806,(R u30 Z1608 30),Z2560,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,(R u101 (R u65 Z1704 65) 101),Z2627⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,Z1957,(R u56 Z2862 56)⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,Z1219,Z2236,Z3247⟩,⟨⟨(R u7 Z713 7),Z4093,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u62 (R u30 Z1509 30) 62),Z2427,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,Z1763,(R u124 Z2682 124)⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,Z1099,Z2052,(R u57 Z2926 57)⟩,⟨⟨Z546,Z4026,Z546,Z546⟩,(R u30 Z1299 30),(R u124 Z2268 124),Z3327⟩,⟨⟨Z754,Z4132,Z754,Z754⟩,Z1563,(R Z2461 u64 64),Z3618⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,(R Z164 u36 36),(R Z164 u36 36)⟩,Z943,(R u100 Z1867 100),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,(R u7 Z1135 7),Z2117,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z583,Z4050,Z583,Z583⟩,Z1366,(R u62 Z2335 62),Z3390⟩,⟨Z790,Z1590,(R u57 Z2499 57),Z3691⟩⟩,⟨⟨⟨Z289,Z3903,Z289,Z289⟩,Z971,(R u101 Z1899 101),Z2806⟩,⟨⟨Z482,Z3985,Z482,Z482⟩,(R u71 Z1175 71),Z2170,(R u121 Z3149 121)⟩,⟨⟨(R Z651 u69 69),Z4071,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1411,(R Z2380 u126 126),Z3477⟩,⟨(R u1 Z814 1),Z1641,(R Z2566 u58 58),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3791,(R u1 Z37 1),(R u1 Z37 1)⟩,Z882,(R Z1734 u36 36),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3927,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,(R Z1231 u120 120),(R u124 Z2255 124),(R Z3260 u123 123)⟩,⟨⟨(R u7 Z723 7),Z4114,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u62 (R u30 Z1515 30) 62),Z2435,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z912,(R u100 Z1799 100),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z415 65),Z3950,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1108,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z551,Z4033,Z551,Z551⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u101 Z2304 101),Z3337⟩,⟨⟨Z765,Z4139,Z765,Z765⟩,Z1572,Z2475,Z3633⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3883,(R u100 Z183 100),(R u100 Z183 100)⟩,Z948,(R u37 Z1873 37),(R u56 Z2765 56)⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,(R u7 Z1146 7),(R Z2138 u58 58),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z596 u92 92),Z4055,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u62 Z2343 62),Z3412⟩,⟨Z797,Z1595,(R u121 Z2523 121),Z3710⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3907,(R u7 Z315 7),(R u7 Z315 7)⟩,Z976,(R u37 Z1906 37),(R u56 Z2811 56)⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,(R u56 Z1191 56),Z2195,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z682,Z4078,Z682,Z682⟩,Z1489,Z2385,Z3510⟩,⟨(R u65 Z843 65),(R (R Z1654 u92 92) u94 94),(R Z2591 u122 122),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R u37 (R u1 Z1666 1) 37),Z2613⟩,⟨⟨(R u71 Z321 71),Z3913,(R u71 Z321 71),(R u71 Z321 71)⟩,Z994,(R u101 Z1932 101),Z2832⟩,⟨⟨Z493,Z3998,Z493,Z493⟩,(R u56 Z1200 56),(R Z2220 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4086,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1498 u89 89) u94 94),Z2401,Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R u100 Z1752 100),Z2651⟩,⟨⟨(R u71 Z362 71),Z3938,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z535,Z4018,Z535,Z535⟩,(R u57 Z1245 57),(R u100 Z2260 100),(R u124 Z3309 124)⟩,⟨⟨(R u71 Z740 71),Z4119,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2444,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u100 Z1853 100),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u121 Z2093 121),(R u57 Z3011 57)⟩,⟨⟨Z568,Z4040,Z568,Z568⟩,Z1347,(R u101 Z2317 101),Z3353⟩,⟨⟨Z776,Z4147,Z776,Z776⟩,Z1582,Z2484,Z3651⟩⟩,⟨⟨⟨Z188,Z3896,Z188,Z188⟩,Z961,(R u101 Z1889 101),(R u62 Z2771 62)⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,(R u71 Z1163 71),Z2152,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1397,Z2362,Z3434⟩,⟨Z802,Z1605,Z2541,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,(R u101 (R u65 Z1692 65) 101),Z2619⟩,⟨⟨(R u71 Z330 71),Z3920,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1000,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,Z1209,Z2224,Z3241⟩,⟨⟨(R Z704 u94 94),Z4090,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u62 (R u30 Z1504 30) 62),Z2414,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1756,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z368 71),Z3942,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R Z2033 u36 36),(R u57 Z2923 57)⟩,⟨⟨Z543,Z4023,Z543,Z543⟩,Z1288,(R u124 Z2265 124),Z3319⟩,⟨⟨(R u71 Z748 71),Z4123,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1559,(R Z2456 u64 64),Z3615⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,Z926,(R u100 Z1863 100),Z2748⟩,⟨⟨Z444,Z3962,Z444,Z444⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z3015 57)⟩,⟨⟨Z572,Z4044,Z572,Z572⟩,Z1363,Z2330,Z3384⟩,⟨⟨Z785,Z4157,Z785,Z785⟩,Z1586,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨Z285,Z3900,Z285,Z285⟩,Z968,(R u101 Z1895 101),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,(R u71 Z1171 71),(R Z2167 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z631,Z4068,Z631,Z631⟩,Z1405,(R Z2376 u126 126),Z3446⟩,⟨Z808,(R u30 Z1609 30),(R Z2562 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1712,Z2630⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,(R Z1020 u92 92),Z1958,(R u56 Z2863 56)⟩,⟨⟨Z519,Z4007,Z519,Z519⟩,Z1220,(R u100 Z2251 100),Z3251⟩,⟨⟨(R u7 Z714 7),Z4094,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u62 (R u30 Z1510 30) 62),Z2430,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1765,(R u100 Z2683 100)⟩,⟨⟨Z387,Z3946,Z387,Z387⟩,Z1103,(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨⟨Z547,Z4027,Z547,Z547⟩,(R u30 Z1300 30),(R u124 (R u100 Z2269 100) 124),Z3328⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,Z1566,Z2464,Z3619⟩⟩,⟨⟨⟨Z179,Z3880,Z179,Z179⟩,Z944,(R u100 Z1868 100),(R u62 Z2758 62)⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,(R u7 Z1137 7),Z2126,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z593 u92 92),Z4051,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1388 u89 89) u92 92),Z2340,Z3399⟩,⟨Z794,Z1591,(R u57 Z2503 57),Z3696⟩⟩,⟨⟨⟨Z290,Z3904,Z290,Z290⟩,Z972,(R u101 Z1901 101),(R u56 Z2807 56)⟩,⟨⟨Z483,Z3986,Z483,Z483⟩,Z1177,Z2191,(R u121 Z3150 121)⟩,⟨⟨Z652,Z4072,Z652,Z652⟩,Z1447,(R Z2381 u126 126),Z3500⟩,⟨(R u1 Z827 1),Z1642,(R Z2567 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,(R Z1735 u36 36),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z342 7),Z3928,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1974 7) 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z526,Z4011,Z526,Z526⟩,(R Z1233 u120 120),Z2256,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z725 7),Z4115,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u62 (R u30 Z1516 30) 62),Z2436,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z913,Z1817,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u65 Z418 65),Z3951,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1109,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z552,Z4034,Z552,Z552⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u101 Z2307 101),Z3339⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,Z1574,Z2480,Z3635⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,Z950,(R u37 Z1879 37),(R u56 Z2766 56)⟩,⟨⟨Z462,Z3971,Z462,Z462⟩,(R u7 Z1148 7),(R Z2140 u58 58),Z3105⟩,⟨⟨(R Z597 u92 92),Z4056,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1392 u92 92) u123 123),(R u62 Z2345 62),Z3427⟩,⟨Z798,Z1597,(R u121 Z2525 121),Z3712⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3908,(R u7 Z316 7),(R u7 Z316 7)⟩,Z980,(R u37 Z1907 37),(R u56 Z2813 56)⟩,⟨⟨Z488,Z3991,Z488,Z488⟩,Z1194,Z2205,Z3211⟩,⟨⟨Z683,Z4082,Z683,Z683⟩,Z1493,Z2388,Z3512⟩,⟨(R u65 Z847 65),(R (R Z1655 u92 92) u94 94),(R Z2592 u122 122),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,(R u37 (R u1 Z1672 1) 37),Z2615⟩,⟨⟨(R u71 Z322 71),Z3914,(R u71 Z322 71),(R u71 Z322 71)⟩,Z995,(R u101 Z1933 101),Z2843⟩,⟨⟨Z496,Z3999,Z496,Z496⟩,(R u56 Z1201 56),(R Z2221 u123 123),(R Z3234 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4087,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1499 u89 89),Z2404,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,(R u100 Z1753 100),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z365 71),Z3939,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,Z2011,(R u57 Z2920 57)⟩,⟨⟨Z538,Z4019,Z538,Z538⟩,(R u57 Z1248 57),(R u124 Z2261 124),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u71 Z742 71),Z4120,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1554,Z2446,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u100 Z1854 100),(R u101 Z2736 101)⟩,⟨⟨(R Z436 u89 89),Z3959,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1123 u94 94),(R u121 Z2096 121),(R u57 Z3012 57)⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,Z1358,(R u101 Z2320 101),Z3372⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,Z1583,Z2486,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3897,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,(R u101 Z1890 101),Z2786⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R u71 Z1165 71),Z2156,(R u57 Z3116 57)⟩,⟨⟨(R Z620 u5 5),Z4064,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1399,Z2368,Z3436⟩,⟨Z803,Z1606,Z2554,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,(R u101 (R u65 Z1698 65) 101),Z2621⟩,⟨⟨(R u71 Z331 71),Z3921,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1017 u92 92),(R u101 Z1939 101),(R Z2856 u120 120)⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,Z1210,Z2227,Z3245⟩,⟨⟨Z705,Z4091,Z705,Z705⟩,(R u62 (R u30 Z1507 30) 62),Z2418,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1757,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,(R u100 Z2048 100),(R u57 Z2924 57)⟩,⟨⟨Z544,Z4024,Z544,Z544⟩,(R u30 Z1293 30),(R u124 (R u100 Z2266 100) 124),Z3321⟩,⟨⟨(R u71 Z749 71),Z4130,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1560,(R Z2458 u64 64),Z3616⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,Z932,(R u100 Z1865 100),Z2753⟩,⟨⟨Z450,Z3963,Z450,Z450⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R u124 Z3095 124)⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,Z1364,(R u62 Z2332 62),Z3385⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1588,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨Z287,Z3901,Z287,Z287⟩,Z969,(R u101 Z1896 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,(R u71 Z1172 71),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z635,Z4069,Z635,Z635⟩,Z1406,(R Z2378 u126 126),Z3449⟩,⟨Z809,(R u30 Z1617 30),(R Z2563 u58 58),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,Z1729,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z339 7),Z3925,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R u56 Z2869 56)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,Z1222,(R u124 Z2252 124),(R Z3258 u123 123)⟩,⟨⟨(R u7 Z719 7),Z4101,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u62 (R u30 Z1513 30) 62),Z2432,Z3572⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,Z909,(R Z1787 u36 36),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u1 Z389 1),Z3947,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1105,(R Z2061 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,(R u30 Z1305 30),(R u37 Z2278 37),Z3333⟩,⟨⟨Z759,Z4134,Z759,Z759⟩,Z1568,Z2473,Z3620⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3881,(R u100 Z180 100),(R u100 Z180 100)⟩,Z945,(R u100 Z1869 100),Z2760⟩,⟨⟨Z455,Z3967,Z455,Z455⟩,(R u7 Z1139 7),Z2132,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z594,Z4052,Z594,Z594⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u62 Z2341 62),Z3408⟩,⟨Z795,Z1592,(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨Z293,Z3905,Z293,Z293⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R u56 Z2808 56)⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,Z1182,Z2193,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z679,Z4073,Z679,Z679⟩,Z1487,Z2382,Z3508⟩,⟨Z833,Z1652,(R Z2588 u122 122),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R u100 Z1749 100),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z343 7),Z3929,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z529,Z4012,Z529,Z529⟩,(R u57 Z1239 57),(R u124 (R u100 Z2257 100) 124),(R Z3263 u123 123)⟩,⟨⟨(R u71 Z733 71),Z4116,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u62 (R u30 Z1518 30) 62),Z2437,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z914,(R u100 Z1846 100),Z2700⟩,⟨⟨(R u65 Z422 65),Z3952,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1114,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z555,Z4035,Z555,Z555⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u101 Z2310 101),Z3341⟩,⟨⟨Z770,Z4141,Z770,Z770⟩,Z1577,Z2481,Z3641⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3885,(R u100 Z185 100),(R u100 Z185 100)⟩,Z952,(R u37 Z1880 37),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z467,Z3972,Z467,Z467⟩,(R u7 Z1149 7),(R Z2141 u58 58),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R Z598 u92 92),Z4057,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1393 u89 89) u123 123),(R u62 Z2346 62),Z3430⟩,⟨Z799,Z1598,(R u121 Z2529 121),Z3713⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3909,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z981,(R u37 Z1908 37),(R u56 Z2815 56)⟩,⟨⟨Z489,Z3992,Z489,Z489⟩,(R u56 Z1195 56),Z2214,Z3225⟩,⟨⟨Z685,Z4083,Z685,Z685⟩,(R (R Z1494 u89 89) u94 94),Z2389,Z3514⟩,⟨(R u65 Z849 65),(R Z1656 u94 94),(R Z2593 u122 122),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,(R u37 (R u1 Z1677 1) 37),Z2616⟩,⟨⟨(R u71 Z327 71),Z3918,(R u71 Z327 71),(R u71 Z327 71)⟩,Z996,(R u101 Z1934 101),Z2850⟩,⟨⟨Z497,Z4000,Z497,Z497⟩,(R u56 Z1202 56),(R Z2222 u123 123),(R Z3235 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4088,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1501 30),Z2408,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,(R u100 Z1754 100),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z366 71),Z3940,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u56 Z2025 56),(R u57 Z2921 57)⟩,⟨⟨Z540,Z4020,Z540,Z540⟩,(R u57 Z1250 57),(R u124 (R u100 Z2263 100) 124),Z3317⟩,⟨⟨(R u71 Z745 71),Z4121,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1557,Z2450,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R u100 Z1859 100),(R u101 Z2740 101)⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,(R Z1124 u94 94),(R u121 Z2100 121),(R u57 Z3013 57)⟩,⟨⟨Z570,Z4042,Z570,Z570⟩,Z1359,Z2325,Z3373⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,Z1584,Z2487,Z3663⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3898,(R Z272 u5 5),(R Z272 u5 5)⟩,Z966,(R u101 Z1891 101),Z2798⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R Z623 u5 5),Z4065,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1400,Z2370,Z3437⟩,⟨Z804,(R u30 Z1607 30),Z2557,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,(R u101 (R u65 Z1703 65) 101),Z2626⟩,⟨⟨(R u71 Z332 71),Z3922,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1018 u92 92),(R u101 Z1940 101),(R Z2857 u120 120)⟩,⟨⟨Z509,Z4004,Z509,Z509⟩,Z1213,Z2230,Z3246⟩,⟨⟨(R u7 Z710 7),Z4092,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1508 30),Z2420,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1758,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z370 71),Z3944,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1091 30),(R u100 Z2050 100),(R u57 Z2925 57)⟩,⟨⟨Z545,Z4025,Z545,Z545⟩,(R u30 Z1294 30),(R u100 Z2267 100),Z3322⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1562,(R Z2460 u64 64),Z3617⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,(R Z163 u36 36),(R Z163 u36 36)⟩,Z935,(R u100 Z1866 100),(R u56 Z2754 56)⟩,⟨⟨Z451,Z3964,Z451,Z451⟩,Z1129,Z2112,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,Z1365,Z2333,Z3386⟩,⟨Z788,Z1589,(R u57 Z2497 57),Z3689⟩⟩,⟨⟨⟨Z288,Z3902,Z288,Z288⟩,Z970,(R u101 Z1898 101),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z480,Z3984,Z480,Z480⟩,(R u71 Z1174 71),(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R Z647 u69 69),Z4070,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1408,(R Z2379 u126 126),Z3471⟩,⟨Z811,(R Z1631 u64 64),(R Z2565 u58 58),Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z880,Z1732,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3926,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),(R u56 Z2875 56)⟩,⟨⟨Z523,Z4009,Z523,Z523⟩,Z1225,Z2253,(R Z3259 u123 123)⟩,⟨⟨(R u7 Z722 7),Z4102,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1514 30),Z2434,Z3574⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z910,(R Z1788 u36 36),(R u124 Z2688 124)⟩,⟨⟨Z410,Z3949,Z410,Z410⟩,Z1106,Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z549,Z4029,Z549,Z549⟩,(R Z1312 u58 58),Z2299,Z3335⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,Z1571,Z2474,Z3632⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3882,(R u100 Z182 100),(R u100 Z182 100)⟩,Z947,(R u100 Z1870 100),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z456,Z3969,Z456,Z456⟩,(R u7 Z1143 7),Z2135,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R Z595 u92 92),Z4054,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2342,Z3410⟩,⟨Z796,Z1594,(R u121 Z2519 121),Z3708⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3906,(R u7 Z306 7),(R u7 Z306 7)⟩,Z975,Z1905,(R u56 Z2810 56)⟩,⟨⟨Z485,Z3989,Z485,Z485⟩,(R u56 Z1189 56),Z2194,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z680,Z4074,Z680,Z680⟩,Z1488,Z2383,Z3509⟩,⟨(R u65 Z840 65),(R (R Z1653 u92 92) u94 94),(R Z2589 u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,(R u100 Z1750 100),Z2647⟩,⟨⟨(R u7 Z344 7),Z3930,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1051,(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z531,Z4016,Z531,Z531⟩,(R u57 Z1242 57),(R u100 Z2258 100),(R u124 Z3296 124)⟩,⟨⟨(R u71 Z736 71),Z4117,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u62 (R u30 Z1519 30) 62),Z2439,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z915,(R u100 Z1850 100),Z2722⟩,⟨⟨(R u65 Z424 65),Z3953,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1115,(R u57 Z2076 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z558,Z4036,Z558,Z558⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2311 101),Z3351⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z1580,Z2482,Z3644⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3886,(R u100 Z186 100),(R u100 Z186 100)⟩,Z956,(R u37 Z1882 37),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z469,Z3973,Z469,Z469⟩,(R u71 Z1158 71),(R Z2143 u58 58),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,Z1395,(R u62 Z2348 62),Z3432⟩,⟨Z800,Z1600,(R u121 Z2532 121),Z3715⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3910,(R u71 Z319 71),(R u71 Z319 71)⟩,Z991,(R u37 Z1910 37),Z2817⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,(R u56 Z1197 56),(R Z2217 u123 123),Z3231⟩,⟨⟨Z691,Z4084,Z691,Z691⟩,(R (R Z1495 u89 89) u94 94),Z2392,Z3515⟩,⟨(R u65 Z856 65),(R (R Z1658 u92 92) u94 94),Z2594,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
