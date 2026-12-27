import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2485851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16913031292) (lf 155653) (lf 155653)) (lf 4228243495) (lf 1549291054346960920) (lf 1761463)) (node (lf 369322658980085779) (lf 136901614297241) (lf 1826911) (lf 3195179)) (node (lf 1319069) (lf 4362584112) (lf 131407277777095) (lf 15436144742)) (node (lf 15369314467) (lf 7315496973) (lf 139104396091621) (lf 116559775957036))) (node (node (node (lf 581639) (lf 16912449615) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 136904298930329) (lf 68727664902236)) (node (lf 47830836387863) (lf 12953542813) (lf 9371954918370892693662) (lf 3260747)) (node (lf 10671579287) (lf 55531042086981) (lf 15638257833) (lf 13087473688)) (node (lf 88859811120685952352403462) (lf 1712209) (lf 69826572574767) (lf 117659958689846))) (node (node (node (lf 24740957921293) (lf 16644751446) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 53332555816989) (lf 3187075)) (node (lf 18143619768329) (lf 35738356244527) (lf 8302034753247350751392) (lf 3309923)) (node (lf 53330676293661) (lf 14027382981) (lf 7315742763) (lf 105563585773596)) (node (lf 11342766217) (lf 6107619411) (lf 1974385) (lf 131953878499386))) (node (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 3691405331) (lf 123709890978005) (lf 3211535)) (node (lf 50029859659795) (lf 96114251522628260181950494) (lf 57181383442500) (lf 11543085063)) (node (lf 123705863938193) (lf 1925325) (lf 62129722662957) (lf 13087604776)) (node (lf 837765199746654370) (lf 48934106488855) (lf 1007715) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 14228774996) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 136904298930391) (lf 8389615723)) (node (lf 14295441555) (lf 136901614182553) (lf 53332690001951) (lf 3178801)) (node (lf 2214846487) (lf 12953526449) (lf 62129454243941) (lf 2031751)) (node (lf 15302197410) (lf 15906513101) (lf 139104396091565) (lf 126455380754476))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 6376104027) (lf 2089087)) (node (lf 47832447049751) (lf 16980074653) (lf 53332690018337) (lf 3244369)) (node (lf 8191210140627843104918) (lf 11953868503918561476612) (lf 16712016101) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 12396716465226540220432) (lf 110621361578709332567638062) (lf 131953610063926))) (node (node (node (lf 9887797112474236461060) (lf 126458870415456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132503030833297) (lf 53332555767885) (lf 3285391)) (node (lf 48380189523976) (lf 35738356211743) (lf 1013430876934635680) (lf 3211631)) (node (lf 53330676293649) (lf 15638077637) (lf 16040960235) (lf 123155772080156)) (node (lf 101716705222793) (lf 48933972369477) (lf 508967238281003056) (lf 12885450816))) (node (node (node (lf 3288473609) (lf 139654083887216) (lf 3288473609) (lf 3288473609)) (lf 34638307581975) (lf 139103053766813) (lf 3326223)) (node (lf 837756402579759250) (lf 140200686117051) (lf 129757943210180) (lf 12885426183)) (node (lf 123708011454617) (lf 1925339) (lf 68726792429645) (lf 117659019165736)) (node (lf 59376849494028) (lf 423386749323591750) (lf 811059) (lf 14362894422)))) (node (node (node (node (lf 1597603) (lf 15034081376) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 15101272277) (lf 8523833435)) (node (lf 14228324498) (lf 1531963) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 4228112407) (lf 869299194036617376) (lf 1621357445551800420) (lf 17046757502)) (node (lf 30239321546787) (lf 663631) (lf 130307497500845) (lf 139649520484396))) (node (node (node (lf 9739988966106397196292) (lf 131955623329876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446953) (lf 8255135771) (lf 69827176546398)) (node (lf 84023517546408279781031942) (lf 16979959965) (lf 436900846807679008) (lf 3211609)) (node (lf 53328528793629) (lf 15369674949) (lf 136905372803241) (lf 131951596797976)) (node (lf 57727649128487) (lf 16175079633) (lf 140203907735783) (lf 105565599039546))) (node (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 132504104607889) (lf 53332555702301) (lf 3178761)) (node (lf 12416458905) (lf 34638576148527) (lf 7181492323) (lf 3252619)) (node (lf 123705863954589) (lf 972891882010476680) (lf 62129722712165) (lf 16644276252)) (node (lf 32438747504683) (lf 48384216547396) (lf 132507192107217) (lf 116561118134336))) (node (node (lf 5436219409) (lf 34088551759894) (lf 139103322218701) (lf 3326231)) (node (lf 51129505521677) (lf 140200686117039) (lf 61029808365607) (lf 14227767303)) (node (lf 1335331) (lf 6241787981) (lf 110016382146554406048989228) (lf 131952670539816)) (node (lf 1433647) (lf 423386199232135190) (lf 2040039) (lf 15302418532)))) (node (node (node (node (lf 4630618117) (lf 16107044943) (lf 4630618117) (lf 4630618117)) (lf 26941189365801) (lf 14564368537) (lf 2072701)) (node (lf 17044108140563) (lf 12819325099) (lf 140202833862871) (lf 3227975)) (node (lf 10805829787) (lf 811075) (lf 16175145191) (lf 100065759117336)) (node (lf 56628540153895) (lf 1712335) (lf 62129856929895) (lf 13087719478))) (node (node (node (lf 11342585993) (lf 123159664394326) (lf 11342585993) (lf 11342585993)) (lf 91882494649641645491191824) (lf 122060556427418) (lf 572024230268092478)) (node (lf 100615985488019) (lf 138550948757660) (lf 123710025212065) (lf 3277151)) (node (lf 35736342732825) (lf 12027664488512300269574) (lf 1925227) (lf 92369446043676)) (node (lf 57177356419080) (lf 8855446076609906966672) (lf 140203773452463) (lf 117660227125306))) (node (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 483379) (lf 68725718556701) (lf 3195149)) (node (lf 1269787) (lf 69823216705567) (lf 57731139264581) (lf 10201653272)) (node (lf 88521223381137) (lf 1044953874766004360) (lf 59930565189677) (lf 100066832859176)) (node (lf 10994736874783114616866) (lf 14832804037) (lf 8892402629997261095088) (lf 126456722931776))) (node (node (lf 14027202705) (lf 106115288719513) (lf 139103053717661) (lf 3178785)) (node (lf 50579481247756) (lf 7084410014100092207262) (lf 495453140528414758) (lf 15033171975)) (node (lf 1368227) (lf 7315497029) (lf 132507057873069) (lf 100067101294636)) (node (lf 7449485359) (lf 48934106603545) (lf 2089175) (lf 16107724912))))) (node (node (node (node (node (lf 286725) (lf 17046683715) (lf 286725) (lf 286725)) (lf 7449468967) (lf 123709622509781) (lf 1144050660230742198)) (node (lf 1237139) (lf 106115288604825) (lf 53332690034775) (lf 3244331)) (node (lf 14832378013) (lf 4362584096) (lf 16040911047) (lf 16107044871)) (node (lf 15369347235) (lf 3984911095072614285324) (lf 132507057823949) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 16913129596) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 16711884953) (lf 8389492828)) (node (lf 47832447000599) (lf 16980123835) (lf 9371950412022486253726) (lf 3293515)) (node (lf 12819095707) (lf 46734412128261) (lf 136905372803301) (lf 10201194520)) (node (lf 100616656707747) (lf 62128917192781) (lf 69826438324327) (lf 123157516910646))) (node (node (node (lf 24740957888517) (lf 138552827412566) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766697) (lf 68725718605909) (lf 3195139)) (node (lf 48929945346057) (lf 35738356244511) (lf 1013431976714764448) (lf 3178857)) (node (lf 35736342700049) (lf 13356277897) (lf 7449960547) (lf 10469531676)) (node (lf 12416589993) (lf 6107586579) (lf 62129856946225) (lf 16644522042))) (node (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (lf 3959840803) (lf 139103322218715) (lf 3244303)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 59380406698052) (lf 12214255623)) (node (lf 123708011454621) (lf 1794255) (lf 68727060930637) (lf 11274936360)) (node (lf 1417261) (lf 52232641470487) (lf 1007699) (lf 14227767363)))) (node (node (node (node (lf 1335431) (lf 14362001487) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 16711885015) (lf 8389615707)) (node (lf 14295474323) (lf 864792845495894168) (lf 69825498701855) (lf 3309873)) (node (lf 4228128799) (lf 12953526433) (lf 57731273498665) (lf 16912449543)) (node (lf 15302230178) (lf 14832738501) (lf 132507057627309) (lf 131952938975276))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 6241869907) (lf 69827243663423)) (node (lf 84022336846697872777953286) (lf 12953428125) (lf 436900847076180048) (lf 3293521)) (node (lf 1318945) (lf 11953940561512599404548) (lf 136904835899561) (lf 123155503644696)) (node (lf 8486322024707295297670) (lf 15101206733) (lf 110621361574202983892762670) (lf 16644489270))) (node (node (node (lf 9887797121270329483268) (lf 131956428636256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751733905) (lf 68725987057749) (lf 3293443)) (node (lf 396334361072549896) (lf 69823350956087) (lf 6913040483) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 14027366537) (lf 16040943787) (lf 125354795368476)) (node (lf 128104984289417) (lf 51133264076869) (lf 4169459615997977296944) (lf 13087801408))) (node (node (node (lf 5435957257) (lf 16913465468) (lf 5435957257) (lf 5435957257)) (lf 34088551858214) (lf 123709890928845) (lf 3211543)) (node (lf 981886983818403986) (lf 106115691372719) (lf 1892455) (lf 12886007872)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 68726792429613) (lf 123156577386536)) (node (lf 11879686315) (lf 423386749323591702) (lf 679987) (lf 15033172035)))) (node (node (node (node (lf 106663500726406) (lf 15302516836) (lf 106663500726406) (lf 106663500726406)) (lf 16040452263) (lf 136904298930389) (lf 8523833403)) (node (lf 14228357266) (lf 549473243359494186) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 6375596055) (lf 565315) (lf 132506789404901) (lf 85772107743256)) (node (lf 56627600613411) (lf 647239) (lf 139104127393965) (lf 102266795671606))) (node (node (node (lf 9740061023700435124228) (lf 16644735060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695639569) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 100615582834835) (lf 105565599924380) (lf 436899747296051232) (lf 3227993)) (node (lf 35736342749209) (lf 125908377247941) (lf 16175145129) (lf 16644243480)) (node (lf 57727112241161) (lf 15101206673) (lf 132507192058031) (lf 12482895930))) (node (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 68725987057693) (lf 3211529)) (node (lf 12416393353) (lf 34638576148511) (lf 6913024035) (lf 3187075)) (node (lf 106113677910169) (lf 1044949476048404616) (lf 68727060930667) (lf 138548935098396)) (node (lf 32438613270563) (lf 50583239802948) (lf 132506789224625) (lf 117660629778496))) (node (node (lf 10805715081) (lf 12819292327) (lf 139103322218653) (lf 3195163)) (node (lf 17594132414476) (lf 140200686117023) (lf 56631493189671) (lf 14228185172)) (node (lf 2886000675) (lf 7315529805) (lf 110016824881924623630434348) (lf 16644374568)) (node (lf 3288719403) (lf 999917878962077846) (lf 2040023) (lf 15435874371)))) (node (node (node (node (lf 73735) (lf 16107823216) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 136903762026649) (lf 68727664902236)) (node (lf 30238247673875) (lf 12819325083) (lf 123710025162911) (lf 3342663)) (node (lf 10805829783) (lf 1614019) (lf 132506789404841) (lf 102264782405656)) (node (lf 56628540137507) (lf 1695943) (lf 69826572574827) (lf 12214460470))) (node (node (node (lf 11342651529) (lf 125358687682646) (lf 11342651529) (lf 11342651529)) (lf 132503030849709) (lf 1810525) (lf 140203773386943)) (node (lf 7895918115861830975622) (lf 138551351410844) (lf 123709890961617) (lf 3318163)) (node (lf 53328528777241) (lf 12027736546106338197510) (lf 7449976939) (lf 94568469331996)) (node (lf 468400752277372936) (lf 5839167571) (lf 8855513644349823500462) (lf 123157785346106))) (node (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 417827) (lf 68725718491165) (lf 3244301)) (node (lf 32437673631771) (lf 69823216672815) (lf 59930430971973) (lf 10469212167)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 68726792478765) (lf 102265856147496)) (node (lf 10994736881380318601250) (lf 120960776315076) (lf 1085498367919390896) (lf 131954281152576))) (node (node (lf 1204243) (lf 136902151184567) (lf 139103053652125) (lf 3211553)) (node (lf 50579682598924) (lf 1581121) (lf 468430992672604198) (lf 15033491552)) (node (lf 1400995) (lf 5167947789) (lf 139104127639781) (lf 102266124582956)) (node (lf 3154468903) (lf 53332287348761) (lf 2089143) (lf 2031683))))) (node (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 7449600047) (lf 14564384981) (lf 136904768684216)) (node (lf 1269907) (lf 136902151184553) (lf 69825498701915) (lf 3309867)) (node (lf 1810589) (lf 4362469408) (lf 1071984270166769830) (lf 16107233392)) (node (lf 15369347241) (lf 14027432133) (lf 132507057823917) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 17046683727) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 9150593986187843240088) (lf 16980484317)) (node (lf 30238650327059) (lf 12550774941) (lf 1843297) (lf 3342667)) (node (lf 14966579351) (lf 55530505150469) (lf 16175145189) (lf 13892780056)) (node (lf 100617059377319) (lf 62128917192721) (lf 69826438291503) (lf 125356540198966))) (node (node (node (lf 42333143932933) (lf 139652339056726) (lf 42333143932933) (lf 42333143932933)) (lf 132503030833321) (lf 51133398294557) (lf 3227907)) (node (lf 17593863946248) (lf 69823350956091) (lf 1013431976714698912) (lf 3228009)) (node (lf 53328528744465) (lf 14564335815) (lf 8255299691) (lf 116558702215196)) (node (lf 12416524425) (lf 102157552558725185994768402) (lf 62129856913457) (lf 138550948364346))) (node (node (node (lf 3288473613) (lf 16644964464) (lf 3288473613) (lf 3288473613)) (lf 1499191) (lf 123709890977949) (lf 3260687)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 59380608049220) (lf 12214919222)) (node (lf 106113677861009) (lf 1925327) (lf 68727060930605) (lf 13892911144)) (node (lf 26391299309580) (lf 47834326425623) (lf 1007667) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 14362992726) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 14564384921) (lf 8389615675)) (node (lf 14295474329) (lf 1116998273120780440) (lf 69825364451415) (lf 3277119)) (node (lf 6375612447) (lf 12953460897) (lf 62129454243881) (lf 16912539772)) (node (lf 15302230184) (lf 15906480325) (lf 139104127590605) (lf 16644407340))) (node (node (node (lf 22541666164741) (lf 125358553464916) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672337) (lf 6241869851) (lf 69827243532351)) (node (lf 84023517438318590189256710) (lf 16980123821) (lf 3579091739248066953248) (lf 3342673)) (node (lf 18144022470681) (lf 14295867589) (lf 15638241449) (lf 125354526933016)) (node (lf 1384489) (lf 16174948557) (lf 132507192090855) (lf 138550679928886))) (node (node (node (lf 385041) (lf 16644833376) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 53332555767837) (lf 3326211)) (node (lf 48380659310600) (lf 69823350956079) (lf 7181475939) (lf 3309935)) (node (lf 87046201075363972919820304) (lf 15638077577) (lf 130857723322538) (lf 126454307012636)) (node (lf 128105521160329) (lf 414379549934633028) (lf 508967238012370992) (lf 12885549120))) (node (node (node (lf 3288604689) (lf 17047683198) (lf 3288604689) (lf 3288604689)) (lf 34088551858198) (lf 139103322218709) (lf 3227927)) (node (lf 1286173) (lf 106115691372703) (lf 61029942616163) (lf 1597575)) (node (lf 7084274890716363292816) (lf 1679437) (lf 59930162339885) (lf 125355600674856)) (node (lf 1450157) (lf 396364601467912214) (lf 67076786634802) (lf 15033983072)))) (node (node (node (node (lf 872488965) (lf 15435874383) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 123709622493337) (lf 8255266875)) (node (lf 14228357272) (lf 549473243359494170) (lf 123710025195735) (lf 3162439)) (node (lf 6375858207) (lf 581699) (lf 15638257893) (lf 92369177608216)) (node (lf 30239724216359) (lf 778319) (lf 9298226494919463764140) (lf 105565330604086))) (node (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 14967087323) (lf 69827176415294)) (node (lf 100615985504407) (lf 138551351525548) (lf 123710025212121) (lf 3277149)) (node (lf 53330676293663) (lf 1026937276964839618) (lf 16712016041) (lf 138548666662936)) (node (lf 26391030841352) (lf 16174948497) (lf 140203907735727) (lf 13893058618))) (node (node (node (lf 1433745) (lf 131956697071716) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 68725718556749) (lf 3227913)) (node (lf 101715631349897) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 123705863954585) (lf 1044953874094915720) (lf 62129722712109) (lf 139648446742556)) (node (lf 58827831877675) (lf 50583441154116) (lf 1085498367919587536) (lf 123158187999296))) (node (node (lf 11879456905) (lf 855785096552431766) (lf 139103053717709) (lf 3277083)) (node (lf 50579682598938) (lf 140200551866543) (lf 61029808136231) (lf 14362001415)) (node (lf 6644097059) (lf 5436448781) (lf 132507057873125) (lf 138549740404776)) (node (lf 3288719399) (lf 1777753) (lf 2039991) (lf 15436636262)))) (node (node (node (node (lf 188423) (lf 2031695) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 16711950553) (lf 8389607532)) (node (lf 47830433718291) (lf 104466155389082) (lf 140202833862815) (lf 3195211)) (node (lf 12819112095) (lf 1630403) (lf 16712016103) (lf 105563317338136)) (node (lf 56628540203047) (lf 1827023) (lf 69826572574823) (lf 13893025846))) (node (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751783081) (lf 53332555817045) (lf 140203706269886)) (node (lf 7896026205551422750854) (lf 1564735) (lf 123709890896033) (lf 3342687)) (node (lf 35736342732817) (lf 15503909063) (lf 7315742819) (lf 100066027552796)) (node (lf 57177826205704) (lf 6107603027) (lf 9372026984762365821102) (lf 125356808634426))) (node (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 417811) (lf 105180088500219139439820828) (lf 3326221)) (node (lf 32437539397651) (lf 69823216672799) (lf 486445941139456068) (lf 11274616839)) (node (lf 123705863938201) (lf 1695949) (lf 68727060930661) (lf 105564391079976)) (node (lf 129204227498147) (lf 1761367) (lf 1085498367650955440) (lf 16644571200))) (node (node (lf 1812127763) (lf 101717107875993) (lf 8265136760400524181660) (lf 3227943)) (node (lf 10805813403) (lf 35738356162593) (lf 495453140528185382) (lf 15301927012)) (node (lf 11476983971) (lf 7315628109) (lf 130307900350637) (lf 105564659515436)) (node (lf 4228243499) (lf 53332287332377) (lf 1892567) (lf 2031811))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 15101272279) (lf 8523849851)) (node (lf 10537345171) (lf 136902151184537) (lf 69825498701911) (lf 3326251)) (node (lf 2214846491) (lf 12953575601) (lf 1908841) (lf 2031623)) (node (lf 11544101026) (lf 14832771277) (lf 139104396091597) (lf 125355869110316))) (node (node (node (lf 1368199) (lf 17047347326) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 1794139) (lf 16980476124)) (node (lf 47832446984211) (lf 16980074669) (lf 53332690051105) (lf 3178833)) (node (lf 14966841503) (lf 55531042021381) (lf 132506789388457) (lf 116558433779736)) (node (lf 127005338443943) (lf 12396644407632502292496) (lf 110620845065368920025317422) (lf 126456051843126))) (node (node (node (lf 42334217805837) (lf 125359358771296) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607917) (lf 68725718605853) (lf 3252619)) (node (lf 48380659310614) (lf 35738356211759) (lf 1013431976446263456) (lf 3309933)) (node (lf 53330676293657) (lf 14564335813) (lf 4501501009324950700074) (lf 117658213859356)) (node (lf 15637881001) (lf 1744981) (lf 62129856716849) (lf 139650460008506))) (node (node (node (lf 2214731785) (lf 138554572243056) (lf 2214731785) (lf 2214731785)) (lf 34638307680279) (lf 139103053766869) (lf 3293455)) (node (lf 120409073868947) (lf 106115691405471) (lf 130307766132933) (lf 12482723847)) (node (lf 123705863905425) (lf 1925315) (lf 62129722466349) (lf 116559507521576)) (node (lf 59376849494058) (lf 52232641372183) (lf 811091) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 15033172047) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 136903762043033) (lf 8523833451)) (node (lf 10470228114) (lf 1116994424628641944) (lf 69825364418591) (lf 3350935)) (node (lf 2080595991) (lf 106115288670369) (lf 62129454227497) (lf 17046683655)) (node (lf 1368103) (lf 15906611405) (lf 139104127590573) (lf 138550008840236))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 6376087579) (lf 69826438225983)) (node (lf 84023517546408279848181766) (lf 16980123805) (lf 436900847076180000) (lf 3227987)) (node (lf 35736342749213) (lf 15369609413) (lf 16712081641) (lf 126454038577176)) (node (lf 26940786663433) (lf 132506252353741) (lf 140203907735787) (lf 139650191573046))) (node (node (node (lf 9961593105864873607174) (lf 138553498501216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 68725987057741) (lf 3350935)) (node (lf 10805780617) (lf 69823350956063) (lf 6778806307) (lf 3342703)) (node (lf 106113677910173) (lf 1044953874766020804) (lf 1941613) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 50583441154130) (lf 508966138500743216) (lf 13893107776))) (node (node (node (lf 5436088337) (lf 139654889193596) (lf 5436088337) (lf 5436088337)) (lf 30239925518358) (lf 123709890928797) (lf 3277079)) (node (lf 51129505521691) (lf 140200686117047) (lf 57731273482311) (lf 1695879)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 68726792233005) (lf 126455112319016)) (node (lf 1941677) (lf 423386749323493398) (lf 2089209) (lf 15301640259)))) (node (node (node (node (lf 4630585349) (lf 15436734566) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 16711885013) (lf 8255135803)) (node (lf 1237015) (lf 549471593488007194) (lf 140202833862875) (lf 3211591)) (node (lf 3468267126628559306774) (lf 680003) (lf 136905372803303) (lf 94568200896536)) (node (lf 56628003282983) (lf 909391) (lf 1957999) (lf 12214362166))) (node (node (node (lf 10268844169) (lf 139652204838996) (lf 10268844169) (lf 10268844169)) (lf 91882494582086001678942224) (lf 14832853147) (lf 69826371108926)) (node (lf 118209782161559) (lf 138551351525532) (lf 123710025212113) (lf 3211615)) (node (lf 18143888220177) (lf 1630279) (lf 9150666052579048063144) (lf 139648178307096)) (node (lf 57177826205734) (lf 132506252353681) (lf 140203773485231) (lf 116560715481146))) (node (node (node (lf 1302663) (lf 16644866148) (lf 1302663) (lf 1302663)) (lf 450611) (lf 51132995575837) (lf 3178765)) (node (lf 7969822190145161576584) (lf 69823216705583) (lf 1876069) (lf 10200743943)) (node (lf 123708011454623) (lf 1044953874766020744) (lf 68726792478821) (lf 94569274638376)) (node (lf 32438747488291) (lf 14564368581) (lf 1085498367919587504) (lf 125357211287616))) (node (node (lf 14026940553) (lf 106115288719529) (lf 121510330736797) (lf 3326235)) (node (lf 414348759850500108) (lf 140200551866527) (lf 495453140528414790) (lf 14362402902)) (node (lf 441380254091886627) (lf 6241755205) (lf 139104396091627) (lf 139649252048936)) (node (lf 4228259887) (lf 53332287348821) (lf 2089191) (lf 16107044931)))) (node (node (node (node (lf 319495) (lf 2031823) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 15101272217) (lf 8389607516)) (node (lf 30238650343447) (lf 12953542829) (lf 9371954918371161194702) (lf 3244363)) (node (lf 14966595743) (lf 1613893) (lf 136904835915945) (lf 10201096216)) (node (lf 88859811084653856798556166) (lf 1958095) (lf 62129856897071) (lf 116560447045686))) (node (node (node (lf 24740152582149) (lf 131955757547606) (lf 24740152582149) (lf 24740152582149)) (lf 132503030849705) (lf 68725987057755) (lf 3162371)) (node (lf 1253401) (lf 35738356244535) (lf 1013431976714764496) (lf 3228003)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 8255283307) (lf 102265050841116)) (node (lf 11879653543) (lf 5704933395) (lf 9372022478413690945710) (lf 126456320278586))) (node (node (node (lf 1187857) (lf 16644882534) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 50031738724379) (lf 96114251527134608856825886) (lf 59380608049250) (lf 11275395112)) (node (lf 106113677893777) (lf 1794253) (lf 62129722662989) (lf 11274838056)) (node (lf 129205167038635) (lf 52232775720983) (lf 1085497268139327664) (lf 138551351017536))) (node (node (lf 5570224147) (lf 136901614297257) (lf 9298154428528259072156) (lf 3309863)) (node (lf 1286299) (lf 35738289045536) (lf 495452590436827174) (lf 15435874311)) (node (lf 11611218083) (lf 6241755149) (lf 139104127639725) (lf 13892943916)) (node (lf 7449468971) (lf 1549291054346977304) (lf 1892535) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p2485851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4433143c58da20f12357c6d10d891a8e36886b28cfb1b4433e466d8da219b234cc6d10d311a5636a892a8c871b5432146598daa196232fc6d30cbd199e369869489ab1b0426a46638d7e13521e2c6af07890d6e351835a809f199c027465f8cbe013a325c663009d001e32580068c9b193400346418722190210fc231043d26f64d989bc930f00744c34681872e1a024c6c319131926a628588868067006c019492f87f22762488c31d12211946141865091f714cc4d448ef84be24ba2dec28711dd068600f81a081570074055419f803e067a1e2c3170789135618c84d48b530e5c2d443a987220ea2195c3130655169e1cb85a68b570e5c2d54491872a1242249c39509250ca618983288063006c018433b80420cea19cc02106710e9e1c883a68163007405840af803a02ba056c01d01590ee618e88fa807b008c01e420b87320ee205dc025017502f601280bc82fb082c0be41a9804e06a22ddc39f0b7506ae01381aa89470e7c2de439d873a128a250c39d0941127e1ce849e867f0c7419f45bf873e16fa4cfc023133d278e1d9805c93c3167426584f893bf0bbc18849dd8c0e226a4edc499098527661dd80a307d524ee33786658cca013a335c007127619aa4ebc0a304dd190e321800693ab181c30d49d388b223fa34ec4810c690926124823b00b91a061ad85a70d3a1b5436446738daa19cc34080e3000a07624e8c3bb107d271e2da85da8cf3013c32f86d30cf11b2e1ce8399098d1a360cc859d09f9087e10f823305bf0b7c346804e8ccb1b2c33249bd937a271a19ac31b0669273e21d89aa88ff03b423f49cd8b5e15e42ed49cb863e0f4a4e4c93f0c3d270619b89c0938f17742ef838f0a920daa4e2c38b070e0d3a4e1c2ed05d601724e0c31f069d26fe150873c937b0c6c18e834e93770414471c0830125092e12588e293730eec1e749b7816e035a4dac5650c4526ce1cf83990bb926c61dd83ec935f00ac0dc49ad8a4a13a24d5c6070c3d26a61278039039d269e1e0848307d1269630386348c7f1b4c31f80068d271b4434949a38076073a32ac6d10ca926862c3862691d709dc475499f80e6033c01e499d8a6218124cdc4530c3d1a96352835a93170eec4c549998a1e06f24cbc28b0c09265614286049327095c137499188ce10e24c7c4230a6a00ec1aa498d89a2134c442498b88960f3a4c4c52f11ed261e04f809b0c8d2616051826c9307157430e46618cc2013a4c0c4cb09ed1a7e34f835a92ff04e4181497d889a0f3a4bdc4a7018d25e601581bc92ef0ff40a380c692eb132c2b084de92e7088c182497189c2179c1e8496f8ac225724b6c22b060925ae18f83d492d308c41824891912213a24b3c2ad0f21259629985de8d431ad4324c35b0c921a824b1c62112c3178426f489982aa22624afc5651101257628384e492b7007400f826e92b3137c4abc5e10c3925562858953833206da320c06f036e0804027865f0c821a9c1d342e1809e0b84346c6650d961a324a8c5af129f15dc2ea494d82560c0a4a5c25704d9252621d861e847f08fc02e494785960c0a4a2c57509d1250e128824100b9250630d893f8bc60f3a49ec59d090e18da49dc6d50c8524e6303861c926f0eec1f549358c260a4a499c5b5047e1772498c44b11f924be16a826c842308440e7492d866213a2495c69d06b524a612f82bf05290bde17a82f700b9249e3eb85810fb5193e16587c685cf19c41ad864f0d490b9617282e6924b121c31a49238bf22102490c2a910d503fe07f829c91e70a24479491f83ca07a42a081da923b0ec420f84c892370bc4179805c923305e40e749178aba188a48ac4cb09f5244e0468750922300a447d490f897e132408f816c921b0e341c586269217019c182490988421812483c8e906aa0d5c19783b8920b00340c54903857e0bfa480c6070ad6187247fc60d0c3d23f61e985e30c3d23ee2f885f3067d23e620b860491ef107430248f58aca07a2479c42311e314d430248ef82d2108406b48ed80260c6c18e835485cf0b9c02e48eb834a23aa0d1c1a304e923ae175827491d30e641cd835691cf108c30248e589961382471c23d00b923860e781790315237e22980fa91bb108c46dc2870c092366143877291af0eec1e848d58846234e294860491a30d5c1aa83850771233e1d885de919b116431048cb8996217a464c66b118f1b5433948c5850a1cca461c6d50d011f963f2801291830eec2f648bf87620d5a45ec28905061f7245dc6f31012017245cc3b1099122de2118419106522d61dd83d29167107c0b480d6916309342eb48af849a073a456c423081a2102455c24d0bb913c6278863291530b5431a48a7809e0d6c33086d50d3922961658300914711340a084ae9143121c257489f82720c1244ec4810c61226e22c861e9133059c02e4651849a054c1884033809e00cc32f86d30ca1225e27c85e904dd225634d8669809e193c334417d82fa06aa449c54f0c41224618f83d0911f095c446c19904d5222e0a383029113088c17f4647800e013c32186d50cc1191600386470c89221e26584de910b001c1ad86450da21a7a441c46d0c4d2206306861c90ff013c11b865f0da61a2243ec16102a201721b3c367002521ee0ce859f09f121e61d18451096521de2208483095d21d619883da90e70afc438c22b0601) (ReplayFast.packedGroup 6 0x184c2458a508b43184c16b85a10c6525f652b84e506421a52048c09112fa1dca33fc7650cfd25f63ad85f50eb225f42f7877692fb0b5438a894b014617cc3b4467f8022003c34741e5858a2882048c1e501221eb42fa886a85cf17d43d6409183ca02443e187ab0d560b9c399883312fa19fc3ee82c5044625fc4f3497d85ce25f450c87dc92fb1ccc419867f90ca0ab4157878d0ea219fc426897d1476215a4bec61310ca09643fd83b1098a132424083f5080e21041dd83d1079e17b431a863106ee111426584cd05ae1a0233fc2af0ea20ff433f89f312fa04ec226848709160efc06380fb149612ca173c7331066207438382e70fba08c41828133028604e43a8830105620b14160878d10da19842fc865910820fe41dd8a2f142207a2355c5fb10d919fe1fe82af14021d42173c73310660b9c52c82ad055e1e343a8867f10ae1aac3134a5b8902293e2ce86308d57207c40e87070ff6153c2c6857b148e109c3fe467f8a1e158427284df0b9e27ec19084cb099e293c1d386ab0cfd0b9e1738a59844e27fa173c8330e660ff440e87070ff60ab4157878d0ea204ec2268879018e03d41e78a5301b603741dd8a47016215541734a578aa2295626684de94a70ef421e83ce94a30b6431a4a4f8b9206dc10181a0935b0cbc4d64a4d865e14542744a4b808e0ea405886710d5902460f28091148717d43cf4a1d858a25fa373c231145502460f28a1d0dce290c0484a4793f607a40f380470086291a048c187001a0242524c52f0fb5291e12c81d303a2075434f86a50c8a19a41df80dd013202024f5c7cf13d5290e15689e98bea1e52373c6e713d128d629787c093d328d411189e9147b17d43bc49e9947a27a45218302948b0b141814a3d827228f43134a35946a0c04521c2c5148317bc51fc5f50f5d28f615885890e9d28ee2c0862694670c7c46b4a318bea1ea2373c2311466141c2948305028e04cc0a1813914621b9c3de873f05621dec2b081e912ba173c180837b0c8128c6283823106020b04313854f0b9e0e442f98a3107f20eec1e8836f074e1a9c32f8a39803a006c0644a378bea1cf2519c231060a051c5194a358bea1e4a519c2fb0bea0a2c47b87a2946317d43d04a2f87a200641bd8048945b1a6419c84f69457051c1824a29859a0b3c3254a278c260b144924a25883a13222ddc5490b7525f61fe897c9447184c4924a218c26282a50fc31f09c128762fa8718943710f422486a494330b141804a17858a285611883009417167431941e583ca1f144358a0b0bde21ba1f6c0a304be261413783ed01920b4c1688199005e284e3258699067524560cc850b122925ee05183bb07fa24bc4bd83ce94170b5412f888d132f17c443041e5932e07943d887c30f6e1c6c12b82ad0ef60abc39f8a11035e28262f987b893cb17c43df41e5932e099412f89e50fba1fec41987330e0e207450582bd05aa0b4c168886d055a1e34157828f0ea20c442fc884107f20eec0518a09035e0f441e780c7088a04dc334821703ca15041bc86a49423153c31341238246049c21c4a0b8e66097c4a580a3108222342fe885e940b0abc3a849ff855a1e324fec4850916229a4f9c02f028a03324f2c99713ca27f416a89ff05aa189c2a7825f13e60ab45018a05141606be1fc80a3141209bc06481af03d1283e0e984d302ed283601681b8940b0abc5024a0b8bde17cc4224a0987f20eec05183cf01e2031a503c3bf01360202502c5ef0ea9280e2f78790940304ec22684ae93ff17bc41b49fd84be261444687e893f7089402081e893f3102c41c49f78be220ba4fac00f0d7527ce2f787e093e317c43ec49ef877e0f3a4f5c011001e1b124f2c9e505aa17bc39b49e584be27924cbc99710d61ccc3e182bf12fe20144f3c75105621e324cbc2fb04ca095c4f387350f8a0afc4c2888d06020c0c42188610462051c433884f0a2e10244cb49e793ce1c6c4f5877b04460c0416589ed8bde1f1a4f5c7b30dce0ac439f813906060c1416582c9043e27a63e085890c4d279e12b89e7057e223440285f10f11279e12b89e705620afc446897f0be21d324f3c2bf04ae279644689d98be21cba495c04f0d9a169a488c09711dd001e003868503b1232607188c901592016111830090030b5412f88ef0fea09aa386c0110e191fd60ca87f48f970b443e547fd8022003c36947f983a2191a3fac191130d1fc62b089a88fdb089c2e747e98be21f962f9883c8f97097c0ca826a8f3308842a988a68ec3096c12e86448e43095c135470d801e1bb2320c10b0c811bee1cd891080271c1400946f38df61d82377c70d0e411b5636c86d48da71c2436946d18dca1b42362c6eb0d891bb637987e48d831bdc36046bf8e021afa35dc6fd0d751ace38886b28d1f1b7c347436b8dde0daa18ec02906390ee61cd83b882fb009c0be433f87360cfa19dc39306750ce61c9833886770c5419d4339862a0ce21b5c6ed06d50046008836a801f003c1b540138ff2004a3b0c7ed00251c8640080128dab1c8400946d38ffa004a368c79900251b163e580128d831fa400946bf8fea004a35dc7f100251ace40280128d1f1d84009431d863a004a18dc31b00251936347864c8d0f1a3c34346778d1e19da338c68f0ce11976347865c86b71aec1ad404f8d76013a003c6bb000d1aae35d86aa8cc7)) (q (ReplayFast.packedGroup 6 0x6bc3e286070bea1e4c34487b1059618cc596860516221074577468993da1fc43ad81af0f8a1a2412682430f821dec3ccc56512711a26504802b0fe21d6c58981cf031e17d43c9825714222c4211bc2c7059219a432f86890f3210fc2278b170d4a08dc5a2c6090ab618723ccc65f0d12187c31186090c161e64453856f046d2d061fd80ca94132d045044b4388960ff44e44b4196822c442fa879313cb0fe44f24b418f6e2d042f787c70f6e1eec20987f10eb62c4c4ca87b10bea1e4c58882cb15d628225a0c7f10eb62d0420b88f096832c4425287f10eb60a1457787b0967f08d43ccc5630f312cf635b84928c8f06540c8864693cb028c06447f18fe2279259dc0a313251fc62f985f50f26095c0cc87f116212ce605180ca966f10741d88357007a01cc03a8a25098e2cd621a89bc965f110c4534b1193ca2c443d885ef0f8e17d43c98b2f146a1d6a599c2cb0e412c460d787c51666141c5884b3391ba1c6a598c59d15712cbe479871a965b147c29887bf0b3a1f02595c61f0c3a0df421f869e9653181c30f84a713492c9e180830515ae0b1c0a488a695eb08bc57a44838912120c4534b2582720332591c52f0c092c8622589aa910f14244434b1f8a1e06da58ec54f12712c6e16682cf114d2c6621f8b158c16187a2a9c55316292c5e1108799114e2c56304861c9627141c0d787c5162314743df852f0a521f0458687bc961f157449c49818a1216744c049e18a122782586c55d110d2c2e18285cf02860e9a584c5450bd92c1e2258622960b1674581c6070c612c0628584cb156d2bfe1c5833495fb167450585e109ed2bee04180bc95e7183c5794af9846206da57bc3bb07d12bd60a4830495e718444534af18996066427c464f8c2218c2273c0a307f626142f583ea835f139c3d881af0c9e1c6c577c7bb0bde17d43e3879315db0b2c4454ae98bbe175410485be95c3153c4d447b9866e0fba327c7b90f82139c3d8852f11e6193c4734a3584ae2ba24bac0a3018d1ee627387b1035e1eec2f785f50be217cc3e387930f7e1ee4165893c89cf139c51a82ad0ef6139c283851d0f7e14a44ba87bc89cf27942fa8793035e1eec46e871b0be61ee4570875b132a105c2734ae191ba1c6c2fa87930332095c508c5f30fe3275c3dc473f889a26e2273c97b0f6d06be0d788f715c20ab43bd84e70f7a06bc2f887bf0a6a26243ad87f10f81139e55a81af95c20a143ad82ad0ef60abc39f84e70f6e0a1c38d827b0f26095c2f987b9155206bc21d8a1089cf2b8427382850eb617d43c98aed0e36095c2f885f30f7e1ee44aec19913ad139e209846d0c0a189c1ed854f063e139c4ae87bc95db11b42098169050e13243028ae786920f6a570c9e5083a2b842f787c70f6217d43c982cb0c0a17cc3dc8ae70e362bae051894a95c314a429a8ae103de0632570cae111061eda573c289111e1d6a570c6270f6210ec57388f70a6a14bc3ad8ae10f812b9e3d88ae70e360a24327c2810c9e1d6a574c2cb11192b9e5548a0895cb028c568464f8f26095c2f887bf0bde193c4464ae1846217c43df850d15c12b8e11888a495c317c43df85f512a61e4a56fcab515bb17d41454adb82820c1256cc13b018d0d9e0c1836695af0b2456ac13506052b4e34b8338959b005c1e8423f849e08fa563cac715992b4612b82cb04d92b1e5638ad10a3a2182568c52f10ce141c26585f50f5a066427c81b70b86137a567c3390d321a7a44ac4f909ee065c44a4acd8a6a1dd2565caa9159317cc4214895912a0ce2563c52910b12b161d8835893c7130c264849d13c52b0e230849709852b062f2863294ab156452a4abf814202743234abd844e255255dc607059618d255cc4870c612ade2b584de944b0ec45124677852a01f414982950a82038c33b86a4956b14a447b4ab38aca1872558c785155f0aac3a448d787f2235a556c44b0c352aae118889e95530fe44dc4aa781b604b407a4aa585aa288a551c25f05aa2232550c2d305a2192a54fc60d153910f606f843c953b112c30f4a85901e2a1254dc4811349041e161810706052a661d385cc820f041c14a4a7f84be027c53f4a978d3e133c3224a95843a0b341804a93918619824b8c32712e12a4629d88a6951f097c446468b85aa18ca11cc68b047115c62b8835b0d8d2a1637c87eb114d1a861178a8488bb1a8422e4a8d821e0a52545c4550ac6186a544c95b0dc52a1e26784de947328e452f88a6950b050c1824a838b3213da540c33909f529fe169826c92fb295c4be855f0d2929f60d081b694eb208c008800f0ddd1a7634e84c28e1b202438649f594ea27d253dc225037929e64f585870fb529de0178137019929d62c0858d10360044007801293eb21544098587002227d2539c3b1098929c611382310ef929be16e82db0cc129b609f84b294d70504181445f8d6a117a534c2c51009299e26984fa94cb007400d80ca87230e441cb85cc94c70e441ca84b094c300b40de46b5879e0ddc1e8445f8c921ad422f4433877a037c22284290865297e18b831307a1297609982c306050b0610e82c1060129660998113018d10a61de8429079d10f61de843d090a10ca335c3bb077e19ac058432b8cbe19843488643077e0f3c1e8837706552946085810d0c69292e33c814c945f0e5c1ca863094030c5c18c85ec93cf) (q (ReplayFast.packedGroup 6 0x6d452085ef0be2218c4b3877704ae223411983cd0e6e1664211890b095508ce1e685ef0e6e08cc2cc89670eee17c44318423095629040cc80f7106e1c441dc85f3108a209438782c70592192c32a81b5077600ac0188357159a0ec41fb8850879b17bc39b859912ce1ddc2f88863084612ac5208257104a1c3c1e6821d045e19a4164888c8957236c3f043cd948217bc2f8886312ce1ddc12b80f7106e22340fb84ab046617042f9884507761b3c1e684ed161216a21e6ca410bde17cc42282570be2218c4b38777033203dc41b826f01522234255850b10b6166411983bb0a8a13442f684ff0c12171c1f0886f09d20c7c51d843b0799151652085ef0be6211412b85f110c6259c3bb819901ee20dc13780a9111a12ac285885b0b3208cc1dd85450bda13fc1f088910b8f07dc412870f0b02161443787910c1a088c11282de8a8b17bc2f8886312ce1ddc07b88370956142c42d8599046617cc42283bb104a200c2f084ef0a8a21441fb89a714361a941e6831f06f213a4310858110dd151610b83b10bbe153c2c0861d10dd12ae11985c10bde17c44318a4112ce1ddc0cc80f7106e095c2f988450776209438788030956223413781b903ee02a405380690c9619a4367854509a6134432285a909fa0f8456645458bda13e42a285a88b3314bc11944ab8bde17c44318a4112ce254c3bb42338bde17c44318a4112ce1ddc0cc873710d214341198287095508ce2f78737084608ca255caf90fc108ce2f788690bde03dc41b85f3108a22cc42883f70be2218c4b387770a1a29040cc8257104a1c3c40186050a52216c265826f16ae13ec43d81b7015216641f382330b8e12ac3348a1a916717bc2f8886312ce1ddc2868a410332095c39b826f036e06e404b8231005622cc3f049678bde23cc39b48e58106035a0ddc50b11c903de2f785f110c629040dd8777033217cc42280f7172123e6294838186620d3c1aa8077007903de04680f6837717bc1c0885b01ee17cc42285f110c62904046808b0e6e1acc051817b02fe1e444a58b7d057a03fc3e382bf0fc20a140dd48f1857e252a1c0c0f70bde022c0c086b281ef17bc52085f3108a1d5447880f710a2086439b841b07021f8429fc53513290e062f78a410be621143aa88f110a2086439b80890d6603dc29f838102820c14115817f0f2114fe14482190e6d0e06434885104321cdc20d899c837706ec434421981460fec56c41bb8a6223e207bc5ef01ee21bc52085f110c617cc4228777082e06643aa88f110a21c840dd8141057e030415389730f2106ee12b819904de028c39b87e1050e18144b38507033206ec42d852310d207f611381b683772af4297886881ef17bc52085f110c617cc42287770332095c3aa88f110a22094387845301ee06ec390826f015214fc1c08199043207f40db895503ce141c42d854f125914fe52085ef0eee17c4431819903761d54478885101ee1f8422985f3108a1e4414f853f0f961f1a29fc257104a1c3c390826f01520e0647f82de837717bc3aa88f110a21ddc07b87e108a629042f888630be6211420b819904ae04fc13780a30e6e0a1c07d806500c206ec283860481ef114c2f78a410be2218c2f988450332095c412870f1006050456b8a8f0e420b1c13780a701ee08bc18240f78cca19a433a86230c3e287c29f80e50d4a0e0407b4a8f857e2a3a478cb8f001a17bc38883b911e2104c198852906aa023c0698ab491e32e3c00685ef10b6023c20985ef17261ddc14488f0806b014c01a80bd01ad2e3e2f787550d662e3c42d8b95148217bc2f888630996104c38883b90be6211429a8b730fc2022439b80a302720314015835706aa0ec418f88690a1213825cac5ef10b61ddc5c9c5ef0be2218c52081990a16132c20987110772282443781b916ba13840158869063e0ec41a84b8f971e17bc35985ef0be2218c5208777033217cc422808917232cec39b4b8f882617bc38883b90a562e3c19881c506a92e3e29584130c092e362ae84e497170a8c4354b8981161d425c3c5ff10bd27fe4ff886a959f121c2428ace970b0cc45c1c52d09d12e06151809096572c445954b7f8bbe2d642ee45478b3207542a3447d86c211f25bec561110d2dee39e82ab0ef1152e2a5829c8b4b0b342d2863296f30a8c0604b7785521c4a5b7cb6f0bbd2dd63038a0a96e714d420e899488fb0da423e4b7188b20f3a5b7c38d06692db62cb850496d71f44115878096d306144234b6787fa262a5b2c5690d492d8e2b5888096c309642f64b5f8c1a18825aec55d110d2d6e48c81aa93ab15744ea4b598a9216fa5abc4cb0a1213e25aacb5516ae20ac1fd882896af0ff41fc883896ab1c9c39583f70e512d4e3328675114e038c30a829496a317ec300886d090e21025a7c335069d2d3622c8aa8969700340c44b498e6e1cd44cdc60713352d1e2f18630965b207c2bd858d0ff92c5640f85870aee1ff2589c085087122e620888b8962318242ab861c952f133454b4aef8aba258a50fc447162918fe31f86910651284613e80b501ad282623689ed943e0f6a3f8c1f7096612bc03881150c951f0e06087c28f8b19f4325468983f207d427c415f80760d5a0a7c15f029e01720d7c06b00ce12c2060c7f10eb62c442fa8793141227b40d782850f620b2c4a580c1060506be3f8875b13da) (ReplayFast.packedGroup 6 0x303445b4c0f81121b4a606cc0b078e0fd445684ff17e630243a84c0b964221aa604c2a9144e1f0a603c2a50f010b06033814a820f184c12c8a450582041c0a582c500da0c02602c6b515e52f5e0118bd695272a4c0ec4c03845e28a2600c12f027a192a5ffc2a50f752b561678ad49427121c57b43938726284a5fec01d004226c437a4bfb96421d4a5fcc17503412fde51380c094eb29d43408630979f2f3c4194bf5828225ca5f9c8a310652fc62b5895897df1d440a08a450f8627744358bed854e2fae4b9878c979f2c845e7886a951b184c12c82c5052919de54686768da305fc3684be983021b425edcbdb039d2f860088be08f8b007c3e24be7855e024a2c5c567008e07a2128c2510bbd05960b2815300b915e63c6858b0af20cfa5f2c5830aea0cfa23dc47b0ea116460c086d28afb16442be833e97c7244c4194be1801e1b525efc2c704420c025eec46b067d2f6e10b830097b302344194bd7806e01725eac2b10ef12f4e590873497a3021c3694b6d831e0cdc5b64bcf85520ac43e18a690f192f3623089bc979724cc02e447b88d211ec19f4bc981161b4a5e3c1850f192f162a78bc3863e138a5e0c00f00221b025dfc011030d2ef621d8b5e86670ccc5ddc36b001e004418d4bb988ea16343134bb7940a21aa5dac46d10e929e62388463067d21f63ed857714f1185e43e861697671eb4156877897630ab43c24b9b857e0c0a1aec14712d9092e1ae824a829f0d740a7423f86ba08fa007c35d001d00461ae801093870d744e142f786ba0bda48dc35d123509261ae824892870d744a1489986ba2262172c35d05c901761ae805c90fb0d7443e4b89854e1e3259cc46708ea0cfa536c2a70ef123a613d8604904f01dc03c81ce903f2e243694813880a21d2408c2ab0ea1202609580c48f9f0abc43047b588162c8a3cec50f09bd1d9658e892c8e4b25e41aa4479948a1f0a1cdc85f0bfa21021ccc8330ea211e44354371895e0dc4258435d86ba207a1b1c411097d0d761cc87650f6a1c941ae87cf01ee0d8c13f8ae50f390e661cc881111ee14d41b143998eca0d743e7836307360e6429a87b50e4a051c40983fb1012105c1ab85f500562ce43ce481381ee1d943da872517362036243892e8f6b0d8c29a842311d10d761ae87658be620321aec36311e61c941ae87b501ee17d43ce82d515d61e721b2c3a514d90d761ae836486c70d8c3b2477f885a2cfa1aecbb1104e181c1ae83630eca18742ae8565102606143bf4bb18c5203dc40f436386c6207a5d7c563175b116c3114bab833227823e2c7c503412ea615087c2974f29145d2c2a90f852e8e58f8a870341208e287881b8aba256240bc14112d10d8e2fa80f710361f3c411872506ba0a1c1b1879d05aa1f0c47385290a3a204c40b8abd053e1dfa511c4cf02ed208e2fa879d04ae17c42f9881712ba20321b1c5f306c6204407b881b0f9e20345868a231742208a1b1c80d10361f3c1b18725174617d44c2879c9747095c5cd4ba185461f0a5cec2a70f85206e40d8b9b8bea1e7240dc35d073f08c45cd436388420d8a1aec81f06ba206c1cc839f0a5e17525ccc2bf14d527d601886550c9526ce1118a2a8d9705243344679833209c21b2c2a310450d761ae881e86c705a4365435d8a9e206c1b1836506ba204c4fa86790bde2e821aec35d03de135c0d6818c86bb206c3b2835d103e091429889b286bb0d743b248e9807623a2485c229114d0d7640f835d103614c40df89b286bb206c1b2835d121616545cc881f0a4e2e725d0c939104d2e7e34a821b04521982485c81b06c60d944fa890b102e153c26584df07320e7c28388ab103e1f3c07b85f511e617cc3ce872515ca2032485c51b12152e763e789b3042e17d43ce8b9b914a03da5ccc527049a26ca55fc25f157d2e5e21d84be972b147c3024b938222031a5c8c5c9171f217c2ce886c971b143c1938b8c8bd317a41354b5190ae21942ae886a966f217451a87a8962f0d641a8851d04292c36303892496131e944298a350fad2b3e5678af910a6143442a4af98a16143c42e4acf8eda1dc4284876e957f0b541354a83882e21d253ac635040a18c252cc04f0d9929061438908941f262414385c6940f0f64274466f8cca19bc05849fd90b60b2c3d249e38ad226b622786228cf3160c2ba8a74829719e40a549a7854a1f0a4cac44d0776262e1fb83ce92d71084144899c92cf119c3134803862a200a335c3170cd5242e1cd839f0a09234611a8b168657297c19547f194c61fc2241c3950905191e00f86469167007455f46178d96278a219c617086522461ca89fc904b23a44684803872a2b3a3fec3f713151c3e2868b0c8c7f0c4c31f466b803a19aa2e3c52f166d10f630b843c8b33098c507426184c2281a2a2c583135913fe2fa8b50867f207c3fe421580520cfa106c20d042a1532276c41f15890ee651d8581087625ac2744233877a0efc326869b0d4a0ce454140f78bde0ee43f084ed0eee03dc41b85f3108a08cc520897b16e62142276c5ef0be621141198a41014617c41e688628957143457c43b98bde290411985f3108a028c2f8886307720f360cc89928773290411985ef01ee20dc2f9884507f2028c1dd85f110c6209412b826f125e031c0648a59033a019c5668032846717bc2f888631482259c3bb8199079a)))) (q (q (ReplayFast.packedGroup 6 0x1fc401a8a6b058a03041548713114617cc3944a6b8fe200d40acca6b0e260aa438d85f502b21c623f8c8330fe200d44268bd3168621aa3f8c0350e6621344198147148a1f0c3f8844d14d30aa43a847f1806a1ccc426883307fa051c3838ad511160c144bb84af05961fc4243866d016327bc0584a19862e0c4c1e887e2940f0ddc608498f803a1bc44bb86d6928f2b5c5cf8b26924b15ac3114035806a03dc49244ab833212aa413c8271361249601a886c904f1a5c19d40b58c0e0b2c05a894b07c62692290c5f3107113c630380b584ae0b2c2f684f1166500d605a84a7104e00d4144899d0df62e541448520904f108c01a40798456286201ac84d006a129c05a80790fba129c479882680f3106c14485f1133a1bec144841b007614d44c78357065a01e2413cc2b183200d641387d1016a1e7c1658035106a24945868828924b209c2f98832904f00d46098035124a02d42538b21104e1eb2492c03518152326152878c904f0a2401d853505962ccc0c78bda89eb1f4415482b101822dac50c403589ea108c01a44f5894e00d414480b5133a2e5427a82150a4300ec29a898f06ae0e1403cc20b00aa01e45ad882689eb17cc01a40ad8be61d1a01ac8330fba00d416584a7017e02b41fb8a6b09ea305a056c2cb015a0ac460b40ad859602b4226875105521f0c0acc613124a2322056c159015a1e3227ac2a9128d05661fb8487059605645998a130c6e13d4290885e928f1f0c464c61304ae0b2c568829513ce18d403e842f119124ee19383d0920f0c9c1ea40ad93de1c1c40e82cb15a20c0456b8229043624ec05646d1872e0e5431b4159890e0b2c5b68b33142618dc27a885e806b30ac2538289016a1e543cf86d10ef2108c4ce87a90be61e84451873d006a1e942f88b7d0f4d00d6144899d0a561bec01d890702b2021c01a46d1985602d43cf87950da21cf445185f30f41228e24383f711451b4605a84a7010e1b42315c2cb1811129e25387d50ed602d43d182cb0c56249e44785f1109118ae42684a7928e18ac25387df0c0e02343a0845314d118ae59485f1128e02d43ca84a7165230bc5fb82570fa61d743ec8199124e245431583e587ca09ba493c7d718461f6c4938523140e28ea611c7d9090e308a5fbcbf70eb918ae28584cb0bda18ac5784c2f8be62ca63ee8947928e02d46178c350596251c6178a6b16521d4a61ac7ad13361cf2594cb290605251e05a8947094e1d64165808d14d61ce24a3cc37128e129c61a8c3901820b2c5138721033217c441e4c39811a0a9c165880514d61cea61ac4a7016a30d45ec808d0e7a05044b98a6c986f17cc4a34c35811a30ce535873c985f02342534c19859630624a3c4a7016a023461787aa894f129c3e88947182529a630f87de928f129c05a8795128e0b543d887d114d21f4c15489950e8130c60cc8c238a1a05be2ce816e928f129c4a3875d016a2fde3ca85f1111e1f625b6c3f716d929a62f98946894f02d42538759059629ac25387671846129c534873897ab17c43b74a69894e29a44a34a8d87760efc0564a698be61da41548bf6894f129c61884a7128e02d4534899b0f5929a60a08a4512e629b406044a794d2129c5ea8a8c9813282c2f2888c97ab121c3a38a350bfa1d32546c4a714d2251c3a282cb16422f3c40287530182150e153873a894f29a41658543151a20d44d28835059626ac2538302951b150c4a38a8d090e2c8456449c187422702546ca690a862aec16588050f1e251c5e782a50181150e4a385430552030451385a78be620a22a1cbd5090e122c242839514d20b2c4a380bf04ae0aa406086130c66285c13888ef0f9622342a185ed077e232454645438a86169c36786cb14892f564a38a6905960aa45e780c096db1c845098b6d0c6d29a64a380b50f3e1cf405a8c09055203045348bd49747143c2b08b7d17452f3e3098634928f1f745e78141128e30aa5e7c751179e1dca365c1350d9530c61658a6a84e3007400f8270985f0b2c60b4c2b816a1eaa611cb210ee930461be84e48c8f09ac13680a70c8d303619384e098132c843d64bd985960b143c94b178c1a2d8205ac5f50169168e1d08b16816b02d443641a387ee20ca0b7c4f90bc2293a05ac5f5109a02d44358bf310d62c845ec40b58fba17fc2d1827d181a180410a8c0918561c2442f884109fe30440b780b3016a068c43286d302fe2df43c641a38076308a0b7c03b04fa022406b86d3034604740bf816f0f1a300c616cb7d10c930ae6048601042a168c6068857108213fc6088c298076309e198852d06a930263008c08984b1c2442b852d06aa060418d4c038a66300a611c533047e24644764c1190660fdc6084c0998122102610c613149d307e153878a98370a9c4b9878a98070ed41ab45a38bea168a5f7c11107d5168e5c385a310992fb654a8c010606300c18245a38fba168c60d8bed0b45248615387828b4b0cc4292834e8b4724843e18833058a184c3b98707103a09645348a4517de04d40a480870c66169402786d3126a168c342817103b12fce4cd875092431804420883307ee121c5f989210ea13076605883298371f0c1628c19811a305e535875097db1dcc046875102822fb44cd886a982b1804420492196422482609cb210fbd30465f9875097df2fbc3b94c0d884621b4211884d0fba) (q (ReplayFast.packedGroup 6 0x1bc48584a50e0e20743e189dd0ea225a40a58063054a23d43c6401b80360b0206ac4550ad2186a048c1c30bbd01be486806f1216035403780910a56242c0e285f30bea193436b81850f2e0b2c575883f10e21e0a3cbc90b00de024429581c5030a17d432686d70f521de403c822b01820aa444f873c8daf1cc438c81e50596030415388710e2d19361448908838b17cc0e2864d107e17d457287a88c9b1b5c2fa8ae50c9907162f9879710ce28c40e2883e8f2f01bc048879716ea23cc39a47978bea0bec16589770e3119363d6879b0dc61e5c32646d790861bd440587e70c9913c61658b74838b0eec27840d589d617cc10a841d131207145354091812201bc31485f50f4a27f447985f30e5a2bac41d40918bea17cc36b890b01aa01bc04885f3078e13ac10a88f78a6223da048c091121b17d42f986d780de23cc4ec85f1107a2b943d3409181aa17cc03785f50dae132c04880c10c2609642f681e513a10246154809115ca1c8a048c6f50f4220fc40587e70e8e0b2c04846d791e61b5a391c7a916fa29b236bc7310dae1c7c391871903ca0b2c060809116ed23de20e83b1121a0d3a0e4c53511ed0356485806f01aa25ac0e48735159228a457287ac839303540e485f3121601bc4cb8a29146e0b2c4ee8aeb173e1d1a51bc5f10f4d07262f9806f0a6228dc4ce84eb12160f1c10a83b1069e29ac0e48b6e946f10744854a2984fe26224cbc90b00de25ac2fa85f30e321ca41dd84f113b124ae48088a3972a1d3a326ca2916e9035606a864d10cd22762f8885c8d8f1ea41658aeb0a8119362f8885d146213c41dd85418be620fa06ac0d5018215040f285738be2214a2a0c54103ca265a2a0c6131305035606a88590c0e17c44298a0b0c5217d44fe4391854a1d4a129c13311450356587870b0ffe20842f8886116fa1e3c51b82a50ea6024650585e30c1e18441808303046a088409788a70642115c1e9406f92160bec03780910a822f6c291858108421bec1d8825281230e44485806f01aa02fc0488bdb0ee1024605f8619078e15cc0608a45143a04ac04887388ae70aa415387390eae150e115889e81ab0e444858715078e03542a0c39100de17d43ac82cb0ee2150406081e517a915063b882a710e21d5a1c8c90b05f60e4405f8adf121601bc1c880bf17b617c430c8acf0a86030430982c504b222745008a17126a1c0c40c885d1352132c2a08b61181a13841de83bf06421a941ad864d0d8e074c2b94543921601bc1c885f1017e2f6c15485430e9e04e460d4543855208c42a1889f0e99150e154892b0462227c2a1492b84622df444f874a913b285c42a439180de242c20e85f105f60e4429486fb113a0ec45ed858104a70d5c2ea85df006e07b41048252913b17d459b8231114a227428687a68723242c1e3839101aa2f6a1c8c06f0be20e4406082c504b2285c42e85f5111a1ea21c8cacf05522e5c4958543183e08c44cc88a5163e0c141c88a95003604f460086550cfa00c40018c0d09960682495c92b0e9e2df43a64b9790aa17d457187a49257088c495885d0bea25543d4492b844606dc00f88a507222a545f6867d174502462398090913b1e6c37187970f4e16740f280c105521cf41538779100a0b3c166823112160c142e485cd025604f42b383a115e6227426345c79666065416583010c6a18cc1178113125501be485806f180e302439a8ac9083a0ec42e3833707f20eec1f483cf09022e5a604c90b00de10844c4852f07621bec069835681ab1bec06a4c07921601bc5f4c3b1083a14bc5ed86fb06ae008c5f44bf7854a2f625f4c3b10a5e24e44d5854f0876177c2ea8a250412226206ac3b1083a14bc4c4834f06ae035419a89c514492cbe56a82cd059e26ac3508b1108aa2cba5edc6fb0b8d2f4e22a88a6973f0c0c5cf812b08ca28925cfc3b1083a14bc1808303042e04ac4de8a2496db04340a54b6b852605cc0cf406f8be201ba514c607059e2db44c78b3f127118ae1188b6c80df17d4037877510ce218431587ac80df17d4303806f0eb21dc43b782cb141501be2fa8b3700de2b8c3d3406f846218ac371879b0f2e285416682cf145218ac3cd86e30b3a143411889dd121612941828b6b00de17325cac2a50f152db616682cf14512dae1188a95142a0c14167814a96b70a943a5490d921a0cd2594c5dd0bbe15dc2df4a85842a29ae29988be931f110c30f497797d2061404382ba921718a41e381af85f606ba451c1430cc119be00e866e88bf117c49f480783ea21fa3f8c3190626138c3f741af835e1f8e01a871d0faa1f443ee85f50f2a25ec378c5f30fa506be01a87f1114625dc393882b106a222c16280c1059a0b3c40387e30de228ac4cd89ab0e8a113c21f8c07168a242a065c1af019525de45187f1131e29ac42789770c0e18cc1818301127226ac0fc814302660df429d844315092b56303863306062a543508939135604cc330837d0a76110c34a4a6b8fe2228c4c78b4314c7222c51bc2cb05cd28a63038305028626ac5458553165d263e01a8bd30e55228e3f8803501621c9c41585f515da1e7a058c7f1006a02c439588a312ef0b2c2fa87a2914717d43d1852195d61482058c7f1006a29ac1fe8147148a030456a82cb059e0aa4182898f12ee03345318069145219b451b88a3089a02c256ac88b14d7) (ReplayFast.packedGroup 6 0xc432862905f61ccc01a84eb099612342e3803b0a660ec4562831f09c6153c57483610669171e17d841f0069123605a8773091a28d43d5448d816a1ccc31482fb006a1dcc20f850b099613ac246886b09c20c7c30080b50c520bec39980351066000c43283b1108208541dd8351005606f4111878d173a14ee3098b60891b02d4419862905f61ccc01a84a5103a1c1c4ee8ab70ea2041c0acc9a70f1902d631482fb02b20f7c2e380b5091a1bec614448d816a171c0ac866d0bea2f5417d8629006a1a742e085f30be220f404687f30f4e1d34246886108da28ea246c2cb0c0e2aec24687210c6624e430f81950a76116c340469d85f618a401a86730d3a1af62b988668d3b08c42b988a50f5919b60ac85c7016a18a417d80350cda19ce2368a828cdb19b43ba85f5146a1eb2336c5c7016a15ce4e78a82816b056405a85730c8f23cc3b64573816a15cc33980b582b218a417d8035016a0a240e440b582b2171c05a866d0bea191c5ea467d8c260b2c522812b0d39191e17d862907be19f431482fb006a191c3e18bd90c2609645448295052622742f888610f4e11b4390894b021e1af40d8891d0256240a35ec1910f9617c440a89ed099a1af4481812b14491af6111822f1525191e31482fb006a22742f88861102a1fcc3d382a90be60b2c12b88830e9a20f42a785890f12252c4fd8223015207a402186468cfb08c44528a368cdb02d40ac85c70c520bec01a83df099617d433e866d0ee919f617d84cb0c5200d41ef850b0cfa19be28584cb111e19ba351c88f0f5119f6165866f94121eb205ac1590b8e19bc05a862905f600d44b588550f321e1c044817f0d7502d60ac862905f600d4337896b0be202d4587885c816b18a417d803512d62d742fa87a90be602d441f466f8cde15cc3b6867385f613ac2fa8b088cdf19bc2f885f50ede1e9c37f88150b3519be2fa866f0eb217cc05a87688cdf132c28581590b8e18a417d83df139e27b22e3c15900de17d43cf85c70c2323cc3b345c7859601bc44789f68b37181c1658ae31622171c4a543df884200d20acc59b0e2a0f7c308873502b227642f987290a5601bc39385f50e320b2c337872b127a1cc42c0892c8cdf01bc5da872682b30f7c308872d0e6a27642fa8719059619bc0ac872a8cdf132c03787270cdb11b41ed8bc50c4d18462fa87190be217cc39780b50e51179626589ec8b8b2b84313459b8bea1c6451a89d88aab14a439643df80de094e20b8726833f17d45c3400380de0f7c0cf80030f861c1c40e8a450c2601e412c8139026624d414a85a10c6618d421782530b3619ca1efc19f058a1f0a0cfc3df033e01bc53443e7821e01f433743df80060f1c05f837b81da0252191cbeb0ee509c65608984838b0c7c392419f8b820712001c555033e242c25285c1000607140378220821304240a542218ea221c4158830104421a8a084c10914a2179413641e584e21b44600867d03ca097c3098b6b157d08d619183d4833f1704001887106020c0c50a812f044208d41bd890b094a1704001806f0f561c1c3fd881d0f1a095c5688c010cc219a4336867d0d7a2a34599819f0b8a18dc31986110ebe0f7c248419f8ee620743fd83e7033e06140ba885712fa18442f643e78b3a0f9c50546a38da21dec370862f179d0dee2e0837b00de1f0c0f28b868c5f0c0c180806d16d915562e0837a84670eec11945478aaa151a30ac3f7142517265158b0a8583181c160431986322a5a2a3c6150a8d115e2858af0872700841c943ff8072300a1f8cb73141d0dee0e2800300de02aa0d0c5e707a502ae15388710f1900662e485cd06e60e9a002c0190095000e16281c500de1ccc3e1800314d201bc3b981c500de0b143e182cb0f56180442080ab000a03c611a80af827a0c12055c27d0bfe217c300821507ea00ec153878d04562df41828c25025602cc06b400580de0b3c16682c5000a0bf41dd87c3103a1c1c3fd86b5079e111407888a7171215540f44005858a1f0c182822b1711000e03782c50f8629a40378707103a0b2c3fd8231059e0b345f683050cda04f400280af01562a34001807d15e6115c1e9837b01f100160378707103a1fec1188305027a2fb400282cf059a242c252862907fe0eec001862d15e60fc422b839307a613ac28683791721000e03783bb0e0e0b3c166881d04620b143e182cb060a04f433088c30ff62fb433e86550c5e14343518003034206d400a891f17111a8e33e86550ec200c42f68bf9036918be037881d0e0e0b3c166865f0d4e08c4165862f037a00c40018a7c8c5f08c4037862909d616745c886d706e617321ffc6a307fd00160378707103a0b2c3fd8231059e0b345f683050cda04f43af862f01562a34002800104ba27bc35a85ed088a229c266832a8ebf178c602462f80de08c416587ab060a04f460a806f103a1c1c16782cd0cbe1a9c1dd89b107d61ad431783930daf08c448584a50a1a2a6222fc139018d07160e2845e87cf18dc57e85e50c2209b41f38490838b01bc432806f0f321e340e28939030a2d42326c799178d18ae303889b054a1d420e2c1c508bd0b0630786110581117e037886a8583178c22f41c580de21940e28a150dba1d7c3b1860713562a2c22183010606294446841c580de1dcc03781c50ff61c1c40e862a838b08c416782cd058a))) (q (ReplayFast.packedGroup 6 0x27f4586883a82b3024431481ae812300fc05f806f02b2079410485290ce62ad441883b117b61604048420983ca10740ac85f100de00fc10485f50be60854138846d056e0aa40808bd9144a168215bc03f017e0bec15a87a915ca20fa15ac3b107fe243a138c5f10be6085447b88308413079420e81590be201bc01f80bf17b62b3c418885510ba11b42f241e582b217c4037803f03ca19cc2f9882f0b9a20a42ce82cb04e1079620e81590be200fc0f2846d0be617d410487c317b2184c33e8a0b0f4d08262e082a90b362b942c141e582b217c4037803f05f620bc41684f516fa1d143c08a1d1739056617d85c902b207940c282b483cb082417d84f102b217d43d682cb007e19b40f282ba841313c42b9815982b217d417d868704120adc5ec803f173e1b1a104c64d0bea00fc33789010411193634384f10b9217d429a841d007e02fc31482fb059627f43d4890107621bec32683ff048a0a945e6890e8d0f17d401f8b0f0cdf1e942f98ae51075082632682a512fe17cc104464d8ef22b94317c5f30f051726278803f017e2f6c2e486bd0b9213c431787750c9a19b62378a828c9b08c401f889f0ea518be27885730b9118ae21d8a828b9300fc05f8bdb0b92219c3fb870310321dc442a86070c561f0c162825913561a8454a8a5d0cd20a5449c8b11085a2d92315c62b12fe24aa315c7f70e06206448088a3020f24e458881068b9300fc31588210e1621643ba850f0462285c44f87c30ea60a943c78561142a1a8454a82cf0cd21ab427285cf06de1722315c03f0c0e18ac3e18a1713061db2315c62b161e1db2315cb0f0f321e1c5558b5a89e301bc01f883509e220c44c4862b04fe1e7c57285a68c5701bc41a84f117d220c2083c569020d13c6037803f0bea1e7c57284f10fd117362fa806f0f3d171e2e38aeb12fe1d1a2e3cc330f45168641f8aeb0f51166e3d287230f4d160e49085430e8d14f6445884c8a37181c18183010266050c10d866907221872276c43f0721123616682cf168a229a1c8c56f0ab61a9212dcaed0f4108862c184e884131cf4575874684070bec15d41e592fe0e420acc03f0bea1eb41658257130a2b2209ec18f13c104361528748820f227c1178a1f1635034616289a6816b03b404740ab946a166a036c46117b900fe05a87330c520bec01a803f0e1201b42368089021a00ec36980ab10ca22e40aa80d1040502ae05a810d035a041c3d582cb00da18a417d8733006a129405587c3148a16840f28220815701b405a81070f560b2c055410d816a00fc31482fb0e6600d4036846d082a056405a8733007e18a417d803500da11b420a8773020e1eac165861915c621941d888b90cde04ac42f85190b8e0bfa083c0b50e6600fc31482fb006a10540448709020e09f401d86d3027a080c432810d0302215a101c533047e246209ec1551421043605a8733007e0224369817f0f1a2df40cf4107816a1ccc01f862905f600d4036846d082a21d408680b5007e18a417d8733006a01b4236810710ca253445c410d858a1f0c01f80b50c520bec399803500da11b4083886511720a9c0958322820f02d43b9803f0c520bec3998035082a08c42ff877310ae143c2e0862910be2e3c29b84cb130217344e084e080db02d431482fb0e6600d4252881d0e0e1fec4358607020e1eac16589ab00da1c843198303127204f40978a1f08b6080c5484107816a21ac01f862905f61ccc01a810d0076041c198852d09da19344324107816a1ccc01d862905f600d401f841504b6041a0bac5ff0429041e05a810710d5043605a803f0e66244c05a877310d6181c399862905f600d401f8415103a1c1c3fd89390c3e287c1be843b021a056643a8856821b2c4454a81091636229c4d2810d0605042611780ae820f2d4449c403f816a00fc43581591066000c432862905f61ccc01a85810e12107c29283b109d2177c2ea831f0412165c44c891d098e10ec2408b4707a501b645283030e4201b40fa8108807f02d4399862905f600d4419800310ca107c252881d0e0e146c3d5803f0a7a1dca01fc03f016a1c1c40e862905f61ccc01a84a5106627740838751091a1f0a01fc0b50e0e207431482fb0e6600d425288330a361eac00188650ff60b143e1862f0ee600fc4ee89ab088611540ba862b0f1918be20f853d8076096e30085ff150900fe05a8707103a18a417d8733006a1294419851b0f561dcc30080b5106621041dd862905f61ccc01a87fb103a1c1c4ee8751094a041c3e1815909ae26ac2218455007e2d14464403f92720b3430380030d3e1a9458d85710d0e08bc2f6825b0ec200fc48f4175927214f41ad8685020e201454a822312e60b3c58d801b00c606d40ba891e8a37181c165889b0e4218d431982030c5d123640288c882b302d4419800310ca18a417d8733006a1c24246885f02b21dcc28d869d083e0ec433685d50bba2c5411f846302aa247234ec0b51066123442b87fb10d62e1c3d5860700060b2c4d5844308aa1c8431988a5162207d43404159816a123442f88330006219431482fb0e6600d40ac886b083e0ec428c866d0baa2c542c484630f1a247409589728cdb1c242d685b3113229e426445c7842e088c2ef85890f19056605a8857106618a417d8733006a129440e870713ba1d44083890102b1123605a88571066) (q (ReplayFast.packedGroup 6 0x28c49141438002050c13843a9876a25921cccaa910810dc610a834e865b2bac41c432384ae09643c942f9823a0be2167c03906a5050e2fd800101ee050c4918aeb0f55050e00082cf065a050c09c82090f5e17d41914143859e00043aa8323028621bc1548001059e1f1c15f8a3e865b000416788450be621b2191c2cf000221b2167c00101ee17ec1918139059e1d443d582bf17490c8e4918209062b17ec3d542cf82ea050c43542cd8f760afc3d142cb877a0f3a162c1930b310b0622680f48287050c15bc00104e303dc43641438bf6050a12dc3f907ba2ff20f2c10b172505d600080f6828700040a180f703c9050e00081750c12182c07b87fb0e0e20743d5892304b60b1c16483f902862f4c4e4425b8f56248c104c3f912e907ce11f85310bbd077e07b87aa82eb00040ba83f901ee248a0bac4a50bde17dc40e87ab1246217c4e482570776263c22a85ed09a20fe400082c9125e028c24989b10d6e0c5434a41078bf21e82058c4550ad2188a050c60b131d01e613181d31269017e00486d4807f09ac136819d0336261a000c00101621eac16580a1078e017c30c803f00f225fc1cc4079800202c43d582cb007e14f400080b10f560b2c01f8079020325fc3a840b18002017c058878d007e0ac41538751143a1f0a058c1e3000200fc02f80a10162036442681470202204c3128b8506450406000803f00be028405880d9109a051c40e87071082289c3e182a90ea2150c44f897f0452086c167865f020d0366236841110e902c600080b101b21d44000884d007e051c5d3805e80f3028402f800105520ac43e1878d00f2219408088b8820f1a9c08340d9800202c4426803f027229143e180d90b82017c40e8707054e1e34182897f0452086c167865f0d4e3054083c3fb090e12c41b883a881b3017c000803f10ca150c5c440d187f62282058c00110ae017c050846d0822220c2a783db063e138c265819e81430004419800310ca028402f80b10ea2242c2398a3a81630004419890b000220cc01f813901da000c43280a10a4a017c2c082fb0762177c2ea8545042e07b41598a3b0876118c17f80f5067e0af406c854a81430004419800310ca017c01f80a10f560b2c48583b101621d4423982b10f1a2bac4208407099212fc095849505fe2c540ba40b18002000c43287ab12160ec402f82cb007e215c05f82fb01da04e4146825705fe02c410b826b031e03443c685890bbe176c29985190b2e1dcc22b885e81a30ec405f82fb111205d43b98b1511f6118c48740b187ea101c22f80a31081028600088330006219402f881d0ff600fc31482fb01a2041c05884a5076202843a884730562132425f878d0256120444482ff0ee6085c0ba8533162a177424a8597108218e41fc82c081430004419810710ae305401f83f9014105d610b82230bbe14cc3b94107807e000402f88330006219406882c50f860bec31480b10552041c3a84133866e0d42083c2a7076202fc17d80ed0272227c19182170a66177c58a8463097e0ad424a817481430eec01f83d1064e0f3c35a800100be20743838139164a117c22282ff013a028418c853b0f862e240348889043600ca068c3f5000220cc42b800310ca017c40e87fb007e18a417d80b1094a101c42083bb01a225fc3a8847305820c0c31a812b090229ca068c05f0002207401f82c5059e0b343e182a70f1a29a409c8973113e2c94114893b0065017e000803f00be21340a383030002034408382c50f86077c3a882a50f1a04cc055877283bf000402f886b13362132099c03f0002017c4d9884c820f00fc000805f109a051c42b8303000221ac480878d00be2134162899b134e1d42055c1811791017e068805f000221ac20889ab087621d202fc00110d62074383803f10ae24043c6805f0f560b2c4bf80ab161e1d4415287c306060c0452e8b330286201a02fc05f000200fc42b886b12021e340688411161e25fc4328751076211bc15287c3148a04ac54d84c080bf000401f885710d624043c680d108220af416282cf059a1f0c1528751020e227c0008773007e1c1c40e89010f1a2c3c43282450a660ec43e18607017e18a417d887f00be26ac49c843b0a9e17642cb8631090213040b6811900b617fc2df81df0539041e0008857103a1c1c3fd8107007d0346000886b026620cc00080d103e61dcc5e3803f00021fec383881d0c0e263c28d41f3807e000440e87070ff62b52068c00101a21dcc5e3803f03e6050c114830483e70b3416786070002207438387fb0cd2263c1c8893881a300044ee875103e603443c641f380021fec40e8707007e26ac22a844312e6050c24641e596862132099c00110ae20cc4358001007e24043c687fb103a1c1c597800313ba1d4406882a50f86291412c813302860c0443f81f3126906be24384e682b3105c47c40f387b60cb45dd409180ca03ea000c5f302b2024401f81af035a17d4104814704b6289c1fd8aed0f8629943cd82a705521de42e3873d059e0b34592889f00d200cc33080010086231c43b80e501e506be0ac803f0bea06bc0f28aed0eb1079601f814708f2051c1538aed12e61de20d7c0910ed61e8c165892682b3024401f81e50be605642b985f5007e024410481af04b62bb4586899b12021cf45fb8778841320e457287a283cb298c42741af8c52) (ReplayFast.packedGroup 6 0x1d3428d82a710c2114c35f84ed10ba245c0c188528a370a943a684ed10ba0224397829f0fb22aac1be44ed90be13b43df83ab0fb213c42fa872f0fd203dc3d384f585aa2baa276c3ab0fb20a8427644f1850e033a276c3ab0fb21d34151886110be266c27643a9876a015429985dd16b20ea2276c48d10c51376292892c897b15943f6447d844e298222ec613115110ae3068ab30f1109863e5864b0c8a03741304403813e04b406343ff8c0e17e443142e98c1a181c3df82e910c50eae0ba885e86fb0004036886286e3187c276861c86d71f7c069856512721f821b3c13b01990d2e28c85ad0bad0d2606987dc85ef0274413428f844e07a20e6c453136904063098295126a036c06e87f8818b0a1c47980c5019f14bc47340c58be221743b885f50d4501ce2f78072815f0a7c3e140738bee01ca055c553143e2ebc45388d1015d01ce06c80730822073406280ab097a217c432887510ae132c28489ec8157036403981cd10be219420880cf020202ac10a8355063e0cc45a888570996142426e410188220f641478354819f073406283ab08222b0c19f83b310be1eac432886b0696248c06783db087612dc31e85b70b7624b45a888570a12258a067c81d0e0e1fec38482bd05ee246c3e187dd11e202a408040c588220d2406284c7099212641ec8370818b04ac06780c50e650d26208835906ae0f6410a8499097d03163d583ff018a00ac1ab828f8bf208520e6c9230f5610440e6834906ce0a3c25e83da86cf141c43587dd06ce14b45a8895910ad0d9e283885f10ca1dcc1188952851f07341d5841115860cfc1d9850710be1eac384886512360dac3b9853712a6085c11383110f1a0a3c044836686d721942968b51110e215a0e6c3dd042a141c42f841106d614b45a88857099607341a8831f09b907360d687ab0e1200ac01d81cd039600e439983ff00da1f7448d880906210dae1ee82150a0e217c3d584110ee614dc0cc833106d501ce20883b1091a1eac2fc85f710be08542d2885700e6141c2998773033206ec18f836b935e0d42039c48d076210442d288570e120d3c1ab831f07b206ec26484bf0ee601cc24e8bca86cf1c241b340d984e2104406c85ef110617dc201831f0a9e215c46584e286370dac008800f06360f6a14bc59f032e13f20f7c6130d1507b653881b6838f105c20e847c831701d402a83b516fd034e3ed852f031618140e3871d01a617bc37d88bf0069071e2f985ef038e072603e87e2838f1f4c03e87d10fb60ec4297818b0df617d41ab8795005627920c5c417083a17bc3f1418980fa1f420b8c5ef0069042e34986a881ff121c1f7408f920a023a00dc10b0035038e50f8301060604bc468408b80da1cca03ec7dd01ee01f43eb80e30116022404686c503060aea045c07d0fae022c06840e380fa1f5c04580d10c5201f43eb808b08362ed425340d18df6056203ec08b09ae06340c48b4b03da07bc06884f10c5201f401a88830fbe2c3c46787da81a3022c26b8189031a07bc5a584f10c5201f401a88830fbe2c3c524407d811e0ac403e408b81a2071c04581c90fb9022e04580350bde1f72045c08b001a03fc3ee40d18fba022c068800d01fd034614488e681171b1404587dd01a21f7c15d818503da07bc3eb80e30fb62d744f840e381161d0429880f71336233c3ea40d18fba1b14044871d01a20a9c3d8825901ee17d43ca82d5130a1bc2068c7dd0d8a022c3a0818b150611b406880f680fb1f7c0b881e30eba1ba43e687c901da0234152871d0f62038c4d58b1111020df403e40e381da0f1c3e687c913562c44440837d08ba10ac58b84cb0fb217c43ee407d8c0e09640ff89e7087e19241ad86a50cea1a140ec8669052e00bc0a280e300fa03120ffc2d7052607fc31944f181ee1f7207fc0f70e3a1b14047817b0bea1e5437880a315d623bc15e80ff0f61139e04484c18efa060c362447986be0da42ca440388da0f6a1b1c59d0a1a066444b40d18faa18a401a871d027610ec06886f0829b0eec1fc820915d627941e7810b00ce11640a6411b96222d143c340bb823602ea089c11312950cce01580c4856b0e5c52c85a8851b0b1c10d83008273114c311406d891a01b2080c2590c1a23fc14a83010efe1872055c40313b501b62fd80ab00da1eac15387c3057e0ac4080406d8f5617e4420806d051a04e43a8833315d50a3643588650ff62074383830305920ccc3a88305143e2cfc5d688d080db1eac2fc88410146050c419877301560bec05f8245051a095c2fb82150a6609bc0c781cf00560d8c38482b500d90d8e426814716810ad629983b1082211bc23c406d848a0ec420882b5139a01b2199c0ab057e269a110c333044102ae2fd80aa840703dc3b940ab891a080c055878d0ea2150c3a887ab06c617e410c884086c721940a188330f5621341ff888308da2c5424b843911e21f0c14d863d0ba20d8a101c203015717ec24680ab0f560aa43e183ff11e102ae24680ab028e1c1c40e87fb0f1a1eac4358a2b060608a411b40ab891a02aa22fc5f315d620a2055c77308be1e34260886501562df42fb885e898304ac0a18833109a11bc45c40ab90ae050c05588328927132c5e1448d8c5203da22fc62901ee1dcc3c6845f12da0fd40a1884d106611bc3848865076214cc23cc9330c2d117e3d580c707ff))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc46e85f510721cac1f7c4f50f450e4e42780f700021f5420b82550bea1e8c1c9853f0ed50e4e00087d5065f223c172c2d517410b36166888e85bb285416482c701550b3e5be8254849706b414282890fb61cc4000806d10d1092620b853e847f1dc440c87030a3a03143b8851d099620643818c0d03ef066412b826f111e04444aa81b903ee01a44fa40c58332132c4c98915036e028c04f83390d361a240dc802f0cd1028624381af01460b6c16e83ef01420e4a05bc865018a1cc2004c009016d07ce00481f282cb00240b241cd8012092a0a7c009029d072e004823e8353002447640778012270a02fc00912350176004824880b300244a1405780120b92028c00900b900a60bc81a8804f0ce45334025800203dc36940238a660ed416740138b6a0bc431e400b88b22502004c709002614d40048027004a014400981cb04161c24014802308460d5a004c00b001200943798013039a1acc0118709004e01440e5820b00ee016402b80290daa17cc3608357082e203445d40138e12095400580090d1e01dc19780010d8a1c2402f88dd09e214a40098bab0d75017e03b825700160024347819900be1b044eb86d487530f3412a432f8012002c384848d0d65017e2f98708804b1c2420e870900160024197802516e61c22012c7090052002c004805f004a0fc400942cb844e254a012c7090016002434781cd0d66009435d82cb04a9009600580090e120094011805f0b7a1b5402c805700a200a42f981590a521b0445d835507f228ca1a5c4eb0751062e275818a80e70d2c039451f89d62ca228ec4eb15f114662758ace8a2f13ac5744515949a01ca0d3c1a700e50cf619e80728a2716cc03945058b7201ca281c5ad00e51406280807289db17dc03944a38bfa01ca215c51f00e50ffe28e807287571454039438d8a3201ca0bec4eb02f906a627581a8835713ac0d543898a0a01ca1c2c5b100e50df62818072842b13ac10a435d8a2601ca174c51700e509562f88072828b13ac3014027828a009c1c4838d0e1200a4011841d06a105160138389071a1c2403b80290046002c00486f3028a0d4420b840b0dda25ec37b41458db2009c1c4838d0e1200a4011842306a1017e384800b00120cba013c00b0012095437980270dbe0514384807700a200a401182e90dee14d4412841708461bb402f81cd101a1c42174c0270dbe09540a2870900a200a401185350816209212ac7090be6009c36f82e904a90cbe0ba86c485d31c24209846b06be015c246839d07b60e1425f42558e121074384825516e61baa12ac00b00121bb43848023004a050c36c828901ae057404940278e1217bc0a287050e12009c12a851d0e0109563888709059614a437e402780b205141b084a30052009c28280730e221c1412a86fd05972eac03b4255865e13a20a2c70900ee002c00483ad028a102c2118417083a1bdc02f86ed12f61bca0e5c00b0012072c0e686c500021c420e6c5ef0e11072e3848531004e008c14288ae828b1c2401480230a5e0d5a06cc5750ba9032e22182ca8143051406540778dca17d4384407387561f6403981cd1092217c52080770a52214a03bc07710be01cc0e6884907561f6406c876f055a1e2452085070be60d74278885d044e152c2b081bd0b9e0c7c01585a280ef0734424807300ee20bc1d587d910be21842f7886314820d740b489ab08762b9c264407790be21840e580770f7e183403981cd10920eac3ec8a410c3a274c3a680a1055621743c485230ad6214a03bc073039a21241d587d914820a1c1e381690e020a8414f874d0f12116412a831105ca01dc47185bc84ab174c1be41cb90c201cc0e6884907561f645208287078e0d740b484c9087610ac276829f05d20c441ff81cb00ea016c278825485d30eac3ec82e90c3d13b60e6884900e60eac3ec816906ba132421d84ed10c110ae0e6884900e60eac3ec816906ba13244dd85bc87ff0eac3ec829f0f120734424807302d20d74264843b0e02250c1bec9b510b90d762a18072861f14ac30240d980e623cc42f40a185420aac21587be80e7217c39781cd109201cc3b7837d16e61f62039c19f0b2a0d7406c8861039a2124039882f0142217429783f11312289410a8163061e0ffc3a688cf029b116444940a180e620bc06c88610f4e0d7417d872f039a20543f985ef10c6181c54580a10aa61a5433d814d0fd101ce06c8861035a0734424858301a22174429855d127201cc4314595839a21242ca846f105e10ec3978aa90fc9165621d81ad01b221842c1885d0b3620bc06885948b371d3406c88610e5e2d343f4459590a62b3c5774583835a07345ed884881b31cbc0e688490b061f640a1800101b220ba2c1c72f0bea1e9c15187bf0fd215ce27a80f68a9725bc3c440b7807602dc28d88eb02c9150e211885e8a7b0afc50a45378af62e120e6c1cd10bd146e20689b6839b0734417851b0e5e02540a187d90f9e073429b882e8a370734417851b10c214de3fe87e48a371fa42528171039a20bc15789950e9913b647f87be839b07343df885f0bea1e9c2f9883d154a03da1aec3ab0fb1073628d87890a7a2184276885d0a6e1cbc1ae81cd0fb20a843a6453d8a6e1cbc28d878905461f640a3897306f914de28d878909da2174046874d10be073443084a50bde0a8c01a451b854a) (q (ReplayFast.packedGroup 6 0x1d1441a89750cca20a2330c7270bde20dc33087670a621814067840b105206bc521466593360b72330c5f5111e1e7a32fc533094d19664ab84e2898b0ec4250433587620e34203833d0942131424189c5066912860b581570941193623088748c9725ec06740d98a060362324c3290d2615d2025c01506ea012a0f6c1890c92163c069864b0e3a22f414082550eba07b43ca464b8be61f4c324858d0af627ac05f8add04fe1e544bd84630c95172612c8a7f12f6261410489e505a2019c2e4464b8be61f4c497897b04121204067812b092d07b6286819903d9192603e87d10a52189c21d85f309d21f4c18f88b4820300043ee4035806a04020fbc03503ed031601a80c486e300d41b84261806a098231ac0350f89006e01a801a815700d405540e3806a038a1c8c035072118ce01a8884807f00d401f43e7806a0f9a315c035128d185e01a8af2863300d418c4603806a1b2a0a5c035029508ce01a82328bff00d459545fd806a286a2fbc03516a517c601a8b26846f00d411b45e5806a19da16fc03505bd176601a88b28ba700d444a45cd806a2a822e4c03514950cae01a832a8b8f00d453745bf806a291a2dec035114d15c601a85708b7700d44be45b9806a28e21adc03506b516de01a86488b6700d434a45b1806a1a922d6c0350cd1168e01a86648b4300d4330404f806a013a2cfc0350cbd0fb601a83ec8b3700d43fa4575806a1a7a2a1c0350c9514f601a8800843f00d410f4521806a263228ec035130d0b8601a82e0806700d401943af875e120a0c3c00d030d13260ab8050898f0ecc0b58002898b0cf4203834e89870ec41a744bf80b226f225dc43507b512e61db805e896f0eac49644b587621252253c3b10bbd00d601a881c894b1254241811f02d6128602880590a26177224fc41f02d2120a062c50b018907fe30981fe84430d7c11041a9883206a214bc50d052d0436299810c884b1294212420b894a082a24ec4a50941126e252849e8007131c0014499898a000a24bc4c30005125625f800289071324001416782ce000a0b5c16b000505460a8800282ab0554001415782ae000a239c49500051196232800288c7118c001446188c2000a0b4c1690005101e2038002883f107c00144718976000a1dbc3b700050ece1d9800287630ec4001446f8972000a236c4b7000511ae24d800288431274001441d892e000a20ac49900050ebe1d78002882711ac001441188e2000a204c46f000505760ae800282c3058400143e588e6000a1d3c4b500050e5e20a8002872b11b400143878842000a16ec40900050b36209800282c7058c00141e58822000a0e4c503129d05c62bd892c806b00d412a40cf883a000a01ac035103a0e541cb8b0301ed00d640e8821006a000c07b881d00021f3415185f50f661e6c55f819916e61d8a01ac81d104212942f780f7006a28bc30980ce821b093429f40cf85461eca038c48d0f1901be25984af00e2120a01ac2b70391000e2ba806f006a212c0018171109a034424680f709e2129a037c847109a05c43b5806f01ee17cc2fa860710720f943d14035806a1f540f2838700de21343068983108e000c315861e806b150c40787eb0df205c43b5806f05ba1d240f2853d17fd000e0b8876b03ca01bc40787eb0df200d442580cf0f760b343ea800305ba0432001c00310a217ec3d142cd819e1eec14f81e48007033c3dd8035109620ac0f28003074d033e41580351096033c42880030faa01bc30681e503c6226c55840cf8bde213201ac84d0a4200d43a481e517fe14743ea81710ed60a4412a80cf05020b32290c035105607940f1872b028614822cac1930d2e2a0201ac82b00de00d4395884d0be62d3441c4035909a17bc27880348a432ac43ea451d955e07921c3c29f0f7505c642685ef0b2a214428e87bb02e21f541c387a305aa213429885208b2b2144425806f03ca2c3c5b4451d83ca05c41d3c29f0fa905c642682fb0a3a05c43954213842606aa085c36f0652042c1d34583805606d20f2c1e50a871e8c1c3c5f510990cb61c5838706b106a601d8181011206a20f2c785065a150c426806f0b061dac0f285950a460ba4580884683cb05c40f2459591ba07922c1c8f303cb0af439585950a46079428e858283cb135c395880f0df21dac068882b0be620e45aa80a3077627940f28993159a00bc100819106551656423872b00de0af42ca876b160209522cac51d0a62160e3ea8285049a1814188812b082e20ac10489f88a97159449c80f68a8721343c280f700de1e64425453f8506268a196c2570f0a213419688711096150c28e872b0512033a196c785109a01bc3ea853f108e15ac2a582850aea221c42585310c0a23cc205832d0e5515d612a884c8a971e1429f884700de1dac580884d07fe148629088dd0e5514fe12b884d0a7e150e3b5888d04a914fe426852b01ee01bc30386331272165c2a785651162212a1f2c4cb04ae066448a83e50bd9147600088510a2b06b403644eb8b1a14521f8c5030a99040603c810087df073418842c3858604bc181406f80de21321c9c03100921964329400985060022166c2cd0f4501be1c9882b07de01bc2f7885087df213c07b87d507e213ac39582a3018217cc41c85f507dd13ae4238bb109e223cc2fa825510961dac55e87a287e31f5415180c10a52) (ReplayFast.packedGroup 6 0x5860cf87aa80f3184c14a807901b905460a881608a870f6431340a187f60282079c41701e5146e28d82af0fa1146e157807c89ff008c3d5403f80660b6c01f44f5839a14fa26ac66f092e120c2108542898b0e5426286b28987079426144c983ca1932246c87b033a0b1c2f4440b859209b21e2c3b100050eb6304860b0ae909ce0b28bd70a35004e009866f093106fe23a8626834b13542f6414f8902121c1ca81e509690466286868c80e306943c7807102322d0c3c08119029e102c3c1878d037e1e2c0d2878f00e202fc246852f082e1e442fa860513361de4139828a829f102c3c1878d034a1e3c0388119029e1df451e80f7133609ce5528ba90e7506fe3c6862f034a1e3c0388119037e2d9c3c041bf837e1df43c68273050a1d5c0d2878f023202fc06883ad04a909ce3c682730f0e14a42f986050f06105c1e28780881717cc3c6427384e61d5c3c682550bea1de45d580f6878b01c408c878d147a203407b4273834a1e3c03881190f1a14d4302841708161e045b38782837f04640a787570f1a050c3c081a5017e03440df8786834b09cc3c681a50231047e172894a80e31e342fa877901ee17cc3c180710f1e09cc08c82a309ea1dea038c78d00e2047c1e286050a6a14a41ff83ad0ead0f16067878c875b1c3c3c3411f8f1a09cc13d8779050a1d5c08c811f033217cc59d878280e31e34038862e86970a144ce40718f1a09cc038875704ef0a14343407187ba1e2c3c68119017e06b413b87870a46033c1d8825500e208540c542778f1609dc3bc878d04aa046437080c484ef1e34297878d04e609ec33e42738efa000413b41bf90461e3a08cc78d01ee09cc0df878d023200043be87790be61e0c1518aa50ef509ce2fa878c837f1c5c3c681bf04e61e2a0dfc1bf04ef03dc3c641bf8e2e1e341c381bf00021df414385f50c0a09543bc82770a521e1a13bcbab0ead04663c682770f0e14a43c6871711ce1e3438b8287023109de3c782770e2e06fc411875684ef1e2c3c6871704e713c408c424f88ce0f6a08cc11901ed070622589d4837f23cc3c641a585461dec50185f50be61de427a8782829f000428a8790823f09543c6411980021df203fc07f01460f1205cc0430082020e12f8034804717ec3b986c5170e02e4365808309921ccc43682730232149c26488330662047c03b8039076a008c1ac84050429047e13b84c910660694300821509ba07042c08c2710d607940a78310823320cc0d2818f04ee1c1c3fd885709fe21ac15782ad05461d443c687c30b3214cc127834b0a3e06fc1888051075a04ec08f811913222c5419f86270a7210ec07d80f505c7010c17144ff834a09dc12781bf09fe1d444cd886c89ff0a8415587c316c61e320a7c14f17e509ce3b98b8701721b2c04186c710d62194436827305461f0c30984ff149d09ce0d2827704e606fa363c86510da181c363829f15661e32363c7c310da2194587885712be2f1a264c4c910d61b1c43285fb10da09d64ee8751055609d43c646c7878e069413b86c713be053c04a46c7899221ac39981a5168609dc3378311049f093c03b44c9878e0abc04a41bf837e132418842e3808e037213ac565054202ee44087c281071dcc36580b9170e1b1405d827704ea180404141bf82d60c4205dc27700ee23ec17187c310ca0af41778a2110d9020e1888083017502e636287330d8e1dcc0df80b88243048421c40b98ee62e1c0e682430f1a0934432827701722df42c888568d971b1439986c78fba0004036886c84fb14cc13e46c58ee60024355c7dd00021aaa360c41d08c61262014c2750052067a214c6b5085219862d98b3c84fb00ec20f866081b7037c06d85bc82f30edc24140b397f61d52043c613157100262fa80b30012164442b819f010e2f42059c009012600242c88857033e0f1c35e808782f205fc0868c2d0f190026004884104fa0224059883311d6059435f8087132a1d4235fc03b083e035a35ecc0f1065039646380e482cf059c0aa80508577078c15d454387660142114c1670766000a10dc2290436150a35dc3b109311ace0f286a98762120a033c067006517ae1d885d48b97106443a4269831e09a43dc838884cf17ac13383ea8427246410942df82d20c42064c2690402100c06480c700ce0b7a28ec5ab0b95009e051809f0a86147434c802683430c9c0d08c0c8d4f0ff4225893f15591a9655488448d4715dc313469f8762057420f84828d3b153c34dc9a904a91a5629983b106b1173e1ca86268217139408585ce8567078c159416182c20142235c391135902e617680b904e9055e0ab846b0005093e127834a840f081c2a6468f8a6609344de468b8822189a343c5350cfb033c302467b96fa0ffa06ec0dd01be18ca33bc125092d19d620384948ce701742ed466f82ae05ac028466187620d5a2d3c3b70005117e330828704f60a14393879f0ece095c22f819904de028c2d3466d868e145a332c3b103170d5c0c5803c88bf198413d879f0bde20dc33282d5050e117c39346658f6e199433687b70bde20dc4cd82a10e8919b63308669819e0ba41d884a10006120c21a83091379198633082548ccb0a8c41a466189e2198439386650ece17d43cf819904ae09bc05187b51051199615e85ef106e093429883110c0a04ac52183f50e4e0b543db82a10546))) (q (ReplayFast.packedGroup 6 0x91612280708a6300bc53d451f84922192168c3bb12ea2bac4f28137025a0b4456680328953079424b440f934e01c2124c2490fb612a428a8530849720fc40687a884930924207851f04961a1a207c24b0e9e1a1c20782af10cd103e15087c3153e0926124855287931f6c1f687a907922194143830f132a215441f840f0c0a14d411f83fe87db17d443243c990ca17d44328287070e18141e4852910a90f263d48287070e18141ff88f3047d0c3e43285b10fb6161443383ed0e6217cc41f8995070e0c3c1e445858b62161443245b182ea21921e4c77110ca1f6c2c282550bea03dc3d48aa3079116162c28731169a15022c2c7db0aab0a1c46a453191e61cc21f6c8650a3e219430c8703019e17cc2fa830f107e1ea43b883f907760fb41e4451f932a150208ac8650c5212a42b58867055e1d3c2a788650c5212a42b5886705461f0c309825904aa17cc2fa84cb107e1ea42f683bb05aa154c05b82190b9d044e08a8112835314b40d4417f82fe01c2112c227044a0ad2268c71301461d1a25ac3bd151a19c42d843c98792219a259c3b10a4a177a250c463083a12d211cc04f04710f2615187c0845b08b40f4408f8e66023c0ba871c855b179c1e484e0811f033c0478731055a01c4250860504aa2df42aa44a1855a01c42fa8719011e1cc4142871504aa12260cc850d03f907ce1d8838d0941023e257873700021c740f982ad14760abc04741c9871a07220f9c1f30e650ba6126865e83e70ec42448577095e1cdc000871d05461c6c17484b30e2a07cc298824d00b6147a259c5f515461c62174c2e9039112be314848b81ee1cca244c46308222f82220c1e510e910be2c28070874b265439443a38b7a110406f80f4809704ec06680fb01ea12bc259806100960dd4217865c86b309541cd42978bfa294c11a85b8806f0ed401b835882df0ec436841498a1a16741d283a302920a5c0b786370c62065c2f085e30c1e185c27b85b309122b4a14bc50d0b3a0e941d184870916174c268889110060a5a2dbc3b1083e12842bec3e3086a000a2a9c45f106112a6434800101a5129e42d824780021f5a0d2c19904aa053e3728507033221b400087dd034a215c2878865029e01c412384a70e660ab443584a9076205a420f83e3166a000a254c07100021f744cd8810894f00043ee867908d5127e575884088d72bac1cd446985aa2c321f1c3b1093d0da6281833e851f181c13ac56b0c41053e0d286e510da00043ee85070332063c13a886b029e210419e83890b2e07bc5d0414f83321b9443681a510ae143c432827510d6095c00087dd0ff606c40ca801f051e20cc28d814f0ea20a8c3e182d50c260a4c31c82950172075406f81e90ada1a02147c6e510da00043ee81a510ae143c43281990a0e09d443581b3051e0da44ca8a0486d30ec40b4841f0392120c231829f88220cfa147c9e50e6509d64808856834b1b94436819903220a3c303827510ca0e6c559886510da141c038829f0f86135c3fd876510660eec2a981a4853f21b4000829f0fb909d6147827503321b9443680010fba0da41f187c30d1a1f0c436860700021f7423484c910662334150875088d3170421384d70ff6156c2b785750d5e14421f1c6e510da0da41478275033206c42838191032a0f8c00087dd00e2161412384a687c723bc16a825f0b82181c21384d70ff624d414a81d5021e0f8c2b781e906fe18821f1c5750d0216dc33186390d7214ec1f1849086d31b94436828f04ea00043ee87fb13361d442138ba904ae181c16a88ff110223bc22785e4851f09d41b4819910d60a3c51d8b3908c611a4251864c851f09d4372886d10ca21ac00087dd0ff6066400f826508d60a8c156854f0f8601c415782d50ea202e414742758a0e066413a857d095221ac59684b68afb2f9449644a98dca21b430382750332219425b857d156601c213ac6e510da09d44198b2110d6066413a86e5073621b41ee800109521f7213ac6e510da141c0cc86eb10661bb41cd83bb04ea21ac59684e90c4e0c7c21d83d284eb000413a87dc834b181c12b88ff08aa110c0d246ed8a0e21943768545067d1bb61d880d88dd71b940cc886d0a0e12dc596876510d51b960cc84ec834b0d6c0d242b1856201c20c1c18300e10c76008800f063912a6157864c88d712a431342a5854a01c21b8cb4506e2182c23585f08dc31ca40a188288dbf17cc07b80010fa51b665d5825486c717cc133c2e7082e18a442180bf0eea028c12a821506c6219c297818b04ce0ec236bc2850bea1eb429a88f30c0a1cd41fa8417014620d407b86d5890e24da280c19907170ab40fe8070830b061403841ab923206aa196c38b065a14041a846d38842000a2a3c4d10a8d12262448bee8da3059c00146cb84be0b5449a430f850a0c3a057c0af00e11b1e123807086170c2c24b46c5844e1a3614f80708cf30b54057465d8cba16c2153c2a700e1099e24383fb0146066413782670cf1193e4ca88328c9b1d44317c833132a2102254c4ed09460ab403883ab09d20c7c151846708c611a421d87c30c5e1f9c37a87a1108a1d1c41482d5017211741ea84a901f518be233846308d218bc12a88328c5f265412a875085570aac03845e98ea61d2c3a882550b330ab45be8070890b0ab40384149890a193a09ac13502921682083c5fb020d) (q (ReplayFast.packedGroup 6 0x5a413886070bea17cc12a80bd069a296c00140bd82d2239406b80bd024a273c24b43a18002008405f85d30fb602dc2fa828711ba05a415e87a904aa141c188821712a50d8e138836304e200043e882870c0a00844188b0f0a5220b21cfc7990d190e4647f80ae86970d2c3114363933602321a5c4530119038e01980ab97be2ebc05582c901c50c8e1558032859b0abc4ca8032855315740f84017802e06e214bc5330b250a2e0b288e485130a940194281854200ca046c08d006509fe154803284cf1024019426184fe1a1a11ac2af006507c622c89628317089c2c5411b856200ca062c1e503e61aa2060c163006502ce1e085bc815b05ac2d340338ea200843a780ad0ea609542f7875500021d0401985f30e8e121c1518c21018100ce08d85ef0eaa00843a782550b3a00cc39c80b3070e18142fa873d018a14a43a540c583322d5a059c2550bea02cc39e40ad8c3202b40c5874a815b02b4010874f04aa17bc3aa859d0c0e031455c811b070e234a062c0c50a52046c33e40c58066031406887448237046c143874105021cf4019873900420e7c3a7411b8e26046c13d874102861d140f880330e7208d43a5818b0d3a173a11ac713023609ec3a081430e8a00cc06841f18e261d04019873900421b9c3a7418b80661ce4010874f10461d4a08dc2550e7a00cc145811b01820bec0f8818b0e9507c6019873900421d3c2cc89a90aba1d4a0c5c71300661b6c06885f30e8a17243a3411b80421d3c01987390a1a1b144a940b380661ce40cc85f309a2264a019c03305120a1438987410a2a00043aa403381661a1c0198254818b2d0c389403380421d3c01980ad0bde1d543038b30806700cc01085e90e9d00ce01980b382ea1d02019c52b0db60bec14285ef0eaa00cc06086050bea17cc39e874701660e1c16687130b921d12059c0210e9e09542ce85f3010e1d1a019c18500021d04010874f05461e643a94027880e055a010c0b301ee009c15585c10bde13c4010803304f60a140f88027031608d42f980c504c2181c480872d0fde20ec4d580a3090e113c21f83cd023629d2130c02703e20f1c17d851b09e200842f9828504ce1cd211ac0ed0e321ebc3d28b7b055e24041b1418b83e2008414284f101a1009e0f88021050a13c406880c5006613c42f7826104aa03dc0c58027065e2d22013c0c504aa062c0cc80f70be600cc10c86f50fce20ec265850b133608d40db8843090a1a245068531004d062e2f78021050a13c40f884170a5e09ec2f98255042a062c1d080f7018a00cc38c87a50f4204ec265850b07f6121c4f6843b09590986278802104f617cc39e84d1046b0ea406241f183e209842788713046a1704019855305462d0c3a94261854208d63e185ef09e20084019827b018a17042a981f104a6098414b87130eaa1b6c3a183fd05aa252c04d809f0f962afc4f98a530bee166c2248234852f0abc1558a89052e2a7c39a42978f960ff453f89f3143216b4191886f0a7a1b2c0ea82968647294c22583911281098639e82a1055e1f0c54f87ac84a7095c4df832283e313c41bd410f862e098433540c5818a14bc010828509e21c5401985c10be603443b4855307f20ee430740c580420a1413d875909e21c542f7877705f600cc3b6810f078e17cc3b480c51202099c28d82190e71031601082850bde1ddc01984850eea266c062410f80420a1413d875909e200cc2e085530be6185a059c0b3004213c456e40338b82102c059810f0a5e00cc0e3c5f30429043e3348020816700842e08285081500ce27885ef019e1992010c0210b8205d406984f10bde2c8c3da85b1082e154c01985fd0e6d00ce01085c102ea034c59184170aa616c430c85ef153e03044ee82a1016500862d880210c0600cc08785c102ea034c2a980f709e21cb43da85f5107620343d2410f8b8205d406982550bde148c51d85810c0a0abc27481c70cd900ce2e0817501a6180c2a980f709e21cd41fe85f50be61eb442180a30da900862e0817501a60084301845e804300842e0817501a600cc3ba86d70f6a210a019c253004217040ba80d3090a09542e0817501a614bc3da85f50066043c157897b0e79043e2e0817501a60abc056403387fa04ec22680cd00562b6416080fb132a043c02180410ed200cc12681f10355094e01085c102ea034c27887350e2a0abc1a5871307ea17cc394873f09e2094a010c4f100421cd427885c102ea034c157871316461ed41fa84170e521cfc39340218f6a03dc2e0817501a609542658b230bea105c2a980210f420eec29d80c1132a26fa301c417164517fe2ff89e3075913c62e084f1081705d406940a98152102a146c22312e60a341b8c60306e1002e2b5800a87bf0a041ef86048cc725cc036465d81460f3231bc967037e0092318c79f08ae20b230bc76912f61c52307c7150ed22d9c3ba41ab8356073a062c2ab0e71008648a8021018917f622586a48ba7147c3b84025802200920eec1dd0a990f661ec8afe8b731e543cf81430e31009600780248b63033c59140718ce601c20f1c1e3177d061e0f1818688f3078c23c411b83c6046a02ec05d00e1164e0f188e083d707ac038423b847601c20eec1dd00e115fe2bf80708487090c03841e183c607822c7c59300e106360f1818c8573078c15c45898b1201c22c2c58f00e1) (ReplayFast.packedGroup 6 0xfa40b184810d7507de5a68280829b1ccc138860703ee1f0c5a184070762055c1508059006605342ef41f78c0e2a7c20383b102ae01642ef854f17ca1884239843b0929076614e87c281430adc0fb87dd04e2141c103819f0f56069405088570a1e21940ec820d10d609d61518abf0f85083642b819f0f560d64303827508d215ac10687c284eb266c191420d854200cc229861a83b309c40f281f307621314359886b0876118430389bd04ea1b1a050c271096e153c05084c9165a24e443540a1833e1eac1ac827103b221ac0b88b390b960284399420783ee141c285850d10ae2194496858110d624b42a7893904e107de0d6802100fa1bec12a81590a3107ae207803283b32c7425b41c994aa18ca0ddc28507dd038e30c87070ff6135c3ee816d10ca2d4444087c301c621c411589251566196416482c7060a182c3048377051616f2071c7dd02da219438387fb054a038a0bfc293052a076406f817e82db008408082710bf200843838101012a02fc0b687ab03761dcc13884ed042a09f20ddc27109da005e28581990376005c0fb416d80421aaa06dc5fb04e10256010808b8fba04041388733011617e4420831501460f3427640758a26175a009c01301b601d404a415188e619d208ec82901461e7a009c2af002501d603a846307c6004a06dc01300ea173c2a78463004228ec42b81e50d66093c24981f28027004c1388021020101d60098271004204040108b1505d2008458a80750ee6047406d8151067d047628380130042142c42b83b1096628ec28b805908760e544a28833063e0f541e983f50776055c4204075855e00cc03a8577004204741748772823b03b42bb85cf035a12140c3809281b70ec40e4407995461eaa03ac021162a0cfc20883e30042104451d885705461f0c12c8485055e00cc1b687070ff6004c138808f14aa173c419807512e210cc03c85b305aa0b5c16c87ab0b4229dc01140758822008451d8857002609c41fa82ad075e14ec26581f280bf0a4c14a81d101b501561ca83970635004e01080550026107458a401380be01d400984b90239017e3128055876201d402a81690042017c360829f00ea0f8c02ac075004201541d8816d0026108402c865f0ee505b61d8807503d619bc360805500be1044174867e80ab0ec403a81eb0cde1b040d685cf0c3201540b683a7170105b603a805f00420a7c009405580ea0ec40f5805502d907ae12089c682db014433786d280ab01d41d8805f004201540b584d50d820a7a03ac07502a310444d040ad82861f7203ac05f00ea008419f407580ea118c313407580ea00842508b1480eb017c2e08075083a02b42c3802510f902b601085cf083e12bc0568143106501d61d88074823b18f407ec5d10c4d01d61fa85f900be01d424c86c1087610441ca836b13721c3203ac3f500ea17e431e80ad0b6a17ec0958167095e050c0f2882912ea16e203ac0ad00ea017c01080fd0c6e20ca07ec0fd00aa017c01085870b1200943608151056620cc14d899081fb017c01081eb10660e542e783970932161c08e816d01fa146c4c8802483d702b403ac14300e902b601087dc80eb107c047405f8b5e15dc03a862700be11c40f5405f8b5e01d431e8207015a017a103c5770b5e01d431e854d053208342fd82f9078901d621085af0aee0ea42ed820712a2014403a86a3074e13b42fc82150a4a0e821d4c57708da189a0f5c5770bb6081c31e854d053207ac0bd81e087430f641a8436b88c610445e042e58e620084399428b80c607a2143c565160d073e3b981c18042174a0d3c4ed04e104f62f384d907a102de0d6818c80fb008409e80b70a3e135c0c6827100fa04f401080010fb60f24191413d827a09520bfc35b0d0904f613880b7027a2df4242859d000217d43ca845711e61d7209ec0b700fa09c417281c1016e0b3c13880b706d605fc29a80010fbe0a1c121803b027a073a0bfc0010fbe0a1c121842b084600ec29f817f034e0a2c377436b84e202dc2fa87750db21eb2172c27100fa02dc000838705ca0dac3ef82870c0a1a343e183a107fe1dd412c86130996167422b87ad0c02230442143a184e200041b587df050e1a1a1b5c271161e02da172c271016e2c3c172415d82ba00ca172c271070e00043ef82870c0a0ffc5be80b785ca129c138800100fa0d343ef86070a5223cc12a83df0eba1e5444d8aa306d602da1a6c52903da239a172c07d04e20a1c1a683a111ce1a1c28383ff0a521db41d488590bea0b921d4c34d0f321a3415587c313a600ca1d0c07d0aaa17cc41d83a10f86265414043a18bea1e9412a827105aa223c3234363890e30c21a6c2870042235442a40bd975200ca05bc033054a1ec203ec363083601f405e80b7069a0a1c1d088d310b10e86143841b004218142fa82550a0e14a442a82e58a021e9205bc25500fa02f413880bf016e0b940108a3085cb09c400080bd017e01f405b89e9017a16641734087810e1f0a05bcbab000200843ed80b705ca219a1b1c07d04e2000401088310fa223741ff85290bea1674318407d8c2209c4000807d050e106c01085d306c61814242825511e614a45be876c86c702f44798774817b108c138800106c60e8405e87d104e200041d48b0f0fad0ea613880010c320dac273434d84e2000403e40bd86c609c41d082870c0a)))) (q (q (ReplayFast.packedGroup 6 0x6be1c685ea805300a43ee418986aa0d3c01c820a81a7028c24383fb01a60fac2cb8b4681a7028c24381af04d2264a014c029031101ee16e83f309022c140bb402981a600a403d854b0fbd01ee17787d70a5201ea014c2ef0fae14a4014807b83da0d3436f85f50c0a1c74325879480530bdc3ef87b105de1f5c06982bb0eba095428684c100f617d43e486e900521e5217bc289054e1f7c4ee80f685eb0954179c50f0332115c4d485c3036d0bc61fc850f019626a43ce85bb05ee0c6215dc2bb0fae0bbe0a385f50e3a1e5417782f105121b7c5a682a70fbd0bc616780d285df1ec412b80f70dbe0b544c242bb8a560aec38e88bd11cd0aee2fa879501a603dc36f8185101a1e643ef81ed0d0d03b607682ba856703b4159409381da024a074c0ed01d103ae07680ea80670f9401942e388ca00ca081c10300650416082803282b7056c01942d388ee00ca168c62909350b0e314849c857318a41ce42718c7a09c215bc42104e10ac617a8270855f0bcc13842ad85e209c2155c50504e10a961778270854316d4138429f8b5e09c214dc38504e10a6631d8270852f17e4138429387f20b42119c5e704650a2e52f8428844b050c2e441f983f208920a7c44d029d09d61898648822b158408a416f883e05ba139c317096909b613c8272847f147c11f426b890a02da114c41f045103661ae80d884bb00842bc424980422f9203ec5fb00f908be2bb83f083ef008458a414b8aa602da0a3c5ef00f9041e0108248816f07dc3e840998a1a0b2c3d5406397be0094115887103d20c14164806306e2052a04ac257057e183447f8929110209b421685630bc901b622c88fd062602aa012c14303ee025404c85cf00da2ee42bd84c9004901b604a800104e2041c05b806c8133051c0008271012a198c0834095812a026210bc70700421c0a050cb1115ae028204ac00101ee085c43280bf05f6025210bc00104e201b40a181f7104608c40ba870710ae1b9c00f821700662f2450a83050306159425e81e906ea190210bc001042e09c204cc00104e201b40a1886b0e161ffc0108867046208bc42c850f163e06f45308a57005e09542658887032e064c270855f065218fc324869104ba0f0c2cf809901c20202117c00104e201b443581ad028607dc05f80d0821710741384107828607dc05f804b8096259c2c281070002042c10ec0f710ad042e2c4854f000209c403683c71352042c0dfc25510c9042e35082310dce143c530810a820f0004245404b809600942c781be80970a9c15887c300660004245857f0b9e0004138806d028214e444f8231045e08745cc82c304c6012c1fd810684c71fec01087f68097299402584510745085e555806c8143278c58c80a081eb03d410b80fa84a30084009873302760b141108a3b0b8a215a110c7fb0e0e10ec59c80f501f614e41714217808603720dcc4cb09be138c283831f098505ee07682b8829f04ec07d4069883e0ec40b4857c80532a3c0cc860d0e421f2c4c981b703720b4c03482390b9a00a42e1861c80531a6427c84fd0bce134c19c83e1159a191200fc029003e219428684ec803f141c1988945003e137419f854f0b0221ac01485fb0bf21eac420814f0f560f1c3908993057a028c39985cb0d7a10ec21b8b5f02f6076200fc3610441007600e801f13261b8a0fac95b04d607d409a41f782ea20ca0ebc36f06e613920d9c4c903ca0cc41d885250b4a2514110831c8363183412c8a0082ef1054138416380760a0c1268296821f133c0e98263150e05dc0d881e6814317c410e85bc805302840198217021e1ccc01488570a1e219428582b70fba09c40cf87ab034a2afc3e1816313362e2a0b1c01307c61a34435843b051d028610b810f0e6600a442b850f10ca028441982b70fba09c4157886b1642041434f413d834a2afa087c0bf0052085c42b850f10ca142c0508833056e1f740878013066a21ac42083bb07f204f43e18b1709b207da09ec68d00160a02087c2b7042e1f740508833168621ac1518029042e215c13880a110660ff43e1861304b204f42f683bb1082028410b883307fa00a442b82b70fba1c1c13883dd168621ac0b1826505461f0c309825913e604f42f682af0066113456c813b120e033407a8aa7021e06cc1f381d71445058e10b82b70fba09c40b187aa842f00a401081ad0a320952103c5f50f49058e0d282748053058c01482510f5606940508833056e1f7410b8033055e081a10bc7ab04e209d410b420790ca09c4103886a842f09c44ee886a8053058c12887ab034a0adc3ee802909ae028413885070b821444361866706760a2c1cd88330c2a0ec420f80d907c616dc4de8be5067e085c2ea858306590a2e014816304a21eac39984a3029a2102128c029033d083601982078f320aaa0fbc83311ae1cca0b1c25500531434014802114621434014802100fa1cc42a0814d834a2cea0a2c021055e0c3c01940e581ca171a093c40708e6000a03cc3b504a100a6286886501420adc1a48271005221ac00982a3055e1f0c326860100f100a62868865056e0d2428381ad029a058c1d88169083e0f8c0018435137a01641208157024e04940a282790051058e138860701422a74419414d814214344328833056e0d242838733029a21041dd83f916ce07dc3e18b1716e20f3c27780330876) (q (ReplayFast.packedGroup 6 0x12432d869306521392026c2810175005604b807b002a1dcc4358b01034d00560268097000a01ec01080150eb201f42e94015809a025c002807b002a052c03e879e802b0054010804d012e001403d80610f5a219c03ec27b019e19ec3024061804201ec2b587f1160202c406783ff0c0a09ec37187a90be62e340444015809a025c03d806101aa038c03e850f002901f638a807d0eb1038e393807d0f3d03560b3807d0f590186010811f05c90056113856b1332258406a81e900c200541c9404d812e001403d80f70ee621ac419829710820eec026814d01c501362b589a90ff61ccc20f804d0213219407cc29b025101362b589a90a1e089c5c6896314aa266422185bb0099038e1fc892f14aa044c145409786460012044c2f10f41015615b84968033096c11240058032025c00280290026147c07c85cf02360a9c2bf858f0096015408580891321025e0718029004a122a002c019012e0014009851f01f301ec074cb7d034d001600c8097005201ec05b82970286023c084811b028e1eac38387fb0026147c42081a704ae0eec26585ed0a12123405480f10b3e195c44385510abe16f4222843101f200141e940e3803206b4074807b01c600620afcafb0d7d025e014801900f60a5c04b41278762057c32f4097824e025c0d682610045025e37080b702861c6438f8167012e0b92093c0e3021306b4074c8f30045038e479886b01c61eaa044c395072e022407440198032080a00dc759054e2e6c3e140198032049c03d4019805201ec287801b0032036c0ef4019846209942558301058e0b2400e8a57021216b435686cf0b560062093c16d02c1047e03e87a880d71ea411f8254809b194c3648031009a01ac28e405b80b6049a00dc01b023e1d74012871482cf023c39a411f803600a408f8025011d047e014807b004a1cd4012882305c9006e101807b02da006c03d811f02c303dc432411f8ac2048a087c27f0f85006e087801b02361dd200dc10f00f605b4014807b023e143c05f801a824726a40d3401b846206f40db8a15060a080400d411f8236219a08cc82300f5043e03d816d01ee1dcc4118864812f0eec2ae825712b21964284832109b217b4054860b0c120eb431186610d320f2c19d8af680f7048c087885900f6266c10e407b90ae17d403d407380e60f8a03dc21d048e047c3d2876d10ae08740878859004221540a3872d04aa0f3408c809701460cdc03d883a82bf004424a415588261aa209ec27905bd04a61d8838d035e0044252405d84760174093c2b702dd048e10e824705021ef4093810f10b2048c4af8854824f008442b412390ae0c8c091412584562b6a074c49702aa03a2087c857021e048e3eb8025028e1cb2090c8e50125043e42b820705461ef4087872d10ae17cc2b9883a823f09dc42b410f828e215a07fc2130bad035e06b848281fb05a400140eb854a0c4206bc0110006176c21a82b90531020e16a8083064a017a029c66f055a014a008c0210022092442b805702d90046010801100ae0402057c0db0f5500460108011015b0a5c4204011886a0044056827080230084230883307760f741718435002621ac2e882a116e20fd40018167002102b60108461106610d4009886b0a9e015c0568bbd0f860ac40b7405780260084435854f087617041d880af049214940d98435086e01a441982e516be2aa43e18841080e049c26381570cde015c02c85dd041e0a72057c013004221ac2a7843b01ae11e45af80ae81af008442b801310d60ec41c7854f0876170412e833f0a92258c03a85070ee617742858059094607cc42080eb05ca2aa441981e501ae000a075c3b1071e008419f85490876153c009886b04ba258c28385dd00b209040b780d7851e0ada029c46f00a619ba056c0210b8202b41724079855e0ab402840758a660ec44554073883e00ec1ec869480a70a84138403d82d2004c03b83b7000610d4082847f072e05a4152807705da0edc00186010571004601085c110820fe4172400d834e003400881f70c4d0046008823505460e34010803d00b217740cf807300f2014a039c38d00260084317833d00a70e240c781ec807b003401e805b0022003451d8235090a0a8c1c681230946082c313854f00e6014c19b8075002600842e087c310821dcc172825907f60d9c01680fe80f30d041a2824e80eb10640b2824f06860d0406b83090bb901ce328807280a700441c68389031e0a8c010819f03d900f609281208023003407e8503001a08d41c6801300ea161c008807901d6047c1be840507ae02d41a9800f162600f402982c281ff04ec06687fb0e0e215c3e188410ee600bc01a80ff021e0b5c2ec411f863602d458984a30586014c01e837d06ad03ae03c801100ea161c2a78503001a28ec151802108320c6c127831f033e215c3e187730f5604f4272407980220e341be80730832057a039c4a3046a004c01085c11082058410c82e48023008403a8587001a28ec11a838d002600445a780730946109203ac00d0c4d01ce206862e80230cf4317400d871a1894006824100e90036134838d0c4a01e424282a30042014400681e1045e2ce2006c01304d2119c25182d108ea189411a82a30042003400880eb00e6067c183830d0252025c08f87aa84d3128c105c021108208d400980210c9d07b63e18abf0f55) (ReplayFast.packedGroup 6 0x1fc2ba40a7800600041a4886502c6073a01fc04b00f6000c01f80418042070408a869a807f01ac10b8263000600041a488650026003401f8ba100f6142c265800309c20c8419382c50a7610f41df81c8807f01ec432801300d6000c0008349001a113413181cf09fe095c0b182e507fa100c0a7890706ce010401f406b80d6028603d89010005025e1c388da80df04141f1406b800600041a48235009500561428758800b09ec0114003800601bc00a800500d6114c1c84089804a231438a406f80de03dc43540718e421f2c0d2819109ca137c4b08321099a05fa037c015090a0012035c01506460012026ca2d0ae9012e435802110cd011e0408642802b00540d340258506236200ac07b002a0094285804b16fa00840374025802a0094002800300f601ac0238b7d0042142c265873104c6085c09d8a5509be153c2b682a30c4e1f0c21d82c501e9011e28587070e6614c452a8b7d012e223c22b83cd040a044415a401580f6009400280030112013400a8b7d03810056265886b0e6615ac229813b01f6028427186210086011c1e38014809b01c4010886b0ad60132050c6a7106502260128005000601ec03885c100420b9427f8235043202b2012c07b004a2df410b81cf0112025e06d807c8113115c44789a90ab20f344aa811103f101be5f8886680d708d4002404b960221aa012c07b035a01c40b18005800a00a200dc21103550016025801b00060094002812505c9001600d807b0006001402580ed028225b403580b7034e147c265803b083214cc14b821506aa0c7c271854f0a8501ae0d38b7d020e01964ca80ac809700a4025801b004a019417280db00d61c62032c07b0036012c002800300de023401481ad004213fc03287210b82085c13180b7034e06740cd80ad1296095c0d183bb0152029c49d86450c86086c09a82fe80df00140d6806f11e613fa037c029003600140d685d3009601ae4388065857e043a025c01b000a06b4001807b0052012c0838263042e21ac27f8925089e10fc588862a8097006c00281ad00ca01ec01480250ac2099400e87f100c6012a00dc005003606b4032c0f709fd006e0148003003601941538b990f85019608d801b80520094002801b00971cd4479886a803700a4002800300f6006c08381ad04c6085c27f8257009602dc03785570ad22c642d985f100d60c0c15f82370f86019446f828880df0d2c172404b80962c1c26d8930809725642ab85690896041c0d684ff04ae085c1318b190c3e17fc1ad85b30bc21a6436685f100960fdc0358303058e01ba035c2fd03e9012e08388410672128c27b86890b51006e03d801b0a1200a400280030aba04e40d6825509fe1fec14480950f85006e40d807a800b012c03d8773000a0b3c0e0400580961dcc3ae8003000a046c0a085f50035012e0c6800500d602dc014804b0236001405b8003102e02244b3862708ea025c010833f053e07746074097828e2192044c07b0a9e16244d481be80d700a4001807b0112265440b80db015a008403540898236001203ec7ab00421ea2002c0db00f6000c014800500a305d4014400590d61dcc3d587fb0e0e2bd405040038006004c03d80510a3e03a400240198f8621043d58019106501d64208aa91065014606d805080e32df42e94051800603dc002801300f61dcc43287ab044e25540d3400580061214002400380a20014001805384ee21aa028c003000a01ec028805300e201f403a827104ee02240bd8243062219bc15582a116ba147a03ec071000a0144001807b04ee01d404487c3052e21045a6883303ca01f45a88b5f08760c2a044c1ad09fe095c38382fb05220a5c0d3884101462bac13780c907ea01f428f8b7d0d1901f6126812680eb000c0d6800500a209dc27f80710e0e030414b884105021f0c112883304ce12a2038c053000601ec00282770e660a0c0b4831104860934074851e80a7000c0d6800504ee13fc15e805300e2252a029c00500f2000c028827704521cca028c07b000a000c0298277090205dc028856b108206b427f892f1066069c10a8b7d0372147a028c17700f60014001805304ee21040d684ff056e042c240892f10661a343e1860d03ca01f402881a700ea147c5a8888680eb0a8403a407d82d60ecc241843b0d1e2d443104053856e000c0028053000a000c0bb82b701b601e403e816b0506057a029c05302d201f613b873280a707340dd831105061cca00ac60b0c1209d2005c3b101ad000e07b886b00a6000c057807b00e21dcc2b5825704de06944ac400380a603dc4358003002a1ccc1cb83c700f615ac3b98005001626a4084405381ee000c00280530a9e2d4436381e50762176c150829f0cde120c2098461067d01c605180ac80a71dcc091807a80171dcc03d89a9000a1ccc0b487fb0a1e1e7452b89630bce10ec223845b092e16cc24081770d2e1ac4420833b08020fa2001c01501ee21ac4198773000a01ec0248865001601c41d88b4d108205dc203849500a6000a005c00500f615ac00581f107ea142c07c4071800a1ccc0b488650d8e01c43d5827901d501c6002807b07c60ec402d801100e2165c22b829a80c301241e482e48093143c1544015802a099c1e38097000a030403d80f70ee621ac046873300921acc43240498ad6143c1138963133200bc01681e906fe))) (q (ReplayFast.packedGroup 6 0x2ca000c1b30001007e00f800081af051400040d58a6e0002068c249000103262598000818b110400040bb8b220002059c4b7000102c626480008153036400040a78b960002052c1710001028626e8000813713ac000409187560002044c4e9000101fe068800080fb0e04000407b82b2000203bcc27000101ce2d2800080e3204c0004069970a0002033c183000101865c1800080bf2cb4000405394760002027c5450001000e001832a809b000c2b8404b8af60002024c181000101162928000808716340004041885e000201fc527000100f62c08000806b0cc400040318a5a000200bc529000100360d48000800f0614000400389ae0006001800d00d6121400080170ffd0006001806b001a121401a8147007a000403d82e516ba002a000c031000601ac0068001002e1c2c025860110860fec3468006807b095401a4007806200f403d850f00060004003813b0f860964066802f03fe279c43c8a57074500f62fa8022806300f401880170f5900f601e800300d6003401a803f090a001c001800100f6266c179804a807f000c035800d090a000c0008007007e266c005403f8382010c56480010432001a01ec03d04aa1eaa01ec00300d6003400b8035090a000c0a380010e6a0ffc0698ac8806b000c01a8017800e000c4cd800080171cd40a3886a800f003401e80028003003400b8007009e001c00b883300060004014800b04ee1d9a005c017000e20cc08c814a800f001c0a3800a807b0004020400b801a000c00080290d1a0034001800100520c8c00680070f8600fc0018001005205a405f807b007a1eac242886b00c21b1c09e82eb05da107c136800a807b00fc006800704b21fec03d800300020b5401e807110d6014c00983c8807f1fec0068003000200a427f848510d60c8c01ec07b08b22d7c2ab85690089001e0018001005200341918003000200a4006868d00f6000c00080290f8600fc003845900922d7c131821705ca153c2ab856900be2d3403e804d019e09ec302850707fe0684265853b077a0efc01e404d80060004014826300f6003443288410d8e128c1d884cb0a16176c29d8597077a013202fc25f00060b54309800d0f962afc0c8817e800f1f0c01f80030c260004014800d02ce0964500848500060004014825900f6012c435870b0a1e2b1c00380cf11d21eb201fc07b007e11645af855d0aae15a40d881c1008a13fa01fc003000200a4018803e80a701ec2af8551008b09640018613001a0b5455f86cb03f6019a01fc0530ee900f631985b30b29005e001806b008a051c0b4839700be00344ff811910ca1b1c0aa801704f200f200bc045028e017c00689ff0232219438380bf00f601f400b803e80cf05cc0bf4045801a0c8c033804507da0034022868d0f86017c172807b042e079417d86c7076201cc21d8461002226f42ed8507071a165c26584f709f2138419b8197063e0d44034897880e70ec40f281ad018a1acc265850b135213842a7831f0bb6165c4cf813309ed019e02f804505ca01f403387c300060b54053894b04aa028c1cd4069954e08e409b8090808b01ec02f8823001a27fc01080450bea2ecc02f82f500f501162428866800f01ec52b80030c26003416a88ef157e1b2c3e5809b0322001c0bf855f064a281c0eb80450705017e001806900be00043ae405f80be01ec034800d090a1dd42ae868d11021d6a034c00300d201ae000802880d3017c006807b04ee27fc2ae868d0175019e006868c80bf017c0e7403d85be01dc01e817880bf017c0e081010005017e2e980730ba6003412281c109fe1ccc1d881e50a660ba4093801104ba031435984730256210410a80a306660d5a027c26b1069010e0018b0f00f501061918028806b0004014800d13fd00c60068003000212140144015850600ec4728be6801b005403d800d00062c3c02f886b000600040148067174201a43fd8707006201ec0068561044e07a402181e713f6000c12c81d103a600d416c8635163d00c603d800d0ac2089c0f4804303ce27ec0c5850f0006095c0db896109ca06540c8899914aa01040ed86830d0a230c32a8645009e0d6c2e38031014a03840968113022d019e006807b0ac202a202fc067004613fc3b9886b00060004014800d00f6017c15183950f860b545be846b03ca059c044816909461afc33b815e80bf13fc02f8003000200a42518841154a2e82033c83310d6003403d8b7d00d601fc033408380760482033c0030ee613fc04180670e65020e000802902d20a8c35f89110f8501fe006807b00d220cc5be8995073501ae006807b09fe20cc5be8003000200a404480678736000c03d83bb125e2bac4f2820907f224ec24782db00cd01a60508069002b017c12a4005800a0052034c00300022edc014405f80f62df400640418006020c03d403f872e05a40aa806906d204a2006c003001a240403d400d80f6000c020803f009601ac10b8263000600041a488651066004c00682a30f8601fc12880a700be01f2054c9a900f5017e41988b700f6142c12c80030c26132c162853b13522954270856d063e0f6c1108131027e017c30082d701662102053caa3000501fe025800300020d2401f82a30f860964309807b10ca0034265801300d6085c13184ff05aa029c172813b129614ec36580b9052a075407d80df08a2) (q (ReplayFast.packedGroup 6 0x12143d58003001a080c00f82ca803700040078865046a002c14b862e801f013c3d5800f004e006c244877280371eac01188330002006c16688408037013c001803b050600c40d6800f0b3a1eac1ee80a9017605940a9823d013607bc00d817d010a0762007c04f0f56000c000800f065e1dca011c04f00060034005877310ca007c16580e0801f147c0278045000200f4141803b049a03fc0864003809e003c0128001046a121404780130e0e1fec432883305461f0c12c802d00461434113838b032e064c2a3847d0a6206f40c5823301ba000c553843b088a189c2a785be8007000c2d080c3008d00b60278001001e0a8c3e18259046a12140128833002621943fd8707011e1eac04c82931082151c14b8abf14fe167430982d5033a18e405c829501be124435b86b90b66168c2b3822c804b000402180b103ca0e5402585ce801f000411a80250e6620cc2268399001e0a5a012c04f0002003c11a848500161fec399886502760a5c42083fb043213fc00f80cd054600b401787c3018e07f416281970bb1003e0078024806b013c226813b07fa16744f783cf018e178c1de809f06ca07bc02a8a0a804f1214000402586f6006611a8000801f013c000800b001e180443287070ff621043998023090e0fec11a813b029212c2007c04f0016003c00c886510821eac1b187728033013c005800f0002219400c85070f5614043b9401980e211d42338405014a0c7403e400b806a0004022800a801f00d400080310016003c0d688410e6613fc10c8048801f0354018803500e210142338475063a0622005c03d0111000602780190016000400b85f304ee025c2fa80f700fe009c4ee804f0e4e1d9c3cf811d07990006435803701b6013c0078037000220cc14b88410776009400c87ab00721dcc5b8850d03320f341f084fb0bc2226a000c00f006e002c06d87ab009e00343b981990002219428681fd01c100e60058169083e00641418082806f002c00780190072024a012c04f0016219401b8025042900e600080e2806f002c20f801907c60ec402289c501fa10d423f4025808a0ec4203815700b2177c02b815101a1003e00c837b004a003c01b87331082013c06d865d0f55003e0278025042a002c01b80c50ee6002c20981e5016200d400c803100ee0d3c01c846d00f209c405a800f0a9201a201bc00b0c0e25240624025852e273c038400b8032009401b80bf00de002a01bc01900e61cd401b8835089a2b2c0124037809e00dc012407380320094037c99b01ed00de0e3802180f6105c01a8017004206244e283da804b21ac0278025042a01bc00c88410c9e00dc4cd80da806f025400f870708a61eac4d58037015e219201bc419006a01140508073006e03442e88079097609c2057c04f08a60f344478111013a23fc10f409d92a6013a04ac773001a193a037c86b004a0064399884102760fec4cd8975015d0096012886a80ab039416040258032266c14b40198032005c46e804f003200942f982770bea0154013c7350f5a009c3ba40558be617d402a820d01ed0156027802103820b943d4825312ba20fa012c019004a03da013c65d1085009600c80250e6a17cc37d8843004e20d440682e6804b013c19180190be6085401385f50c0e2acc0124027802e008401a841700f606241af836105a603ca012c0210296092c1724019809e025400c841f018221ac0378075004e219419180250a1a089c04e4025852e107c0608773004a008c0af810500a901be191879900de2192059c04f0f5606640da4027883e0f8c1d8804500b612fa00cc04f012a21ac39983230032009c43282270f32143404ec953015d009e19187330032030400083b110660a043e182590c1a027421d80111552009c064409d809e1c1c241849907ea101c24080cb10822bdc49b83bb013a17b435a852109de13cc50640279082009c02c40198ee6008c05988650aca012449c8281052e0062059c0230ee6030400083b105d2015c068849908e60a0400c4095812a21ac1918be301662c8406d40b397c61eac05980bd009e223c1e6811108962c8405f860d0c42156c2b78273131602b2059cbe302b61ff4054c7730076009405d88ad11c9026e01884f4812b02544358b430e650256419886b064602f4306895f0c3a21942a780a0809f09540cf804e812727744194091830e024a031c0950f860a242b2806280eb042c1718496809f069c0598101009e01d40b4809b10661eac048841f0152128c21d84631082017c1dd89cb011102a615184970f86120422e40758e66040402787ab05461f0c25182d5093d013e4358607013620cc3d587fb04ae013c3e182d5113623fc22180d8809f04041cf807510ca02cc1d880a9009e0cfa03ac7ab04ae181c04d88330ff6109c03a87c305aa226c47f80d988aa23bc2f2861c80eb04041cf8101016621941c685b70202026c41987330502116425180748087010c34540b3834e1eac05987c3154a0e6a059c1010546069c60e809b8166051c07580d901d202cc01a84190122026c052824f03c503ae00680b281b30384059c255033e02ca069c00110c902ce0d380d901661ccc3d580910946034c42040b3872a02cc05881e50136012e025831a807f00fc28f40e981b2069a071c8650f3203860338c0e81b3036443540498092207a06cc9390a9e) (ReplayFast.packedGroup 5 0x2036c00080090016003c003800300520014019862700be007c03a40038006000400487ab0016003c00680210ee6004c21d862500c20c7c00880190159004e000862700be042c21c80e70175003e001800d000e08ac56d800b021e000c00680090f5621cc003c003001a00243d58007005900360018001001600243d58865002600343b980230f86003c13f400d8002002c004886500260034007c01b01590036000803f10ca00f4029847b02060a7c0308015129e175c05d834703860092005c00300121eac3fd870710d6002c01380628017000c000800b00121eac432800f0ee60034111809d0166141c01583b1003e0d5c14b801c801b0004004800d10c9003e00580010012003c432400b80121eac0058016805b00843b9400b80060024435802d0e0e009c00581ea802f002443587ab00621dcc004886b000600243fd8707002e2c6430f86230c120a3400480170ff601341bc802e806300243d58003002e00243fd87071632187c31180070c1215bc315400b953e002a017c8fd001500b6143800a80030004035400582ba0012014c0010565009e036800a804b23940024023951e013a010c4ab009d007e20f8004803b0854027401b932a002a00cc3bb0015005e225800a802b00ec002401187a6002a007c00500b6003c0e580110191003e002804f0762107c13e849502ee0852006c00500820174064400b8016000405b400b801a0004002804f00121f743fd870700d621ac0468c0f001602ac27f801f046203c450a830500ce04bc2b281fd1102065c170400b8012002c069400d800a002c1ca80a680170004004800b0fba003c5fa8005001200343b9400f800a0024070400b811a0012004c00100a10016000800302ea022a001c0290003013c00180010be6085424280170bea2374005808f004a033c13b8009001e0014113850d013a1e841fc83bb038a0f42002c04f0006000400b85f5090a002c01282770012033c07b800f0c0a08d446e808f0be6001436e876904ae0fe410480a307762aa44f2892f15d603bc35a8445159a18b42f680810a41003e027879f09121d9a005c00301ee013c00185f3042a005c46e80210012002c2fa8019074a265400e80350f41002e00180f7009e000c00b800111ba17cc10a8021105217d43cf8aa516f10026001800101ae052a001c003001600940008235090a003c0048090801f013c000800b00262194242800f01321dca007c003001605a420f8025002a0002005c00f01b6013c00588650b3a003c00086010546021c420400b801e000400582350c0218ba007c00f0036008c419800100ca08d2011c04f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485851 : (runProg 6 (evenMask 217) (s2485851,get4 s2485851 0) p2485851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2485851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1146 7),(R (R Z2249 u36 36) u60 60),(R u123 (R u121 Z3041 121) 123)⟩,⟨(R (R Z410 u10 10) u137 137),Z1430,Z2382,Z3519⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2626,Z3930⟩,⟨(R u82 Z894 82),(R u37 Z1915 37),Z2790,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4128,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2268,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z500,(R u94 Z1529 94),Z2433,Z3666⟩,⟨(R u71 Z742 71),Z1729,(R u100 Z2683 100),Z3947⟩,⟨Z943,Z2011,Z2815,Z4042⟩⟩,⟨⟨⟨Z261,(R Z4144 u60 60),Z261,Z261⟩,Z1217,Z2333,Z3318⟩,⟨Z551,Z1555,Z2483,Z3773⟩,⟨Z774,(R u100 Z1845 100),(R u37 Z2710 37),Z3965⟩,⟨(R u82 Z999 82),(R u57 Z2076 57),Z2859,Z4061⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1251 57),Z2356,Z3384⟩,⟨Z612,Z1579,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3901⟩,⟨Z799,(R u101 Z1892 101),Z2766,Z3986⟩,⟨(R Z1070 u69 69),Z2179,(R u57 Z2923 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1165 71),Z2255,(R u57 Z3110 57)⟩,⟨(R u74 Z470 74),Z1440,Z2389,Z3545⟩,⟨(R u7 Z710 7),(R u94 Z1643 94),Z2648,(R Z3934 u60 60)⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u101 Z1934 101),Z2794,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4132,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R u37 Z2278 37),Z3211⟩,⟨Z512,(R u94 Z1536 94),Z2442,Z3691⟩,⟨Z754,(R Z1734 u36 36),(R u100 Z2687 100),Z3952⟩,⟨Z966,(R Z2034 u36 36),Z2830,Z4046⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4148,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1224,Z2340,Z3324⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1559,(R Z2487 u128 128),Z3820⟩,⟨Z778,(R u100 Z1856 100),(R u101 Z2729 101),Z3973⟩,⟨Z1013,Z2119,(R (R Z2881 u64 64) u184 184),Z4065⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4164,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1358,Z2365,Z3390⟩,⟨(R Z646 u69 69),Z1583,(R (R Z2588 u113 113) u122 122),Z3909⟩,⟨Z803,(R u101 Z1901 101),Z2770,Z3991⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R Z2191 u59 59) u171 171),(R u57 Z2927 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4119,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),(R u100 Z2260 100),(R u57 Z3117 57)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1447,Z2404,Z3632⟩,⟨(R u7 Z722 7),(R Z1657 u128 128),(R (R Z2668 u36 36) u60 60),Z3938⟩,⟨Z919,(R u37 (R u7 Z1962 7) 37),Z2798,Z4016⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4136,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1200,(R u37 Z2296 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z519,(R u94 Z1546 94),(R (R Z2460 u64 64) u176 176),Z3726⟩,⟨Z762,(R u100 Z1752 100),Z2691,Z3956⟩,⟨Z977,(R u100 Z2054 100),Z2837,Z4050⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1228,Z2344,Z3351⟩,⟨(R u74 Z584 74),Z1564,(R u57 Z2499 57),Z3854⟩,⟨Z788,(R u100 Z1866 100),Z2754,(R Z3977 u60 60)⟩,⟨Z1025,(R (R (R Z2141 u10 10) u58 58) u170 170),Z2888,Z4070⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3430⟩,⟨Z667,Z1588,Z2607,Z3921⟩,⟨Z811,(R u37 Z1907 37),Z2776,Z3995⟩,⟨Z1129,(R (R Z2196 u59 59) u171 171),(R u123 (R u121 Z3027 121) 123),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1183,(R u100 Z2264 100),Z3158⟩,⟨Z494,(R u94 Z1475 94),Z2414,Z3645⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),(R u100 Z2679 100),Z3943⟩,⟨Z926,(R u101 (R u71 Z1988 71) 101),Z2807,Z4037⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4140,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1206,(R (R Z2325 u105 105) u125 125),(R (R Z3237 u59 59) u191 191)⟩,⟨Z531,(R u94 (R Z1551 u90 90) 94),Z2465,Z3754⟩,⟨Z770,(R Z1787 u36 36),Z2700,Z3960⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2061,Z2850,Z4057⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4156,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2348,Z3373⟩,⟨Z599,Z1569,Z2544,Z3896⟩,⟨Z795,(R u100 Z1870 100),Z2760,Z3982⟩,⟨(R Z1046 u5 5),(R u74 Z2161 74),Z2908,Z4074⟩⟩,⟨⟨(R u71 Z370 71),Z1426,Z2374,Z3469⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z1600,(R (R Z2616 u59 59) u179 179),Z3925⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1911 37),Z2783,Z4000⟩,⟨(R u7 Z1139 7),Z2227,(R u123 (R u121 Z3037 121) 123),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4101,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1148 7),Z2250,(R u123 Z3050 123)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1437,Z2383,Z3521⟩,⟨(R u94 Z694 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u123 Z2637 123),Z3931⟩,⟨(R u82 Z897 82),(R Z1931 u166 166),Z2791,Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4129,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R u100 Z2269 100),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z503,(R u94 Z1530 94),Z2434,Z3668⟩,⟨(R u71 Z745 71),Z1730,Z2684,Z3949⟩,⟨Z945,Z2025,Z2817,Z4043⟩⟩,⟨⟨⟨Z264,Z4145,Z264,Z264⟩,Z1219,Z2335,Z3319⟩,⟨Z555,Z1556,(R Z2484 u128 128),Z3793⟩,⟨Z775,(R u100 Z1848 100),(R u37 Z2712 37),Z3966⟩,⟨(R u82 Z1007 82),(R u57 Z2083 57),Z2863,(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4161,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1253 57),Z2358,Z3385⟩,⟨(R Z621 u5 5),Z1580,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3905⟩,⟨Z800,(R u101 Z1895 101),Z2767,Z3988⟩,⟨Z1076,Z2183,(R u57 Z2924 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1167 71),(R u100 Z2257 100),(R u57 Z3111 57)⟩,⟨(R u74 Z473 74),(R Z1441 u90 90),Z2392,Z3550⟩,⟨(R u7 Z713 7),(R u94 Z1644 94),Z2651,Z3935⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1936 101),Z2795,Z4013⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,Z1197,(R u37 Z2281 37),Z3226⟩,⟨Z514,(R u94 Z1540 94),(R (R Z2456 u64 64) u176 176),Z3694⟩,⟨Z758,(R Z1735 u36 36),Z2688,Z3953⟩,⟨Z969,(R u100 Z2048 100),Z2832,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4149,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1225,Z2341,Z3325⟩,⟨(R (R Z571 u28 28) u140 140),Z1560,(R u57 Z2490 57),Z3823⟩,⟨Z780,(R u100 Z1857 100),(R u101 Z2742 101),Z3974⟩,⟨Z1015,Z2128,(R Z2882 u184 184),Z4066⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4165 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2366,Z3424⟩,⟨(R Z650 u69 69),Z1584,Z2594,Z3910⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),Z2771,Z3992⟩,⟨(R u94 Z1104 94),(R (R Z2193 u59 59) u171 171),(R u57 Z2928 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4121,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1174 71),Z2261,(R u57 Z3118 57)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R Z1469 u30 30) u157 157),Z2406,Z3635⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2674,Z3939⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),Z2799,Z4034⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4137 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1201,(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u94 (R Z1547 u90 90) 94),(R (R Z2461 u64 64) u176 176),Z3727⟩,⟨Z764,Z1755,(R u100 Z2692 100),(R Z3957 u60 60)⟩,⟨Z980,(R u100 Z2055 100),Z2839,Z4054⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1229,Z2345,Z3352⟩,⟨(R u74 Z586 74),Z1565,(R u57 Z2503 57),Z3866⟩,⟨Z790,(R u100 Z1867 100),Z2755,Z3978⟩,⟨Z1028,(R (R (R Z2142 u10 10) u58 58) u170 170),Z2904,Z4071⟩⟩,⟨⟨(R u71 Z365 71),(R u123 Z1385 123),Z2371,Z3443⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1589,Z2610,Z3922⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z2777,(R Z3996 u60 60)⟩,⟨(R u7 Z1132 7),(R Z2218 u105 105),(R u123 (R u121 Z3028 121) 123),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4125,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,Z2265,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z496,(R u94 Z1476 94),Z2415,Z3651⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),Z2680,Z3944⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),Z2808,Z4039⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4141,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1212,Z2329,Z3257⟩,⟨Z541,(R u94 (R Z1552 u90 90) 94),Z2472,Z3756⟩,⟨Z771,(R Z1788 u36 36),(R u37 Z2703 37),Z3961⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2067 57),Z2855,Z4058⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4157,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2349,Z3375⟩,⟨Z602,Z1571,Z2553,Z3897⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),Z2762,Z3983⟩,⟨(R Z1049 u5 5),(R (R Z2164 u105 105) u122 122),(R Z2909 u128 128),Z4075⟩⟩,⟨⟨Z387,Z1427,Z2375,Z3470⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1606,(R (R Z2618 u59 59) u179 179),Z3926⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1912 37),Z2784,Z4001⟩,⟨(R u7 Z1141 7),Z2230,(R u123 (R u121 Z3038 121) 123),(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1149 7),(R u100 Z2251 100),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1438,Z2385,Z3524⟩,⟨(R u94 (R u74 Z697 74) 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2643 u113 113),Z3932⟩,⟨(R u82 Z903 82),(R u101 Z1932 101),Z2792,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,Z2272,(R u94 Z3204 94)⟩,⟨Z505,(R u94 Z1534 94),Z2435,Z3670⟩,⟨(R u71 Z749 71),Z1731,(R u100 Z2685 100),Z3950⟩,⟨Z948,Z2031,Z2824,Z4044⟩⟩,⟨⟨⟨Z265,Z4146,Z265,Z265⟩,Z1221,Z2336,Z3321⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1557,(R Z2485 u128 128),Z3795⟩,⟨Z776,(R u100 Z1849 100),(R u37 Z2714 37),Z3971⟩,⟨(R u82 Z1010 82),Z2086,Z2866,Z4063⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4162 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1341,Z2359,Z3386⟩,⟨(R Z625 u5 5),Z1581,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3906⟩,⟨Z801,(R u101 Z1896 101),Z2768,Z3989⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2185,(R u57 Z2925 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),(R u100 Z2258 100),(R u57 Z3112 57)⟩,⟨(R u74 Z479 74),(R Z1443 u90 90),Z2394,Z3610⟩,⟨(R u7 Z714 7),(R u94 Z1646 94),Z2654,Z3936⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1937 101),Z2796,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z155,Z4134,Z155,Z155⟩,Z1198,(R u37 Z2285 37),Z3227⟩,⟨Z515,(R u94 Z1541 94),(R Z2457 u176 176),Z3696⟩,⟨Z759,(R u100 Z1749 100),(R u100 Z2689 100),Z3954⟩,⟨Z970,(R u100 Z2049 100),Z2833,Z4048⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4150 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1226,Z2342,Z3327⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1562,(R u57 Z2493 57),Z3824⟩,⟨Z782,(R u100 Z1863 100),(R (R Z2748 u113 113) u125 125),Z3975⟩,⟨Z1016,(R (R Z2138 u58 58) u170 170),(R (R Z2884 u64 64) u184 184),Z4068⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4166 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2367,Z3425⟩,⟨Z652,Z1585,Z2595,Z3914⟩,⟨Z805,Z1905,Z2772,Z3993⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2194 u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1175 71),Z2262,(R u57 Z3123 57)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R Z1470 u30 30) u157 157),Z2409,Z3642⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100),Z3940⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),Z2804,Z4035⟩⟩,⟨⟨⟨Z184,Z4138,Z184,Z184⟩,Z1202,(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z525,(R u94 (R Z1548 u90 90) 94),Z2462,Z3746⟩,⟨Z768,(R Z1763 u66 66),(R u100 Z2693 100),Z3958⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u100 Z2056 100),Z2841,Z4055⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4154,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1231,Z2346,Z3353⟩,⟨Z589,Z1566,Z2511,Z3868⟩,⟨Z791,(R u100 Z1868 100),Z2757,Z3979⟩,⟨Z1032,(R (R (R Z2143 u10 10) u58 58) u170 170),(R Z2906 u128 128),Z4072⟩⟩,⟨⟨(R u71 Z366 71),(R Z1388 u89 89),Z2372,Z3446⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1594,Z2613,Z3923⟩,⟨(R u1 Z827 1),(R u37 Z1909 37),Z2780,Z3997⟩,⟨(R u7 Z1135 7),Z2223,(R u123 (R u121 Z3029 121) 123),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4126 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,(R u100 Z2266 100),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z497,(R (R Z1499 u89 89) u125 125),Z2418,Z3663⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),Z3945⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),Z2811,Z4040⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1213,Z2330,(R (R Z3261 u125 125) u128 128)⟩,⟨Z545,Z1553,Z2476,Z3757⟩,⟨Z772,(R u100 Z1799 100),(R u37 Z2706 37),Z3963⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u57 Z2070 57),Z2856,Z4059⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2351,Z3380⟩,⟨Z605,Z1572,(R (R Z2562 u58 58) u178 178),Z3899⟩,⟨Z797,(R u101 Z1889 101),Z2764,Z3984⟩,⟨Z1056,Z2170,(R Z2910 u128 128),(R Z4076 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),Z1428,Z2377,Z3501⟩,⟨(R u94 Z681 94),Z1614,(R (R Z2619 u59 59) u179 179),Z3928⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2786,Z4002⟩,⟨(R u7 Z1143 7),Z2236,(R u123 (R u121 Z3039 121) 123),(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1158 71),(R u100 Z2254 100),(R u57 Z3106 57)⟩,⟨(R u74 Z467 74),Z1439,Z2388,Z3525⟩,⟨(R u7 Z707 7),(R u94 Z1634 94),Z2647,(R Z3933 u60 60)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 Z1933 101),Z2793,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,Z2276,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z509,(R u94 Z1535 94),Z2439,Z3689⟩,⟨(R u71 Z751 71),Z1732,Z2686,Z3951⟩,⟨Z950,(R Z2033 u36 36),Z2829,Z4045⟩⟩,⟨⟨⟨Z267,Z4147,Z267,Z267⟩,Z1223,Z2339,Z3322⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1558,(R Z2486 u128 128),Z3816⟩,⟨Z777,(R u100 Z1855 100),(R Z2722 u181 181),Z3972⟩,⟨(R u82 Z1011 82),Z2117,Z2869,Z4064⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4163,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1353,Z2361,Z3388⟩,⟨Z644,Z1582,Z2579,Z3907⟩,⟨Z802,(R u101 Z1899 101),Z2769,Z3990⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2188,(R u57 Z2926 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),Z2259,(R u57 Z3116 57)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R Z1444 u90 90),Z2401,Z3613⟩,⟨(R u7 Z716 7),Z1649,Z2660,Z3937⟩,⟨Z917,(R u101 Z1939 101),Z2797,Z4015⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,Z1199,(R u37 Z2291 37),Z3231⟩,⟨Z518,(R u94 Z1542 94),(R (R Z2458 u64 64) u176 176),Z3701⟩,⟨Z761,(R u100 Z1750 100),(R u100 Z2690 100),Z3955⟩,⟨Z976,Z2051,Z2834,Z4049⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4151,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,Z2343,Z3328⟩,⟨(R u74 Z583 74),Z1563,(R u57 Z2497 57),Z3825⟩,⟨Z787,(R u100 Z1865 100),Z2753,Z3976⟩,⟨Z1021,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R Z2885 u64 64) u184 184),Z4069⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4167,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2368,Z3427⟩,⟨Z656,Z1586,Z2597,Z3920⟩,⟨Z808,(R u37 Z1906 37),Z2773,Z3994⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2195 u59 59) u171 171),(R u123 (R u121 Z3026 121) 123),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u100 Z2263 100),(R u57 Z3124 57)⟩,⟨Z493,(R (R Z1472 u30 30) u157 157),Z2411,Z3644⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1677 1) 37),Z2678,Z3941⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),Z2806,Z4036⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4139,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1205,(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z529,(R u94 (R Z1549 u90 90) 94),Z2463,Z3752⟩,⟨Z769,Z1765,Z2695,Z3959⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2057,Z2847,Z4056⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4155 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2347,Z3372⟩,⟨Z597,Z1568,Z2541,Z3895⟩,⟨Z794,(R u100 Z1869 100),Z2758,Z3980⟩,⟨Z1034,(R u74 Z2158 74),(R Z2907 u128 128),Z4073⟩⟩,⟨⟨(R u71 Z367 71),Z1425,Z2373,Z3449⟩,⟨(R (R Z676 u30 30) u142 142),Z1595,(R (R Z2615 u59 59) u179 179),Z3924⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1910 37),Z2781,Z3998⟩,⟨(R u7 Z1137 7),Z2224,(R u123 (R u121 Z3036 121) 123),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4127 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R u100 Z2267 100),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z499,(R u94 Z1528 94),Z2429,Z3665⟩,⟨(R u71 Z740 71),Z1712,Z2682,Z3946⟩,⟨Z940,(R u101 (R u71 Z2000 71) 101),Z2813,Z4041⟩⟩,⟨⟨⟨Z259,Z4143,Z259,Z259⟩,Z1215,Z2332,Z3317⟩,⟨Z546,Z1554,(R Z2482 u128 128),Z3769⟩,⟨Z773,Z1817,(R u37 Z2708 37),Z3964⟩,⟨(R u82 Z997 82),(R u57 Z2074 57),Z2858,Z4060⟩⟩,⟨⟨⟨Z334,(R Z4159 u60 60),Z334,Z334⟩,(R u57 Z1248 57),Z2353,Z3382⟩,⟨Z609,Z1577,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3900⟩,⟨Z798,(R u101 Z1891 101),Z2765,Z3985⟩,⟨Z1058,Z2177,(R Z2911 u128 128),Z4077⟩⟩,⟨⟨(R u1 Z402 1),Z1429,Z2380,Z3505⟩,⟨(R u94 (R u74 Z684 74) 94),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2620 u59 59) u179 179),Z3929⟩,⟨(R u82 Z891 82),(R u37 Z1914 37),Z2788,Z4007⟩,⟨(R u7 Z1145 7),(R (R Z2248 u36 36) u60 60),(R u123 (R u121 Z3040 121) 123),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485851 ok2485851)
