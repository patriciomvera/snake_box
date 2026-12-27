import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 3539313) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 1450033) (lf 136904298930389) (lf 1007735)) (node (node (lf 1728663) (lf 102265050841116) (lf 1728663) (lf 1728663)) (lf 16980091067) (lf 53332690034775) (lf 1139548160517701820)) (node (node (lf 85837127663781805736280076) (lf 14227767360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535120437257) (lf 130307766132901) (lf 3326223)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 101553901283135817486237712) (lf 68726792429613) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (lf 97318457409680) (lf 8255168603) (lf 8121147495)) (node (node (lf 14295474325) (lf 12482723880) (lf 14295474325) (lf 14295474325)) (lf 11732696719070832476190) (lf 8265145767599913156766) (lf 140204578824383)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 745549) (lf 128108608413863) (lf 3440925)) (node (node (lf 32438747504683) (lf 138554572243056) (lf 32438747504683) (lf 32438747504683)) (lf 12470404365078758056002) (lf 139104127590573) (lf 3424597))) (node (node (node (lf 94568470151309) (lf 524295) (lf 94568470151309) (lf 94568470151309)) (lf 4362412057) (lf 51133398294557) (lf 8389615707)) (node (node (lf 1677910025) (lf 11543248940) (lf 1677910025) (lf 1677910025)) (lf 680003) (lf 141302345474257) (lf 141303956250849)) (node (node (lf 35736342732817) (lf 14228774996) (lf 35736342732817) (lf 35736342732817)) (lf 5436448781) (lf 132506789388489) (lf 3326251)) (node (lf 59926672416805) (lf 121510599237829) (lf 110621361574202983892762670) (lf 3342687))) (node (node (node (lf 5435957257) (lf 10201071640) (lf 5435957257) (lf 5435957257)) (lf 1126003273486385306) (lf 121510733455517) (lf 1711436586065690716)) (node (node (lf 1270046982769180699) (lf 109963645616186) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 116561924391109) (lf 15772459235) (lf 3482023)) (node (node (lf 1008894837687255184) (lf 17047347326) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 778319) (lf 15772442795) (lf 3440961)) (node (lf 7449485359) (lf 122610110881943) (lf 62129856716849) (lf 3424615)))) (node (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (lf 62126769446959) (lf 136903762026649) (lf 1007715)) (node (node (lf 46731190542357) (lf 10469629980) (lf 46731190542357) (lf 46731190542357)) (lf 16980091037) (lf 53332690001951) (lf 69826975227967)) (node (node (lf 8117288054694580748428) (lf 15435874368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1477224663142137864) (lf 1062977070778040484) (lf 3277077)) (node (node (lf 15503581351) (lf 138553498501216) (lf 15503581351) (lf 15503581351)) (lf 123709085556881) (lf 139104396091627) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 12684927125) (lf 14967087323) (lf 7986798679)) (node (node (lf 1252047977422446598) (lf 647208) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 17114325167) (lf 53332690051153) (lf 1153061709118423230)) (node (node (lf 14966579355) (lf 13422420040) (lf 14966579355) (lf 14966579355)) (lf 12175328519692063703106) (lf 1071984270166999238) (lf 3359011)) (node (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 14698602707) (lf 9298240007368015970476) (lf 3359063))) (node (node (node (lf 647215) (lf 14362001415) (lf 647215) (lf 647215)) (lf 171531867324440) (lf 53332555767837) (lf 8523833403)) (node (node (lf 10330320810210796666888) (lf 13892943916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 55530505183301) (lf 8302034753247350751392) (lf 3162371)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 7315496973) (lf 1117020816129425608) (lf 3522861)) (node (lf 90671650296583557193433100) (lf 990910679573217428) (lf 140203907735783) (lf 3473761))) (node (node (node (lf 10805715085) (lf 13892780056) (lf 10805715085) (lf 10805715085)) (lf 35738222026781) (lf 139103322218701) (lf 1711436585126035516)) (node (node (lf 12550643867) (lf 117660227125306) (lf 12550643867) (lf 12550643867)) (lf 56630687899719) (lf 59930162274341) (lf 3178761)) (node (node (lf 3422871587) (lf 126458065109076) (lf 3422871587) (lf 3422871587)) (lf 1827023) (lf 68727060930667) (lf 3178821)) (node (lf 7449468967) (lf 972895731106496662) (lf 1657386792661942320) (lf 3457387)))) (node (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 136903761928345) (lf 811059)) (node (node (lf 1243039678253408260) (lf 123155772080156) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 35738356244527) (lf 69825364418591) (lf 14093884496544902529086)) (node (node (lf 2214846487) (lf 17046683712) (lf 2214846487) (lf 2214846487)) (lf 128107668906181) (lf 1892455) (lf 3326231)) (node (node (lf 22542605918217) (lf 136354743648356) (lf 22542605918217) (lf 22542605918217)) (lf 132505178546321) (lf 139104127639725) (lf 3178833))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (lf 1343636) (lf 16846151899) (lf 140754200363224)) (node (node (lf 14429659287) (lf 15033172008) (lf 14429659287) (lf 14429659287)) (lf 4362592305) (lf 12986944728738600452128) (lf 141304359002353)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 1794255) (lf 1071983720075411622) (lf 3227943)) (node (lf 102816082665643) (lf 46734814781461) (lf 69826572574827) (lf 3490135))) (node (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 16980599003)) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (lf 55531042086981) (lf 9445746396616225063072) (lf 3252619)) (node (node (lf 88521357631641) (lf 15436734566) (lf 88521357631641) (lf 88521357631641)) (lf 15906513101) (lf 8255299691) (lf 3391803)) (node (lf 130303739125925) (lf 1761367) (lf 140203773485231) (lf 3375461))) (node (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 68723570860061) (lf 121510330736797) (lf 139105067180221)) (node (node (lf 18143888236565) (lf 131953878499386) (lf 18143888236565) (lf 18143888236565)) (lf 127008023060679) (lf 13134568224772871192612) (lf 3195149)) (node (node (lf 55528088969251) (lf 139652204838996) (lf 55528088969251) (lf 55528088969251)) (lf 62127843418185) (lf 68726792478765) (lf 3211591)) (node (lf 12819243183) (lf 119311441764553) (lf 132507192107217) (lf 3285391)))) (node (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 6376104027) (lf 2056403)) (node (node (lf 1745045) (lf 136349911810076) (lf 1745045) (lf 1745045)) (lf 69823350956063) (lf 140202833862871) (lf 141304358985967)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 7969930299079227113608) (lf 13208400242012120989734) (lf 3195163)) (node (node (lf 3288670245) (lf 136354877866086) (lf 3288670245) (lf 3288670245)) (lf 1728595) (lf 139104396091597) (lf 3195219))) (node (node (node (lf 42334217805837) (lf 10469212167) (lf 42334217805837) (lf 42334217805837)) (lf 1556646) (lf 53332555817045) (lf 140754200363224)) (node (node (lf 1253401) (lf 16643981352) (lf 1253401) (lf 1253401)) (lf 4362477601) (lf 123710025212113) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 136352864600136) (lf 53328528793625) (lf 53328528793625)) (lf 1679437) (lf 136905372803303) (lf 3408169)) (node (lf 1417261) (lf 12544200348022960848916) (lf 69826438324327) (lf 3277149))) (node (node (node (lf 113261375897744) (lf 85772107743256) (lf 113261375897744) (lf 113261375897744)) (lf 138001528627387) (lf 123709890978005) (lf 17114816699)) (node (node (lf 972865490711117960) (lf 138550008840236) (lf 972865490711117960) (lf 972865490711117960)) (lf 117111747322053) (lf 6778806307) (lf 3326211)) (node (node (lf 123705863905425) (lf 16644694136) (lf 123705863905425) (lf 123705863905425)) (lf 8707854109071898083468) (lf 15906726115) (lf 3326271)) (node (lf 103915460010125) (lf 12618104422856248573974) (lf 9372022478413690945710) (lf 3506533))) (node (node (node (lf 1237141) (lf 138548666662936) (lf 1237141) (lf 1237141)) (lf 68723570745373) (lf 8265136760400524181660) (lf 139104127525053)) (node (node (lf 51131384602653) (lf 548928) (lf 51131384602653) (lf 51131384602653)) (lf 1646665) (lf 130307497681093) (lf 3211535)) (node (node (lf 55528357404677) (lf 131955757547606) (lf 55528357404677) (lf 55528357404677)) (lf 53331750363153) (lf 68727060930637) (lf 3375433)) (node (lf 16040452267) (lf 123709622509721) (lf 8892402629997261095088) (lf 3441009))))) (node (node (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 26941189365801) (lf 123709622493337) (lf 974947)) (node (node (lf 1728667) (lf 10469507100) (lf 1728667) (lf 1728667)) (lf 139100906021037) (lf 69825498701915) (lf 1153060608667254972)) (node (node (lf 85837127663781805736230924) (lf 14362001472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1477224663142154308) (lf 128108474179749) (lf 3440913)) (node (node (lf 56627600613411) (lf 126458870415456) (lf 56627600613411) (lf 56627600613411)) (lf 101553901350691461298454544) (lf 59930162339885) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 131953275027628) (lf 6376087579) (lf 8121147479)) (node (node (lf 1237015) (lf 524328) (lf 1237015) (lf 1237015)) (lf 12819325103) (lf 9371954918371161129118) (lf 140203773386943)) (node (node (lf 10805829783) (lf 16643981379) (lf 10805829783) (lf 10805829783)) (lf 745551) (lf 131407143526567) (lf 3522845)) (node (node (lf 32438613270563) (lf 139654083887216) (lf 32438613270563) (lf 32438613270563)) (lf 14430150867) (lf 130307497500845) (lf 3473749))) (node (node (node (lf 112161730035853) (lf 13422362631) (lf 112161730035853) (lf 112161730035853)) (lf 8120705065) (lf 68725718605853) (lf 8389615675)) (node (node (lf 2214797333) (lf 11543273516) (lf 2214797333) (lf 2214797333)) (lf 811075) (lf 123709890896033) (lf 1157564759124410592)) (node (node (lf 53328528777233) (lf 14362001487) (lf 53328528777233) (lf 53328528777233)) (lf 6241755205) (lf 136904835899593) (lf 3375405)) (node (lf 59926672416781) (lf 121510599237781) (lf 132507192090855) (lf 3375457))) (node (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 1126004372998013082) (lf 139103053766813) (lf 1711436586065690684)) (node (node (lf 1270064574955225115) (lf 12482895930) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 125358017413317) (lf 15772475619) (lf 3514795)) (node (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (lf 909391) (lf 9224444023324234498218) (lf 3506497)) (node (lf 4228243499) (lf 119311441649815) (lf 62129722499121) (lf 3457383)))) (node (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 136904298930377) (lf 1007699)) (node (node (lf 46730922074117) (lf 13892812828) (lf 46730922074117) (lf 46730922074117)) (lf 139100905906333) (lf 69825498701855) (lf 69826975096895)) (node (node (lf 8117414157133615890572) (lf 16107044928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 119310502125765) (lf 1044961022799544484) (lf 3211543)) (node (node (lf 15436464295) (lf 139653010145376) (lf 15436464295) (lf 15436464295)) (lf 132505178579089) (lf 132507057873069) (lf 3260747))) (node (node (node (lf 10201727113) (lf 3383707) (lf 10201727113) (lf 10201727113)) (lf 12617810068) (lf 14832853203) (lf 2039929)) (node (node (lf 1253527) (lf 1695784) (lf 1253527) (lf 1253527)) (lf 17114325151) (lf 53332555735073) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 1695949) (lf 1071984270166999206) (lf 3424547)) (node (lf 58827831861283) (lf 1761491) (lf 9298226494919463764140) (lf 3408215))) (node (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 68725987057741) (lf 8255266875)) (node (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (lf 55531042054213) (lf 9445746397716005191840) (lf 3187075)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 100344827939109294114897932) (lf 7449976939) (lf 3227961)) (node (lf 90673421238059478307651620) (lf 972894631594852500) (lf 132507192058031) (lf 3490145))) (node (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (lf 68723839311931) (lf 123709890863261) (lf 141304224768237)) (node (node (lf 14698373275) (lf 123157785346106) (lf 14698373275) (lf 14698373275)) (lf 98530627489893313900199942) (lf 1603340847750594628) (lf 3293449)) (node (node (lf 87650737709102135901454371) (lf 131955623329876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1958095) (lf 62129722712109) (lf 3195205)) (node (lf 7449600047) (lf 999917878962077846) (lf 1657386792527724592) (lf 3162479)))) (node (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 9150593986187843240136) (lf 679987)) (node (node (lf 1253525) (lf 125354795368476) (lf 1253525) (lf 1253525)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 14093884496544902398014)) (node (node (lf 4228128799) (lf 13422362691) (lf 4228128799) (lf 4228128799)) (lf 119310502109321) (lf 13208400242012121219142) (lf 3408153)) (node (node (lf 3288670247) (lf 138553766936676) (lf 3288670247) (lf 3288670247)) (lf 132506252353681) (lf 139104396091621) (lf 3211601))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (lf 12617810068) (lf 14967070875) (lf 17181909224)) (node (node (lf 1302679) (lf 15301640232) (lf 1302679) (lf 1302679)) (lf 4362592289) (lf 1585320401457250336) (lf 141304359002337)) (node (node (lf 18144022470681) (lf 125357748158536) (lf 18144022470681) (lf 18144022470681)) (lf 1925327) (lf 132506789404901) (lf 3309863)) (node (lf 102266259734699) (lf 1531274456545771588) (lf 69826572574823) (lf 3539287))) (node (node (node (lf 1433759) (lf 16643981319) (lf 1433759) (lf 1433759)) (lf 94905178124558541550600218) (lf 68725718556701) (lf 16980598971)) (node (node (lf 972865490711134356) (lf 126455380754476) (lf 972865490711134356) (lf 972865490711134356)) (lf 55531042021381) (lf 1859683) (lf 3260675)) (node (node (lf 123705863954585) (lf 16107044943) (lf 123705863954585) (lf 123705863954585)) (lf 14832738501) (lf 7449960491) (lf 3522875)) (node (lf 130304812884139) (lf 12618104422856248672326) (lf 140203773452463) (lf 3391845))) (node (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (lf 35738221912093) (lf 139103053717661) (lf 139105067049149)) (node (node (lf 18143888187405) (lf 136351925076026) (lf 18143888187405) (lf 18143888187405)) (lf 117661570236615) (lf 1603340847750348836) (lf 3244301)) (node (node (lf 55528357404707) (lf 123159664394326) (lf 55528357404707) (lf 55528357404707)) (lf 44535388905489) (lf 68727060930661) (lf 3227975)) (node (lf 16040468655) (lf 136903762043093) (lf 132507192074449) (lf 3309935)))) (node (node (node (node (lf 40133852209157) (lf 3375485) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446929) (lf 6241869907) (lf 1859795)) (node (node (lf 10537345173) (lf 138548935098396) (lf 10537345173) (lf 10537345173)) (lf 69823216705583) (lf 123710025162911) (lf 141304358985919)) (node (node (lf 4228112407) (lf 15033172035) (lf 4228112407) (lf 4228112407)) (lf 8560262142083443769480) (lf 131407277777123) (lf 3277083)) (node (node (lf 10920688686960707141640) (lf 138553901154406) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5839167571) (lf 139104396091565) (lf 3293523))) (node (node (node (lf 9887797112474236461060) (lf 327687) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1556630) (lf 68725987057755) (lf 2056315)) (node (node (lf 18143619768341) (lf 16912449576) (lf 18143619768341) (lf 18143619768341)) (lf 11806208975238779502624) (lf 123710025212065) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 5436448837) (lf 132506789404873) (lf 3522857)) (node (lf 26941055131685) (lf 1531274456545656852) (lf 69826438291503) (lf 3211615))) (node (node (node (lf 1187857) (lf 10200875032) (lf 1187857) (lf 1187857)) (lf 855787295844155546) (lf 139103322218715) (lf 16846250171)) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 7181492323) (lf 3350935)) (node (node (lf 725166411895472272) (lf 16912449615) (lf 725166411895472272) (lf 725166411895472272)) (lf 1695823) (lf 16846266603) (lf 3350935)) (node (lf 130304812884133) (lf 122610110882003) (lf 1974385) (lf 3539301))) (node (node (node (lf 1269909) (lf 139648178307096) (lf 1269909) (lf 1269909)) (lf 11658630518499585654812) (lf 9298167940976811278492) (lf 1153060609606910172)) (node (node (lf 51129237020685) (lf 13422362688) (lf 51129237020685) (lf 51129237020685)) (lf 44535120453701) (lf 130307497681061) (lf 3244303)) (node (node (lf 10773096719422698307588) (lf 136353804124246) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 62127843385361) (lf 68727060930605) (lf 3408201)) (node (lf 12819226791) (lf 136903762043081) (lf 9445818464107209818288) (lf 3457393))))) (node (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 136903762026697) (lf 974931)) (node (node (lf 115459056910484) (lf 10469531676) (lf 115459056910484) (lf 115459056910484)) (lf 12684992669) (lf 53332690034719) (lf 2089087)) (node (node (lf 121508719763613) (lf 15033172032) (lf 121508719763613) (lf 121508719763613)) (lf 1477220814650114056) (lf 130307497435301) (lf 3490065)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 132505178579145) (lf 68726792233005) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 131953275011216) (lf 6107586587) (lf 8523800679)) (node (node (lf 47830836387863) (lf 548904) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 9371950412022486253726) (lf 1153061709118554334)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 876623) (lf 127008828350631) (lf 3440927)) (node (node (lf 58826892337187) (lf 138555109113976) (lf 58826892337187) (lf 58826892337187)) (lf 14698586323) (lf 139104127393965) (lf 3490133))) (node (node (node (lf 647185) (lf 1695751) (lf 647185) (lf 647185)) (lf 8120705049) (lf 53332555767885) (lf 8523833451)) (node (node (lf 1677893641) (lf 109962706092076) (lf 1677893641) (lf 1677893641)) (lf 1613893) (lf 141302345441441) (lf 1157564759124345056)) (node (node (lf 53330676293661) (lf 14362992726) (lf 53330676293661) (lf 53330676293661)) (lf 5167947789) (lf 136905372803273) (lf 3440941)) (node (lf 59927477723173) (lf 119311307415701) (lf 140203907735787) (lf 3408225))) (node (node (node (lf 5436219409) (lf 109961363914776) (lf 5436219409) (lf 5436219409)) (lf 1548349) (lf 139103322218709) (lf 1711436586065559612)) (node (node (lf 1270064576834289691) (lf 13893058618) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 125358554316997) (lf 128658297356515) (lf 3547567)) (node (node (lf 6644080675) (lf 123159530176596) (lf 6644080675) (lf 6644080675)) (lf 1712335) (lf 1941613) (lf 3522881)) (node (lf 7449468971) (lf 999917878962176198) (lf 1657386792662171728) (lf 3506535)))) (node (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 123709622395033) (lf 1007667)) (node (node (lf 46731190509573) (lf 116558702215196) (lf 46731190509573) (lf 46731190509573)) (lf 1135011022429847708) (lf 69825364451415) (lf 69826438225983)) (node (node (lf 1302559) (lf 16643981376) (lf 1302559) (lf 1302559)) (lf 119310502125705) (lf 1062975421309026468) (lf 3227927)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353737) (lf 139104127639781) (lf 3342667))) (node (node (node (lf 13422952585) (lf 3408255) (lf 13422952585) (lf 13422952585)) (lf 1540260) (lf 16846135515) (lf 25233924214)) (node (node (lf 10671562903) (lf 14227767336) (lf 10671562903) (lf 10671562903)) (lf 1144019321196232862) (lf 1585320401457348688) (lf 1148555359906676926)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 1794253) (lf 1044962122311188646) (lf 3309861)) (node (lf 10994736874783114616866) (lf 1794259) (lf 1957999) (lf 3424599))) (node (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 94902964506261946789871642) (lf 68725987057693) (lf 17114833147)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (lf 46734143692805) (lf 9445746397716005126304) (lf 3195139)) (node (node (lf 87045020344130017658339344) (lf 15302516836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14027432133) (lf 7315742763) (lf 3326265)) (node (lf 90673421238059478307651596) (lf 990909030104334484) (lf 140203907735727) (lf 3514795))) (node (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 33539064438813) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 981886983952629915) (lf 125356808634426) (lf 981886983952629915) (lf 981886983952629915)) (lf 98531217785703672605851654) (lf 1603340847750594596) (lf 3326217)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 68726792478821) (lf 3227973)) (node (lf 11879702699) (lf 999917328870719638) (lf 132507192107241) (lf 3211631)))) (node (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (lf 35737416572945) (lf 8265118743802991411352) (lf 13651140118577370775602)) (node (node (lf 14295441557) (lf 126454307012636) (lf 14295441557) (lf 14295441557)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 14093884496544365527102)) (node (node (lf 6375612447) (lf 1695811) (lf 6375612447) (lf 6375612447)) (lf 128107668906121) (lf 13208400242012121219110) (lf 3424537)) (node (node (lf 26940786663433) (lf 139653278580836) (lf 26940786663433) (lf 26940786663433)) (lf 8855446076609906966728) (lf 132507057823949) (lf 3260753))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (lf 12819161239) (lf 16846119067) (lf 17181909208)) (node (node (lf 1761431) (lf 15435874344) (lf 1761431) (lf 1761431)) (lf 4362575921) (lf 1585320401323032608) (lf 141304358969585)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (lf 1925339) (lf 136904835916005) (lf 3326247)) (node (lf 128654538801323) (lf 1531274456545771540) (lf 62129856897071) (lf 3359067))) (node (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 94905178115550791936065562) (lf 68725718491165) (lf 17114816747)) (node (node (lf 972861642219094152) (lf 131952938975276) (lf 972861642219094152) (lf 972861642219094152)) (lf 97926681079912863791333380) (lf 6913040483) (lf 3285391)) (node (node (lf 88521223381137) (lf 16107823216) (lf 88521223381137) (lf 88521223381137)) (lf 15906480325) (lf 109412288176133265261609002) (lf 3326269)) (node (lf 103915728511141) (lf 12618104422856248672278) (lf 8855513644349823500462) (lf 3424613))) (node (node (node (lf 14027202705) (lf 131951596797976) (lf 14027202705) (lf 14027202705)) (lf 68723839311917) (lf 139103053652125) (lf 141304224653501)) (node (node (lf 33537319477269) (lf 138550948364346) (lf 33537319477269) (lf 33537319477269)) (lf 126457663258823) (lf 130307766132963) (lf 3326221)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 62128917192781) (lf 62129722662989) (lf 3260743)) (node (lf 11745452199) (lf 119311441764505) (lf 9445818464107210014928) (lf 3375473)))) (node (node (node (node (lf 40134925950981) (lf 3391869) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849709) (lf 8255152219) (lf 16779067602)) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705567) (lf 140202833862815) (lf 141304358887615)) (node (node (lf 6375596055) (lf 15301640259) (lf 6375596055) (lf 6375596055)) (lf 8560262142083443753096) (lf 128108608643239) (lf 3326235)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 132507057627309) (lf 3375445))) (node (node (node (lf 9887797121270329483268) (lf 11543085063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1360022) (lf 53332555816989) (lf 8523849851)) (node (node (lf 1677910037) (lf 17046683688) (lf 1677910037) (lf 1677910037)) (lf 565315) (lf 123709890961617) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 6241787981) (lf 136904835915977) (lf 3195179)) (node (lf 59926672416811) (lf 121510599237843) (lf 110620845065368920025317422) (lf 3277151))) (node (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (lf 1126004373065261226) (lf 123709890977949) (lf 16846119099)) (node (node (lf 32437673631771) (lf 12482773050) (lf 32437673631771) (lf 32437673631771)) (lf 125908377215173) (lf 6913024035) (lf 3416479)) (node (node (lf 1008894837821505688) (lf 16913129596) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 663631) (lf 16846282987) (lf 3375425)) (node (lf 1433647) (lf 119311441748167) (lf 62129856946257) (lf 3359079))) (node (node (node (lf 1728661) (lf 10469310492) (lf 1728661) (lf 1728661)) (lf 12685107373) (lf 9298154428528259072156) (lf 1153060609606910140)) (node (node (lf 85835946946058649289785356) (lf 647232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 40136939708425) (lf 125909316706469) (lf 3260687)) (node (node (lf 15369347237) (lf 138552827412566) (lf 15369347237) (lf 15369347237)) (lf 62128917192721) (lf 62129722466349) (lf 3424585)) (node (lf 16040452263) (lf 119311441666201) (lf 9445818464106941382832) (lf 3482023))))) (node (node (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 62125695688745) (lf 119311307448473) (lf 974899)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 16980091053) (lf 69825498701911) (lf 69827243663423)) (node (node (lf 121508719730837) (lf 15301640256) (lf 121508719730837) (lf 121508719730837)) (lf 1477224663142154248) (lf 1062977070778040516) (lf 3227925)) (node (node (lf 10846892702916925472774) (lf 136354475212896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 132506252353741) (lf 132507057873125) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959840803) (lf 104576584825608357357961242) (lf 8523800663)) (node (node (lf 1252017190694215686) (lf 13422362664) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 17114325179) (lf 1843297) (lf 1153061709118554302)) (node (node (lf 12819095707) (lf 17046683715) (lf 12819095707) (lf 12819095707)) (lf 876635) (lf 131407143297191) (lf 3178785)) (node (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 1745107) (lf 8855504637150434525356) (lf 3539285))) (node (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 8120508441) (lf 68725987057749) (lf 8523833435)) (node (node (lf 2214797321) (lf 11543371820) (lf 2214797321) (lf 2214797321)) (lf 46734412161093) (lf 9445746397716005191888) (lf 1157564758855909600)) (node (node (lf 53328528744465) (lf 15033172047) (lf 53328528744465) (lf 53328528744465)) (lf 7315628109) (lf 1080992019110461640) (lf 3457325)) (node (lf 59926403915789) (lf 990910679573217476) (lf 132507192090799) (lf 3440993))) (node (node (node (lf 82209907429036952849055752) (lf 10201194520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738222026797) (lf 123709890928797) (lf 14020088513050138345532)) (node (node (lf 10671595675) (lf 116560715481146) (lf 10671595675) (lf 10671595675)) (lf 1630279) (lf 1876069) (lf 3383707)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 1695943) (lf 62129722712165) (lf 3547567)) (node (lf 4228243495) (lf 999917878962176150) (lf 1657386792662171696) (lf 3539303)))) (node (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 136904298930329) (lf 811091)) (node (node (lf 1243008891927830532) (lf 117658213859356) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 1564735) (lf 52232909938719) (lf 14093884496544902529118)) (node (node (lf 2214846491) (lf 16912449600) (lf 2214846491) (lf 2214846491)) (lf 128106595147913) (lf 1062977070777794724) (lf 3277079)) (node (node (lf 2751782949) (lf 131956697071716) (lf 2751782949) (lf 2751782949)) (lf 123709085524113) (lf 130307900350637) (lf 3490125))) (node (node (node (lf 13423018121) (lf 3441023) (lf 13423018121) (lf 13423018121)) (lf 1540244) (lf 14832853147) (lf 141303956185305)) (node (node (lf 118208171548823) (lf 14362001448) (lf 118208171548823) (lf 118208171548823)) (lf 4362592317) (lf 1585320401457348640) (lf 141304359002361)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 1925325) (lf 1071984270166769830) (lf 3211559)) (node (lf 10994736881380318601250) (lf 1744981) (lf 62129856929895) (lf 3473751))) (node (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 94905178124558541550665770) (lf 68725718556749) (lf 16980599019)) (node (node (lf 119307817394327) (lf 123156845821996) (lf 119307817394327) (lf 119307817394327)) (lf 55530236715013) (lf 9445746397715736690848) (lf 3227907)) (node (node (lf 87046200935750735069642768) (lf 15435874383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14832771277) (lf 7449960547) (lf 3359035)) (node (lf 90673421238059478307602444) (lf 990910679573102740) (lf 140203773485287) (lf 3539297))) (node (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 68723570860077) (lf 139103053717709) (lf 141304224768189)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 98531217821735768159698950) (lf 1603336999258325028) (lf 3178765)) (node (node (lf 24741763391523) (lf 138552693194836) (lf 24741763391523) (lf 24741763391523)) (lf 53331750395977) (lf 59930565189677) (lf 3342661)) (node (lf 11879702695) (lf 123709622509781) (lf 141303419363565) (lf 3244399)))) (node (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 62126769446953) (lf 1794139) (lf 2056419)) (node (node (lf 1286293) (lf 131951865233436) (lf 1286293) (lf 1286293)) (lf 69823350956079) (lf 140202833862875) (lf 14093884494345342271550)) (node (node (lf 4228112411) (lf 14227767363) (lf 4228112411) (lf 4228112411)) (lf 8560262142083443769540) (lf 13208400238163494748198) (lf 3522841)) (node (node (lf 2751782921) (lf 131956831289446) (lf 2751782921) (lf 2751782921)) (lf 8265082710607389065360) (lf 132507057823917) (lf 3342673))) (node (node (node (lf 24740957888517) (lf 10200743943) (lf 24740957888517) (lf 24740957888517)) (lf 12752044182) (lf 1810525) (lf 16712007896)) (node (node (lf 14429708439) (lf 16107044904) (lf 14429708439) (lf 14429708439)) (lf 4362575905) (lf 123710025212121) (lf 141304358969569)) (node (node (lf 53328528793629) (lf 131954818023496) (lf 53328528793629) (lf 53328528793629)) (lf 128657491869900) (lf 128108608659657) (lf 3375401)) (node (lf 128655344124075) (lf 1531270608053633044) (lf 69826572574767) (lf 3195229))) (node (node (node (lf 1695919) (lf 17046683655) (lf 1695919) (lf 1695919)) (lf 105016045559979) (lf 105181121517887267174711324) (lf 17114816731)) (node (node (lf 972865490711134344) (lf 136350985551916) (lf 972865490711134344) (lf 972865490711134344)) (lf 97926681115943859833552900) (lf 7181475939) (lf 3293443)) (node (node (lf 123705863938201) (lf 16643981391) (lf 123705863938201) (lf 123705863938201)) (lf 15906611405) (lf 16040960235) (lf 3277119)) (node (lf 130304812916909) (lf 12618104419007622332438) (lf 9372026984762365821102) (lf 3457381))) (node (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311901) (lf 9298167940976811344076) (lf 141304224522429)) (node (node (lf 51129505521685) (lf 139650460008506) (lf 51129505521685) (lf 51129505521685)) (lf 126458200178887) (lf 128108474425509) (lf 3162383)) (node (node (lf 55528088969221) (lf 126458199326806) (lf 55528088969221) (lf 55528088969221)) (lf 62128917192777) (lf 62129722662957) (lf 3342663)) (node (lf 12819226795) (lf 136904298930391) (lf 9445818464107210014896) (lf 3408241)))) (node (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 6376087635) (lf 8523817079)) (node (node (lf 14295441557) (lf 11543085096) (lf 14295441557) (lf 14295441557)) (lf 11732696719620923834398) (lf 140202699612375) (lf 141304358756543)) (node (node (lf 6375858207) (lf 15435874371) (lf 6375858207) (lf 6375858207)) (lf 647245) (lf 131407277777063) (lf 3391773)) (node (node (lf 25841543503907) (lf 136355548954736) (lf 25841543503907) (lf 25841543503907)) (lf 6107619411) (lf 139104127590605) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 12482723847) (lf 95118293082253) (lf 95118293082253)) (lf 12752044182) (lf 68725718605909) (lf 8389615723)) (node (node (lf 2214797335) (lf 102266124582956) (lf 2214797335) (lf 2214797335)) (lf 581699) (lf 141302345474265) (lf 141304224686305)) (node (node (lf 53328528777241) (lf 14227767375) (lf 53328528777241) (lf 53328528777241)) (lf 7315529805) (lf 136905372803301) (lf 3244331)) (node (lf 26941055082509) (lf 119311307530437) (lf 110621361578709332567638062) (lf 3318163))) (node (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (lf 1126004373065261210) (lf 139103053766869) (lf 2072701)) (node (node (lf 50031738724379) (lf 12482797626) (lf 50031738724379) (lf 50031738724379)) (lf 125908377247941) (lf 15504023779) (lf 3449251)) (node (node (lf 1008894837821505680) (lf 17046683727) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 647239) (lf 16040943787) (lf 3408193)) (node (lf 3288719399) (lf 122610110881991) (lf 62129856946225) (lf 3408231))) (node (node (node (lf 1269911) (lf 94568469331996) (lf 1269911) (lf 1269911)) (lf 12685107357) (lf 1826911) (lf 1153060609606779068)) (node (node (lf 85837127663781805736280084) (lf 1695808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535120453641) (lf 130307766132933) (lf 3293455)) (node (node (lf 15302230181) (lf 139652339056726) (lf 15302230181) (lf 15302230181)) (lf 101553310987325458780586000) (lf 68726792429645) (lf 3457353)) (node (lf 16040583343) (lf 136903762043033) (lf 9445818463007429755056) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ae21e8481095d 0x26b62318475066d 0x239c4d7c2cb0765 0x202a4d8c8e111da) (w 0x198a4d9c81d103e 0x201c3c449b58c86 0x26de00083290d9e 0x26e622d8469066d)) (q (w 0x1d7c4ddc81f0f3d 0x117c2378336937b 0x1d963728764937f 0x1b3a4e0c7fd0fad) (w 0x1bcc367c0010da2 0x1b3440c86f88da3 0x8c2379c0010096 0x1e411e49c382fe))) (q (q (w 0x1f724e3c18b138b 0x272e3e889c99056 0x8f24e6c4e50c39 0x102431a49cf8156) (w 0x274e40f881c93a3 0x1b8c3d249d58ebe 0x27661ff892e93af 0x14224edc087045d)) (q (w 0x1da4eec59702fa 0x113425749df807e 0x12c36d870093c3 0x1ba24f1c7770e03) (w 0x12c01386f7102e 0x200e40186148dd3 0x19924f2c15900b1 0xe9c1e449e788a6)))) (q (q (q (w 0xf924f5c09513d3 0x20ac3ae49ed8746 0x27c61d2861c93df 0x1eb24f9c59f066d) (w 0x27de41789f5901e 0x26f41dd49f987aa 0x27ee1d3861c937b 0x20224fec487095d)) (q (w 0x203c40649ff9392 0x280e329861c9403 0x281614780a30475 0x281e3f0880f105d) (w 0xaea504c82b1051 0x36c1284a0b828a 0x11240a284ae941b 0x284605883e8941f))) (q (q (w 0xa3c509c0ab0475 0x1f8640787e0942b 0x97a414c9ef1051 0x5f411649ef80f6) (w 0x286604c8230942f 0x1fd250dc099045d 0x179c3478a1d9412 0x28864e987f6943f)) (q (w 0x1f12511c3a307d1 0x289e40e8a25903e 0x102431b4a29895e 0x18bc28183ca9457) (w 0x28be3e687ca945b 0x14d43194a318ec6 0x28d629f86329467 0x18c251bc64d0cf9))))) (q (q (q (q (w 0x119c1e44a398a7e 0x28f640c87869477 0x28fe02583290df2 0x1fd2520c5b50b5e) (w 0xfcc31a4a439056 0x291e50487c2948b 0x2926118807d0c39 0x62a525c0930461)) (q (w 0x293e11d8a4d83f6 0x20a415d4a51847a 0x294e29a86309053 0x25ea4f9c58d13e5) (w 0x25b252ac41107fa 0x295e4b289710d6e 0x1d143eac80f0fa9 0x29661d380848e8b))) (q (q (w 0x296e208840712d9 0x18da39ec8190e79 0x168433e4a5d8a86 0x2896512879e94bf) (w 0x24c1174a61896a 0x299604c8a5894c7 0x297238cc8190e31 0xe6c1db4a678822)) (q (w 0x1b7e36f87c694d3 0x19f2535c4110c6d 0x1d142794a6d8b36 0x1f4a3a2c581039e) (w 0x29c63fb8a6f903e 0x1d1a539c5eb09e6 0x29d641187478ffa 0xc6a391c6e50e45)))) (q (q (q (w 0x16253bc36506ce 0x29ee0f88a79824a 0x1e8a53ec7cd1049 0x12d253fc7d70ffa) (w 0x13542774a818f8a 0x2a163fe88229507 0x29d60e78a750cc5 0x1992543c60b0cc9)) (q (w 0xe9c1e54a898c86 0x18f42c086629517 0x2a3e32c8262951b 0x1b74548c80b0c59) (w 0x1dd63f887749527 0x8b254ac64d0cf5 0xd4c33d4a97850e 0xaac11d4a9986aa))) (q (q (w 0x1c7e40f871e9537 0x2a760be85a10a11 0x18e254fc4df0a0d 0x27406a4aa18822) (w 0x2a9635786309547 0x1f72551c4091545 0x111c25a47dd9486 0x2a9e504881a9487)) (q (w 0x193c554c651066d 0x2ab614782ba9557 0x18c2540c6dd1501 0xa9c11d4aaf8a8a) (w 0x2ace24386929563 0x1c4419486db0f19 0x11cc1d183c88db7 0x1aa2388c09d08e7)))))) (q (q (q (q (q (w 0x1d7c15d4ab58932 0x2ade3cf828f0dba 0x19fa55cc26711e9 0x9f412f4abb8d5e) (w 0x2afe3c38328957b 0xee2560ca710bd5 0x141a561c39d087e 0x203c3d04ac585ba)) (q (w 0xaea563c8210f43 0x18343494ac993aa 0x19241274acb8c0e 0x1a5c3008694959b) (w 0xc1403083028d2b 0x2b3e1cd83d48d2f 0x153e2a5854f09d5 0x5760ae804d02c1))) (q (q (w 0x19fc2c485991551 0x18f433141618d06 0x86c1be85ea9553 0x2b4e40c86cc95a3) (w 0x1a5256ac4d509d9 0xca256bc5b3090e 0xcda365c6cb0f0a 0xb641e347858b32)) (q (w 0x13842834ad9937e 0xe941e34adb8b0e 0x170c271852895bb 0x2b862c485f495bf) (w 0x14dc2854ae38b8a 0xf32572c4df05ba 0x26cc3314ae78132 0x1d5a574c5730c5a)))) (q (q (q (w 0x12c15086fd0fe2 0x2bae41587a88543 0x121c2f483d30fea 0x2aaa576c6290b66) (w 0x5860b0867d06a6 0x2bbe27686090cc5 0x26e2578c7d3103a 0x2bce341867d0c9e)) (q (w 0xc1a57ac0b10479 0x54c4f24af786ee 0x2be630484ec93cb 0x26e433d4afb8cce) (w 0x6da4dcc61709c2 0x1b543c541b783ea 0x186456c46d58652 0x19344b08aab0c9e))) (q (q (w 0xb2c28389948f17 0x175a56cc617058a 0x14b42948afd83fa 0x185c56c830305ce) (w 0x2b6632689610c9e 0x18c257fc40f0c69 0xe6c4bf4b018a86 0x2c161ff86349607)) (q (w 0xeea583c0b10475 0xb2c5344b098596 0xfdc49e897f1617 0x183c1db4b0d8816) (w 0x15dc2764b0f89de 0x11245844b1189aa 0x2c561ff86369627 0x2bf258bc2cb09e5))))) (q (q (q (q (w 0x18cc294852d0d76 0x2bf6327864d0c2e 0xc2443d80231179 0x262c4bf837707fe) (w 0x1e8c1db8b0d0736 0x1f5c36e86e10ef6 0x166427989a30fa6 0x2a0258cc2cb0aca)) (q (w 0xddc44e879f028a 0x262c21b89ad161e 0x8bc5798683010e 0x268c2bb88db050e) (w 0x13cc26a899d0a72 0xb2c4b0864f09de 0x13aa4d6c64d1222 0x5d445e4a8189aa))) (q (q (w 0x26b40b68a9711b6 0xa2444e49ad8c9a 0x10dc4c586830892 0xeca579c3bb161a) (w 0x262c4bf84490736 0x22443d840f07fe 0x21c1178289113a 0x1f5c37087a315e6)) (q (w 0x18d4165864d135a 0x21c0b68b188dc3 0x1b84338822f045a 0x19344b08aab0c6a) (w 0x11245308b088dc3 0x21ec04d889d028a 0x21c1bb88bd0482 0x1af411789a31316)))) (q (q (q (w 0x2444370866f0d76 0x1f4c58746e18c9a 0x1e2419447d38f3e 0x26b612188bc8f13) (w 0x2c364d38af39222 0x8f2370c64d0dc2 0x29fc1db4b19816a 0x2bce3268af29637)) (q (w 0x21ec58ec2411179 0x2674174897f07fe 0x1b743bd8ad90606 0x262c0b683770fa6) (w 0x1af411689111346 0x18dc335866f0d76 0x269c37082cb0c66 0x12d236ec64d15e6))) (q (q (w 0x19bc11747d386ee 0x1b840438ad98c66 0x1b863268af3134e 0x1b72579c6bd1315) (w 0x28c425a46dd8dc2 0x2c7e147823a8dc3 0x1d8c1eb8a050575 0x1f2c37386e30f52)) (q (w 0x51422484b50f86 0x298c1328289113a 0xddc1cd862905d2 0x103c1ff898b12fe) (w 0x22f410b824110f6 0x14fc4d18535133a 0x1b744ca86330c6a 0x1b7632689110c9a))))))) (q (q (q (q (q (q (w 0x2c32371c0ab01a1 0x244236ec64d0dba 0x1ea645e86e78482 0x1b743378a6310f6) (w 0x1e411746dd8c9a 0x8ea502c23d0f97 0x1e44e3823d03f6 0xaea590c53d138f)) (q (w 0x2c963d38b238eca 0x24c593c24110f5 0x8bc3268911117a 0x1e4440b86f69653) (w 0x60411c4b2b8096 0x18da597c28f165b 0x18d2598c22f1642 0x21ec4d38b338822))) (q (q (w 0x2ca433782410486 0x22f448886dd127a 0x102c31a46dd8c9a 0x2cd604b822e9653) (w 0x14f43184b378512 0x2cee050822e9673 0x101c3c54b3d8512 0x1e2e32686dd12e2)) (q (w 0x2c3259fc09f045d 0x186404f83c90812 0x193c36e8971137e 0x144a5a0c64d12c2) (w 0x1b9c43d4b4389aa 0x25c2373c64d1682 0x1be40254b418132 0x193437388bc8df3)))) (q (q (q (w 0x2d1620086348dcf 0xf22372c6e50e2d 0xb7c57347178132 0x25c44df8aab0c32) (w 0x19344b0864f0dba 0x1c564078714937f 0x1f5a5a3c5730cc5 0x2a1633087d7950a)) (q (w 0x13aa5a4c13f0969 0xba428b4b4b8fae 0x2d3e51085ea969b 0xfdc31a4b518cc6) (w 0x2d5656383b496a7 0xb2c5404b578cce 0x2d660c0823c9503 0x18e25adc60b0769))) (q (q (w 0xed231cc5450816 0x13744db4b5d888e 0x16bc4db4b5f89b6 0xedc53f84ea96c3) (w 0x13b25b1c39b0596 0x2b1c3324b658fae 0x7ec53c4b6796ba 0xc1a53cc23d0476)) (q (w 0x48c11d4b6986f2 0x15943404b6b824a 0x2bc640f8af096db 0x18dc31a85450d89) (w 0x2dc613e823296df 0xb23c6c78d0651 0x11343324b7380d6 0x128a5bbc64316eb))))) (q (q (q (q (w 0xea61f483eb0752 0x12bc36fc6df0f59 0x2de657587788f5b 0xba45bdc30307a6) (w 0x2dfe2e4852896fb 0xf5a5c0c2a70d4d 0x203c3fc4b838146 0x188c3164b85901a)) (q (w 0x1db6403876c970f 0x1b2640b86c90001 0x2e2601f81550215 0xf4a5c5c63d0d25) (w 0x6d25c6c39f0902 0x13842ec4b8f8abe 0x137c5bf4b9189be 0x2e562a085069727))) (q (q (w 0x17aa5cbc4df0a51 0x15ec4c74b9986ee 0xe6c1eb4b9b8b02 0x199430583b2973b) (w 0x207c410879f173f 0x1e7e406880b101e 0x1e963d28a7d0cd1 0x20361b583650bf9)) (q (w 0x35a53ecaeb1011 0xaac02c4ba18162 0x28c1ea4ba38552 0x10ac21483e4974b) (w 0xd5c2ab8336974f 0x20725d4c5fd0bfe 0xe6c1da481d9526 0x183c1d884ee9527)))) (q (q (q (w 0x2eae077847c8763 0x17ea5d6c5c90bf9 0xe444ef4baf8b3a 0x23dc24388e88723) (w 0xd5c23b49df91d6 0x1bf63f886fc88ef 0x11f6195833108f9 0x133a5d8c63d0cc9)) (q (w 0xfaa5d9c36906ca 0x17a2057c0af0936 0x173c3534bb58b5a 0x1bdc40b8726976f) (w 0x536025814d0e4f 0x2ee625682fb07a5 0x2bda393c7270095 0xec41d94bbb85ce))) (q (q (w 0x2efe16584ea977b 0x2f06248848d147d 0x19825e1c6210c59 0x2c41f549b39366) (w 0x2f1e5aa8664978b 0x1aa25e4c4990d59 0x8ea5e5c42d0852 0x11fc1f24bcd816e)) (q (w 0x2f465048808979f 0x16f43c388190fd9 0xb141d945bd8652 0xe4601483908f0f) (w 0x87610f821d00b1 0x8ea401c82b1005 0x1c453d4bd3816a 0x1d3e415874e94f7)))))) (q (q (q (q (q (w 0xc123a9c7670ea5 0x13244a44bd58596 0x1b36366800097af 0xca61948a3d0f75) (w 0x1c2a51ec6590d59 0x12a569c00115a6 0xbc429446fd8dfa 0x2f6e5ad866497b3)) (q (w 0x16cc5eec4d50a29 0xda41b28bd697bf 0x7e60fc8b8e97af 0x12822ecc36b0bb1) (w 0xda425244a186d2 0x175e1b585d6894b 0x1752251c3690945 0xd941ca45d586d6))) (q (q (w 0xe5e1b28396872b 0x28f231cc6c10c71 0xdac5c84a3d854e 0x2a600980a8971f) (w 0xdfa1c1c35d0705 0x5c175437f86ba 0xbb600b82ec85d7 0x92177c01705dd)) (q (w 0x4401340258022 0xb5e15e82d6804f 0x1252249c3610925 0xd8c2e0449586c2) (w 0xb5615e82d48b83 0x16fa1c0c35d0701 0xb041d045bf86c6 0x29e00980a68743)))) (q (q (q (w 0x2b8a0c3c015030d 0x443744ae38d62 0x2d7e1618b5e8dd3 0x2df22dec3630b79) (w 0x20345d44b7d8c52 0x155c2f785d69723 0x1b640004ba98d3a 0x1b4e36980008db3)) (q (w 0x12a000c6d70001 0x1bdc02546d78df6 0x12e37f804a8def 0x19a37dc70500cd) (w 0x1c9409040678e06 0x1bfe395816a8243 0xd2a0b5c72902d5 0x1e641d0434b8f1e))) (q (q (w 0xe863cd83a08e07 0x1552213c7b5084d 0x201430a45558fd2 0x5ae415816a8c2b) (w 0x1dfa213c82b084d 0x1ff43f147058ffa 0x1ca63fe87fa8e4b 0x1e022aac7fd0aa9)) (q (w 0x1f343d8472b8f9a 0x1bee3e686fa8eff 0x1d421a5c7cd0695 0x207c30a4751903e) (w 0x1df6407877c8c2b 0x1d2237fc80f0dfd 0x1d9c39d47498ece 0x1d9e40b87ea8e77))))) (q (q (q (q (w 0x1bc237bc8170ded 0x20643b546f19032 0x1e0640c87b68ed7 0x2afa366c8190d99) (w 0x2064381478f9032 0x1dce40387728e07 0x1c32383c8070e0d 0x201c398470d900e)) (q (w 0x1d2e403874a8e63 0x1b4a3cac7f10f29 0x1efc37546d38fe2 0x63df80008dd7) (w 0xe82025c7bf0095 0x1d6c37643a18f7e 0x1bd63ad86f48ddb 0x1cd238ec75b0e39))) (q (q (w 0x1d6c3a047358eb6 0x1d363ad874c8e83 0x1d623aac75b0ea9 0x1d6c36c47598eb6) (w 0xbae15f82ea8db3 0xbba176c2bf05d9 0xd7c17542ef857e 0xbb61af82ec85d7)) (q (w 0xbd2177c35f05dd 0xd9c17942f586ce 0xbde1b382f685e7 0x9823adc1ff1751) (w 0x1e22075c65d01d6 0x198c22184550c7e 0x15cc45b44558cd2 0x136440147999166)))) (q (q (q (w 0xd5c1aa83cc8f37 0x1ed61538a8e8f63 0x158a3dbc4e10c39 0x28fa3dfc5cf09c6) (w 0x1bca3e6c2090ad2 0x3fa3f1c8a9114a 0x5fa3f4c44d028a 0xde437d47eb8a02)) (q (w 0x14e431846fb8066 0x22fa3fdc6bb0fe3 0xb823fec26904e6 0xd56285850906aa) (w 0x2202402c53509be 0x1ff63fe887f04ce 0x2c42403c2130bd5 0x278c177480f82ea))) (q (q (w 0x83c2f5481786be 0x207e2bb89069033 0x1bca415c17515a9 0x1af44824a8f8342) (w 0xa3c23f86a8957f 0x1f0c23f84ae9623 0x19442d283369753 0x2f8633f86830c9e)) (q (w 0x1a425f1c02315ed 0x14e43194be59412 0xfaa5f4c6bb17cf 0x14f44974beb85ce) (w 0x2fbe1fd863097db 0x15dc58b4bf18a7a 0x2f864728be097e7 0x16445fac8ff066d)))))))) (q (q (q (q (q (q (q (w 0x19443418bf78b4a 0x2fee1438bf98cfe 0x24425feca1d0bd5 0xcc0e74bff8d5e) (w 0x13740b5420d841a 0x122c51f416b8346 0x166c3414c018906 0x30162228c009807)) (q (w 0x2c02603c2cb161d 0x135428b4c0987f6 0x30363be87f89817 0x1a42607c09710b1) (w 0x18da608c6250b66 0x30561fd8c138a7a 0xc0a559c6271565 0x141c29482c505ce))) (q (q (w 0x17ac2f485650b5a 0x305e26f87050e52 0x1874162866b0a0d 0x306617383dd0606) (w 0x2bf460dc3ab0c39 0x216260ec53509be 0xb141dd80970892 0x18743358ad90a0e)) (q (w 0x305c3d18c1d07ba 0x21a426f85350c6e 0x3054432887506ee 0x307e35e886f0d76) (w 0x1a44610c5b10f1d 0x1f4430287711412 0xedc1778439088a 0x275c1818b09161e)))) (q (q (q (w 0xbbe16583770e56 0x1a4c18480211801 0x16dc3d186030e0a 0x2c3c277854b0aea) (w 0x1f6441985eb0bd2 0x21c416582ef0ffe 0x219c41b8863183e 0xf44430821710f6)) (q (w 0x3054432887506ee 0x21bc35786bb10e6 0x1b8415d47718d7a 0xa2442c8449028a) (w 0x1dc4043822f04ca 0x21cc60a886506ee 0x21d410b86bd10de 0x8ba370c8610d76))) (q (q (w 0x308e1438771938e 0x150c438857710ba 0xddc43283fb0c6e 0x20c439485e90bce) (w 0x21bc28885b31822 0x218443a821710f6 0x5d460f8870984b 0x2a5c118885d010e)) (q (w 0x309443986e102da 0x21d410b86af0d7a 0x1b5a370c8610d76 0x12cc2f4814b0b6e) (w 0x1c343ba82ed06ee 0x219c41b80a70e1e 0x14440c54775842e 0xab40868775183f))))) (q (q (q (q (w 0x28c11d823d03f6 0x28bc3948acf07a6 0x1a4c41988310efe 0x21b41cd8627090e) (w 0x21d432482950dc2 0x1aec430886f10f6 0x43642f86bd0d5e 0x15dc341828710b9)) (q (w 0x2a5c42e46e18aca 0x21723bac16d02ea 0x309e107821717f6 0x1dd42f58a71162d) (w 0xa546124c298dc2 0x12d2612c6850c92 0x514615c7ff145e 0x159442c85eb0892))) (q (q (w 0x1b7433f867b0512 0x28cc43985db184a 0x21bc1bb8c2910e2 0x18d41fd886507ee) (w 0x23a612cc2710c2 0x111458484b5028a 0x7437e8c010e12 0x122c16583090042)) (q (w 0xde41b78c009853 0x16ec2dc8c29185b 0xa5431286930d22 0x5145564c298c92) (w 0x217442c86a70416 0x99414382890bda 0x21ec36e867f0cf6 0x219c41b88631852)))) (q (q (q (w 0x1cac4eb8a2f10c2 0x1f6c3ec8a090eca 0x13543ba84ef0fa2 0x14fc43988710596) (w 0x219461288750a72 0x18d41fb83fb10de 0x282c42c4c258c66 0x1a9c1328289051e)) (q (w 0x16cc43d86dd0cfe 0x1d943fb85e70b5a 0x1dd427687db14de 0x21c461384d50dc2) (w 0x14f42a1887510e6 0x18d425384150a8a 0x3ec0e74c298c66 0xa2442e8c2f90b2))) (q (q (w 0x21c1178265050e 0x1d244eb83b70766 0x1dd458b87db0fb2 0x1332370c2cb0dc2) (w 0x17a4618c47f06da 0x20c43bf872907a6 0xa542d98c111066 0x2922619c6290c92)) (q (w 0x19ec524c4f50a02 0x21cc1748c330dba 0x309c37088711466 0x2194436839b0c66) (w 0x18d4614886f0816 0xf4c61883028dc3 0x1f443ec8aeb0e56 0xb2c26a877509de)))))) (q (q (q (q (q (w 0x21cc438862905d2 0x1b8443a85390a7e 0x30a4437840b10ca 0x21b41cd86330c6a) (w 0x1a0c3f5822c8dc3 0x309437088608eeb 0x1e32086c85f021a 0x13ba370c439088a)) (q (w 0xddc5394c258596 0xf4a539c20f0aee 0x11fc4fbc68f13ee 0x175a613c36d099a) (w 0x30a6294852d03fa 0x18da619c17d152d 0x304261ac54307f6 0xa1c0bf4c378c92))) (q (q (w 0x9941174c39845e 0x137c29a85089877 0x30fe3248ab2987b 0x2302620c2410219) (w 0x8b40cd817d041e 0x1e0c0c0866f0e76 0xf7460c823d0c3a 0x14d460e863707c6)) (q (w 0x23ec1bb88ff09be 0x2c3a60ccabf182a 0x26ec537822f010e 0xc24460877b050e) (w 0x306448382cb14e6 0x2afc60a88fb06ee 0x30f40ba8906961f 0x8b454b86751182)))) (q (q (q (w 0x8c47d467582da 0x19d633a8c15161e 0x2c3e04484490769 0x26ec5878b371105) (w 0x306655f839b105a 0x2c3c44182890f95 0x28c1ea87ab1376 0x3064559828f0476)) (q (w 0x240c1cd8627090e 0x19d655f8bff0cea 0x1ffa60cc0b514a1 0x128c1f24c3d945e) (w 0x29c42f340b7816e 0x5d42bb84ed1887 0x311e0518a50988b 0x1a3c419877f159e))) (q (q (w 0x16cc60c8903090e 0x192433a89090c4a 0x4346208abf17fe 0x312612088dc8ceb) (w 0x242a33ac10d0cea 0x43435d86750482 0x52409e88908ceb 0x31362ab85d49897)) (q (w 0x2aca627c17509d9 0x18ca628c649052a 0x152c36d47758eea 0x37406f83490152) (w 0x40c06485eb0bd2 0x1c8c372872901fe 0xddc25a87cf0f92 0x23ec09f84490046))))) (q (q (q (q (w 0xf441fb83fb120a 0xd2604488fd11f2 0x5d45878a7f09d9 0x242440f890709aa) (w 0x1054482853d0a86 0x29222a5c9030736 0x30c418346718ce2 0x1fe4575877d07a6)) (q (w 0x1b6e17486290fea 0x16cc36d8c270bd1 0x19c433d863b0dce 0x28cc484862905d2) (w 0x102c47d89030c66 0x2c6c58b46db8c6a 0x241c0ba82cb1493 0x23ec01186db103e))) (q (q (w 0x240c1cd854b0816 0x230410786350c66 0xa24441808917f6 0x152c1a488dc8a97) (w 0xa244608883041e 0x2fec31a877504ca 0xd2633a8c41021a 0xcda2a5c59b02fd)) (q (w 0x166c2d286db92aa 0x1dd65fd8774903f 0x2c6e3d189c109dd 0x11245848c278596) (w 0xfdc1fd890511f6 0x314e537877a9863 0x8c165830509de 0x151448188fb05d2)))) (q (q (q (w 0x242426a81751862 0x14fc29c8089120e 0xa2448588c11106 0x2fec31a86330eea) (w 0x1e42086c10d1882 0xd2408647758d96 0xa6436b410d8cea 0x2dc1f44349852e)) (q (w 0x19d61458be0816f 0x2f8648283f71205 0xec0d386cb0ddd 0x24025fdc1cf0396) (w 0xa2433f4c418482 0x3106620886a98ab 0x179c14785ad0d4d 0x4360868c4098af))) (q (q (w 0x31063c680a50e01 0x179a62cc417136d 0xb4451f4a1d943a 0x3176313897a98b7) (w 0x21da62fc36d06b1 0x16cc50f4c618482 0xb6c29b8506943f 0x3186630890c98c7)) (q (w 0x2e52632c2411219 0x159c2f34b9585b6 0x10e41da4c678b62 0x135c2764c69873a) (w 0x18943474c6b8ace 0x4346304c6d8b66 0x8bc04b889a821b 0x304a630c26504d2))))))) (q (q (q (q (q (q (w 0x9044874c138816 0x22d2086c10d10f2 0x22cc3738a330b66 0x17a42b285770cf6) (w 0xa5461b4c6f8bd6 0x112459b887c98e3 0x121c4198a2f095e 0x15d43c44c7398a2)) (q (w 0x18542768c6b073a 0x7740c3816902c6 0x8f439a812b055a 0x6043bb87730472) (w 0x1c94289851505d6 0x1354416883114de 0x22cc63885b30c4a 0xbe460a8c35116a))) (q (q (w 0x192445188a51152 0x77645788a1117a 0x86c104848b102d 0x31c415d83030966) (w 0x28243b287050f8a 0x1e743d387a31376 0xddc14a82cb076e 0xedc1098b2498eb)) (q (w 0x141c0be82c5113e 0x1874337866b045a 0x22ac60e84df07ba 0x143a592c62f1146) (w 0xb142b2889f02fa 0xaec1db85e50426 0x20c43b289bb0e52 0x31c42d98835105a)))) (q (q (q (w 0x31d44598b25116a 0x31cc45782951076 0xddc45186af117a 0x2c9631786bd1162) (w 0x8bc60ec09710f9 0x31e6132826918ef 0x79408c801f102d 0x1a4c34883090606)) (q (w 0x28243be8acd04a2 0x19243ae87610e9e 0x1f6240bc6050c26 0x2a5c0b684ef05de) (w 0x205c15d8213113e 0x524452883b1152 0x183c1bb82950c92 0x153460242ef8596))) (q (q (w 0x12cc40bc21b0412 0xaec5668b0909d6 0x1d4c4dd8a6f145e 0x20d441688330eca) (w 0x22a416582ef18e2 0xa540a488a51076 0xbbe307861306ee 0x21f415d84491379)) (q (w 0xb1444f80970426 0x8b456c850702fa 0x137c30e866f0cd6 0x18bc35e88b11146) (w 0x12d440b85e48cd7 0x1ca415d8acd0966 0x20c43b28753145e 0x31c42d988351066))))) (q (q (q (q (w 0xbbc459866b116a 0x22a459283990c26 0x31cc14a88a51076 0xddc35788bd0292) (w 0x228c63c86bd1162 0x8bc144887c8cd7 0x227a40bc0870112 0x1d9415d82131866)) (q (w 0x14d445a8c71106a 0xbbc63a49bd852a 0x18dc177c9bd1166 0x31e440b883b0cd6) (w 0x1abc45e814918e6 0x229c45186bd1162 0x22f40a48c7303ba 0x1af435788a31162))) (q (q (w 0x315c15d41dd9142 0x1e9c3d187650e52 0x21f41098b0f0cd7 0xa1c1448565113e) (w 0x22f436e867f0cf6 0x22c41cd814918e6 0x18d41fd840b115e 0x20ec1774ad998f2)) (q (w 0x31ba177c149102e 0x21f410984491856 0x19fc1438289113e 0x10541e882ef0dba) (w 0x216c253814906ee 0x2a5a177c8a7115a 0x13cc592c89f02da 0x1a4415d85df0426)))) (q (q (q (w 0x1e8c50487651382 0xb2c1db879d0f4e 0xa5431389bd1166 0x22ca4dec39b0c92) (w 0x19ac1db82cb0ce2 0xa1c2b2889f0426 0x22f436e867f0cf6 0xfdc457839b137a)) (q (w 0x2b6445382ef1162 0x18cc42d88ad102e 0x21f409e8c790c6a 0x216c0ee88a3166e) (w 0x2d8a0eec8a1115a 0xa2445786830aca 0x4f4458887d07ee 0x70459242ef8292))) (q (q (w 0x270415d84eb09de 0x19ae3d387a30eca 0x14fc341854b0459 0x22c22a5c6bb0c66) (w 0xe6c45783f70892 0x19ea338c3b70776 0xa5427586dd0aca 0x19c43d1866b1382)) (q (w 0xbbc2a5828910fa 0x22cc45a82cb09aa 0x14fc29c8c79114e 0x18cc31a88a30a8a) (w 0x205c0ee88b70d76 0x776456885b1142 0xbbe41887250a25 0x22e22a5c8ab066d)))))) (q (q (q (q (q (w 0x43608688bb03ba 0x192414d85b70d21 0x179c1ba8c2083bb 0xec4401429b8bd6) (w 0x2a2335c17109b2 0x1a3a338c6fd0e1e 0x1a4a4dec36306c2 0x2a2089c113022a)) (q (w 0x109a054c39b15a6 0x4561ce84390906 0x2b4e1ce84190769 0x2b6616082bd076d) (w 0x12d207cc0f90769 0xd0c1db4b258676 0xd842594343876a 0x1e6c16a4c0586ba))) (q (q (w 0x1b2c36c8769044e 0xa2443f479b8f1a 0xeea615c2871843 0x17a2619c33d0676) (w 0x12ba62bc35d06c6 0xa244414c6f890a 0x31d621c84ae98e7 0x43263dc1e10d21)) (q (w 0xa2442c4c7d848e 0x3206121886098ff 0x17ac14d837d0df1 0x320e0a184b48537) (w 0x3202555c8691555 0x8b263ec10d18fa 0x5c42764c8182da 0x83c10b88c0990b)))) (q (q (q (w 0x322623f86a4990f 0x1e125fccbf91181 0x1b6a3c2c98f129a 0x2d6236dc5930b3e) (w 0x1b6c3c24c8b8146 0x1e162c9867a8db7 0xcda646c6dd0cfd 0x91c4354c8f9282)) (q (w 0x8ce04b82329923 0xdfa649c95d066d 0x1fb42e04b2b9656 0x325e57583d6992b) (w 0x228a64cc5af0a25 0x43463e885b048a 0x24744268a3e821b 0xa141194c9b9296))) (q (q (w 0x14dc284423382fa 0x25c4414c9d89be 0x321626c8c84993f 0x32861ae83630bc9) (w 0xeca651c79106fd 0x12b2652c2c1057a 0x1982653c35d06c2 0xc1a654c44f0af2)) (q (w 0xa1446a4cab8046 0xe741d94cad912e 0x32c61198906995f 0x28fa12ac22704a9) (w 0x1b3a659c839110a 0x1a9265ac78909b2 0x145a65bc5c50caa 0x135c2754cb98c1e))))) (q (q (q (q (w 0x190c13889e69977 0x89c26c8614997b 0x44408e84ae8c2b 0xfe01f810a8223) (w 0x277265fc4d7189d 0x1e841d94cc189be 0x1e841dd4cc39042 0x274c3324cc59042)) (q (w 0x33261d6861c998f 0x8ac665c087076d 0x13cc275816d0c1e 0x2d72666c7a10faa) (w 0x5b404384ed0c1e 0x1e843ea822d045e 0x333e22386611042 0x179c1be83751481))) (q (q (w 0x4cc07f4a418bd6 0x51c521413381ba 0xa1459a4cd186fa 0x335638287a299a7) (w 0xd7c62b8c0d060d 0x2cd443f4cd786ba 0x102c31b4cd982fa 0x83c5a84cdb8a86)) (q (w 0x330c3324cdd8af6 0x33861ce843f19bf 0x1534071871d0f19 0x13422a6c24f04a2) (w 0x338e360838d0816 0x3396275860f0765 0xfdc3184ce78596 0x33ae2c08c4e99d3)))) (q (q (q (w 0x2242298cc51979 0x19ac0bb86d8998b 0x184c30283b10f1a 0x33841d9857f0ada) (w 0x206c1658b0919ce 0x199441087d50f42 0x28842f2466b888e 0x121c3474ced8cc6)) (q (w 0x2eec2944cef8c4e 0x33b441085ad0efa 0x198a5ddc3770cc6 0x1604678c9c11046) (w 0x16b42894cf399d6 0x9dc59a888099eb 0x28842f34cf784ca 0x1a9a67dcaa919f3))) (q (q (w 0x186c1e545d18ba2 0x87c1c58bae99fb 0x1bce05286f2975f 0x33fe3c4848f0dad) (w 0x145265fc56f197d 0x278c1754d0182c6 0x144c0c18b6093c7 0x6144f14b618a2e)) (q (w 0x1e224f1c5150a26 0x1be2681c2eb0ee6 0x40c08b803d0de2 0x2d7c5b0403d81fe) (w 0x12cc51787e48de3 0x189417484870a26 0x14e42a282f496c3 0x97a682c6c10c62))))))))) (q (q (q (q (q (q (q (q (w 0x7d40da40e981d2 0x7ec0fe86a69a0f 0x27b61f989ec9a13 0x220c685ccd31181) (w 0x2374138826f1a1b 0xaec4ea86629a1f 0x32f24eac2130af6 0x2d56044845316aa)) (q (w 0x2c8a688c2650459 0x19a406b88270262 0x111c120857310be 0x23ac47888ed042e) (w 0x33da689c8e71142 0x101c1e54cf784d6 0x345e37387849a2b 0x1a924f9c8e513e5))) (q (q (w 0xd4c1714cf599ea 0x1c143e44d198792 0x347635786349a37 0x8bc68fc6770c69) (w 0x348e61c82309a43 0x30f625a8c3d0bd5 0x217c692c2411141 0x8c2694caff1a4f)) (q (w 0x2ac5284d2b82da 0x34be35786a69a5b 0x141a698c77f0fc9 0x164c33e81610c2e) (w 0x34ce35d863282c3 0x34d628783c50c6d 0x187269bc64d0c39 0x1af46744d398746)))) (q (q (q (w 0xddc0a28c3c99d3 0x1aec51a4c3d8892 0x34f6215861c9a77 0x26c269fc24110bd) (w 0x34a26a0c39b075e 0x8c2694c8dd0d7a 0x1af45a24d43810e 0x351e53f83b29a8b)) (q (w 0x26ec3d54d4989d6 0xe6c1da83d31a97 0x353e4dd8d409a9b 0x27cc19b864f0cf9) (w 0x3546472846308ea 0x19fc341865113e5 0x182c6774d519aa2 0x1dfc41783d31aa7))) (q (q (w 0x355628987e50fc2 0x13bc18281910a2d 0x1ebc53787050e4a 0x1f742894d578f56) (w 0x356620286348fbb 0x239c12089d110bd 0x35760ba8b171ab7 0x1a9435482a90ba9)) (q (w 0x2bb41e988f708fe 0x23a41cd862905d2 0x18d44e883ff11ce 0x34fc47783770bb6) (w 0x14d44f9858d0ca2 0x2bac5378d5d11da 0xddc2f587f50fee 0x237410b8d2911d6))))) (q (q (q (q (w 0x904599885e93e7 0x4140684d5f91ba 0x28c00c867b020e 0x2e7457b89bf1aa2) (w 0x18a41748aed1102 0x239c474839b187a 0x2bac31a89d107fe 0x17ac3fc877d0fea)) (q (w 0x23ac46e821706ee 0x14d44778d3f1a52 0x1fdc5378d5d11da 0x23841bb89f30bd6) (w 0x85c69488eb1abe 0x10dc6a7410591ba 0xa2c33a87f71aa2 0x30f41bb88810bd6))) (q (q (w 0xffc47388e111d2 0x217c31a89d10822 0x23ac08288bf1892 0x18cc46e82171a52) (w 0x1b7424384ac820b 0x41e341867d086e 0x21c33ac9bb0769 0x41c11784370f8a)) (q (w 0x28fa083c39b0d06 0xf4c0f58021023a 0x17a457b83d7171a 0x1ca431482e90576) (w 0x23bc57587650efa 0x1f0c3e787c70f92 0x51447684b50a6a 0x15dc2b5857d0892)))) (q (q (q (w 0xa1c14488bf1102 0xddc1cd810704ca 0xffc47388e111d2 0x18cc31a89d10822) (w 0x4142b28c4910be 0x23ac41f88df11c6 0x41646e82171a52 0x17a2083c5770bcd)) (q (w 0x1f742f447cf86ee 0x41608288a093e7 0x350269fc4d51aad 0x19ec4e484370f3a) (w 0x1a942d685ed0a26 0xf4c23f89df0c9a 0x18a4174839b1a7e 0x18d41ff88a111d2))) (q (q (w 0xbe408288f10c66 0xb2c26a84e71a52 0x353c51a88ec9a9f 0x239a6a7c10511e2) (w 0x23ba6a7cd4f13a2 0x4144788d4f17ce 0x2a862a28aa09a9f 0x4144788d4f11c2)) (q (w 0x17d40f98b8e820b 0x15145f74b8f8bfe 0x17d40f985d897df 0x291c67741f38bfe) (w 0x353e4e485128bb3 0x349a6a8c60f09e1 0x2282082c8dd020a 0x138c30e4d57842e)))))) (q (q (q (q (q (w 0x357e30785129abb 0x20c43bf872507a6 0x277c56b82e91066 0x23dc2d988eb11d2) (w 0x358e04d822e9ac3 0xf1a6b2c647147d 0x346c1814d678746 0x355e6ab85e89ad3)) (q (w 0xc0c28989c90ef1 0x35b61cd83d29ad7 0xeca6b2c6451ac9 0xf8c2964a25944a) (w 0x35be162850687c7 0x8ea6b8c4111a4d 0x9945314d73855a 0x35de1438a629aeb))) (q (q (w 0x1bbe37b86ef0075 0x239c04f8d21079d 0x5d453982c50596 0x90442f8d77117e) (w 0x18dc29a88ed1142 0x23c446e8d2911d6 0x12ca6bcc1050d76 0xfcc42f89df0292)) (q (w 0x33326bdc8eb0812 0x30f416588810512 0x1ffc5178d7b11ce 0x1abc2bb85eb0ff2) (w 0x84c69488eb06ee 0x41435d88f111ba 0x35ee1708506999b 0x35f626f832f0b1a)))) (q (q (q (w 0x35fe17983ff1a4d 0x35f428383bf0c39 0x1aec2948c290aae 0x137c082862f0d5e) (w 0x33346bb88be9afb 0x239457e8d7d11da 0xbe46bf8d2510be 0x23740828d790c5e)) (q (w 0x14f46b8863695fb 0x2bf646e8afd11c2 0x333617b83fb05e9 0xa3c05189f90d29) (w 0x23724fcc239047a 0x183c5764d719ae2 0x35841748b610562 0x23dc31285b311d2))) (q (q (w 0x1462576c8eb06ee 0xffc4e488e905d2 0x9043e7885f0fea 0x23ac0c088a1042e) (w 0x18942d988dd1a52 0x1aec47886af11ee 0x2d46b04b61820a 0x2d8411c823d051e)) (q (w 0x35c447088f70c4a 0x23c43578d290c6e 0x2bf447781050d76 0x35841598aec96c3) (w 0x22fa576c8f70c4a 0x135442f8d77188a 0x228447682170482 0x23bc2d988dd0a86))))) (q (q (q (q (w 0x23c435788f715fa 0x31165b081050d76 0xfac1d4812f1799 0x18bc47280b50753) (w 0x31144708aed05ea 0x23c457e88ef16c2 0x237408286af0d76 0x182428941059a52)) (q (w 0xd4c1724aed9822 0x2bf61bb84b285cb 0x22825b0cd3107b1 0xecc163800d0de2) (w 0x27244dd8b8d16ba 0x238c3bc877b15d6 0xba4314883f11be 0x239c223839b11c2))) (q (q (w 0xaea378c10511ea 0x182c1ea8a410236 0x198c254841d0956 0x1d844108cf70cd2) (w 0x18a441f88df11c6 0xf415d44ab8bd6 0x19a441387650e46 0xa144408145089a)) (q (w 0x8c41168cf7010e 0x13b445f816d001e 0x20fc47184eb19d6 0x1f5457584aa801f) (w 0x2b441ba800f0fa2 0x179c2da85eb09aa 0x16cc67d400f842e 0x2ca435b88f70957)))) (q (q (q (w 0x2862594c21719ee 0x4c406b4bcd82da 0x121c24482a0988b 0x18cc29f89b09a53) (w 0x1f5c3344d6193a2 0x5b413284ed1ae3 0x18b26bcc231045e 0x180c30489b39366)) (q (w 0x35fe21b86649afb 0xf9a6c0c0b51445 0x8ea6c1c23b0d3e 0xe8c6c14d858d3e) (w 0x15cc5944d838162 0x150c47788ed1142 0x2ca608288f51826 0x361e04f817d0461))) (q (q (w 0x15cc2bd88ed117e 0xbd4290823c9b13 0x8f40fd82ac9b17 0xfac6c6c49b0476) (w 0x362e47480b11b16 0x2d0e31285b31685 0xf246c7c09d1101 0x12ba6c8c437089a)) (q (w 0x28245178ab30566 0x18f4332881b104a 0xf3c1628d3e9b27 0x22041cc809d07a6) (w 0x364c21b844d1b22 0x18f4174866b11ce 0x238445088ed19ee 0x14fc46e88f713be))))))) (q (q (q (q (q (q (w 0x237c47186b50a8a 0x23ac08288f5107e 0x364e47486290c6e 0x8ec069806b1745) (w 0x2bac1eb80a31546 0xba418186c50ef2 0x23c431488e506ee 0x2741e782c50732)) (q (w 0x41447a844d1102 0x3a551c43711d6 0x22842b986631442 0x23d446e854311da) (w 0x646224d95820a 0xf5c18384b50146 0x2094575877d145e 0x1994622c81b1042))) (q (q (w 0x111c55188e69b2f 0x41447a83991b2e 0x238417483770c52 0x2a8e47588f11b2a) (w 0x365e223839b1b2d 0xb140a28d8f0795 0x1df45178303096a 0x36443328821104a)) (q (w 0x23745518d9711ce 0x3654470837705d2 0x18dc475810511ea 0x23d2551c8f10c52) (w 0x19a26c4c1051b12 0x16c5d14c45988a 0x16b42da86ad0e02 0x2df46b5847f0912)))) (q (q (q (w 0x220404e83cf058a 0x10dc225844d0f1a 0x237c4718d89188a 0x41447a88e5107e) (w 0xba41bb88f70c52 0x311636f83d2813b 0x28fc09d84890962 0x85c01089f30b6a)) (q (w 0xc0c18382c71142 0x27447386f1088e 0x238c17c837705d2 0x41447a883f11be) (w 0x220204ec8dd0c52 0x19a445f844d19a6 0x1fdc53789d319d6 0x22842b9800f0de3))) (q (q (w 0x274470854311da 0x18f431f864111ba 0x2a8c31d86090c16 0x18dc475810511ea) (w 0x33dc46e400f91e2 0x23d46c9800f013b 0x17aa007c8e9020a 0x237467b82170de2)) (q (w 0x41447a85730c12 0x2d4410b88dc8de3 0x23ac1bb810511ea 0xddc2b986f1013a) (w 0x23c447088ed1142 0x23bc29c853d0a6a 0x23ac08288f5001e 0x27447a400f8c6e))))) (q (q (q (q (w 0x1bc45a8409d820a 0x22841bb8573042e 0x14d447888e111da 0x41447a85390a7a) (w 0x2c46c283ea8de3 0x176c58f8d1287d7 0x150c187810511ea 0x1b146c183eb05ea)) (q (w 0x1bc405881050bb6 0x18dc007809d11ba 0xbd41d44aa391d6 0x2a8c47886b50a8a) (w 0x2c404e88dd0de2 0x23ac4728637001e 0x28bc5dc83b2801f 0x209457587a1013b))) (q (q (w 0x189c332881b1042 0x111c47b89df0c7a 0x1bc6474839b11d6 0x2eea4efc2e9060d) (w 0x23bc26f85070aca 0x23ba551c37713be 0x16b45ce8629172e 0xbf40688d570146)) (q (w 0xb140988aa30032 0x2d741d984b5010e 0x1e843948a2f1a82 0x208c4128aeb0efa) (w 0x111c332881b1042 0x2a8e47083770736 0x19a410b8c171045 0x137c28385651142)))) (q (q (q (w 0xf5c24480a69777 0x2eec47782e907a6 0xb1416387890e1a 0x1e844fa8d410766) (w 0xe6c22388df11c6 0x27ca5ddc8e106ee 0x1f3a689c2e90b6a 0x23bc26f85290b5a)) (q (w 0x1e3438087cd1a26 0x15e4244814b11da 0x19a425684b50ae6 0x2eec41087c70ff2) (w 0x1804304863f0c82 0x1ad447883771546 0x237c4718cf70de2 0x238431780b9107e))) (q (q (w 0xffc474841105e6 0x3c20488e7088e 0x237408288f511d6 0x13cc5e688e6801f) (w 0xe7c1e982fb19c2 0x2f045c58299147e 0xdc45758a090faa 0x20842db85b106f6)) (q (w 0x2aa467d8b511036 0x23b44508573042e 0x20fc46f88e30a6a 0x41447a863d19ee) (w 0x103c31b8b2911c2 0x189c46e86c111e2 0x1f3600786b711ee 0x6146088a070a31)))))) (q (q (q (q (q (w 0x17a2503c5b3052e 0x841bd89df181a 0x1a3c30782ee9547 0x15e45518bc113ee) (w 0x85c67d8569140e 0x23bc17485b31142 0x237c47186270f9a 0x23dc31e8cf7107e)) (q (w 0x238408288f50d6e 0x23c420786371652 0x362c00788dd0d82 0x237447886371652) (w 0x3c35b86c1081e 0x15cc5a8400f9a4e 0x1f362b98cce85df 0xc2233ac6750f89))) (q (q (w 0x3141dd4b2999aa 0x7fc15640c58602 0x4fc4f04bbb8d3a 0x3e00788dc979b) (w 0x199266aca270cc9 0x101431b4a299452 0x2d9e2238b669a27 0x16c451f4d418736)) (q (w 0x18fc3314d578b6e 0xa6451f4d838ad2 0xba44fb4d85852e 0xe7c24686270b66) (w 0x309e26a8c269b13 0x13ac6c5c6090cc1 0x1e8c3d089c11042 0x139c1d784471362)))) (q (q (q (w 0x26c616582f90ae6 0x277a5a7cb4f0cd1 0x83c5a74d8f8e0a 0x5f413288bf1b23) (w 0x111c4508231045e 0xe6c4d888ed06ee 0x274447383ff11d2 0x103c475841111c2)) (q (w 0x41447a800f0c6a 0x237410b8c3c9b27 0x22846c9809b1102 0x104447089d111ce) (w 0x3c31a840f11d6 0x36560be8a4a9b27 0x23b46c9857b117e 0x23a4475839b1362))) (q (q (w 0xffc20788e711c2 0x41447a89d10822 0x22824d8c00f0c6a 0x26c64d8885f1892) (w 0x23c2624c0790475 0x21c69548f19362 0x33d26c9c4ef1363 0x18ec4e48cf588fe)) (q (w 0x19ac378879d07a6 0x18a42238d611a7e 0x23a4475839b05d2 0x349442f83ff081e) (w 0x20fc46f88e30596 0x151447088a10c6a 0x18cc29c88ef09aa 0x3c4788a3511da))))) (q (q (q (q (w 0x41608288f519ee 0x356a378c0a30479 0x237400788a1020a 0x41639287a2801f) (w 0x20fe2448481147d 0x1eaa46fcc450959 0x2de41ec48e193a6 0x23b61658b7a91c7)) (q (w 0x18da477c6c11471 0x26ec1d948f18a6a 0x1e225bcc7df11eb 0x199433183470876) (w 0x34963208664988b 0x19926adc6b715fd 0x35863208b8d11c2 0x314e2758c530605))) (q (q (w 0x28726cbc6b50c65 0xc226cccc110b66 0x1b326cdc5eb181a 0x28743484d9d8116) (w 0x367e0508a3a943b 0x36862b68171136d 0x12ba251c4290945 0x2e426d1c693148e)) (q (w 0x1b467184cf0852 0xe3418d802b00d6 0x12ba5c8c40b0d82 0x134c2754ce3888e) (w 0x28ee1d38a3a9b4b 0x124a6d3c53d0829 0x2a1c5ae4da98f76 0x2a1e4e989bb088e)))) (q (q (q (w 0x12526d5c7d71551 0x198a6d6c6d50f7a 0xf226d7c63f0ae2 0x18da6d8c3a307e6) (w 0x2b454d4db387e6 0x32e665c83d29b6b 0x1724352812f0d4d 0x2e4e2998b929b6f)) (q (w 0x2f626dcc00505ad 0x1a026ddc5c309c6 0x33026dec4750b32 0x14cc54f4cc18a66) (w 0x7840ef85149b7f 0x370e2408bb89b83 0x2a32692c4431a49 0xfd45114b6596ca))) (q (q (w 0x135c65a4dc58162 0x371e1bb84ac996b 0x37261db860f09d5 0x372e31f856d0cc5) (w 0x9426e6cb5b0cc1 0x183c4fb4dcf84da 0x189c2438d550c12 0x2f0434949f785d2)) (q (w 0x206c1b8837b1412 0x16c42db866305de 0x18f43138573143a 0x374651284ac9aab) (w 0xbca445c88b066d 0x18f45ba4dd3861a 0x37562268a2896eb 0x19926ebc4531525)))))))) (q (q (q (q (q (q (q (w 0xac45f24dd9888e 0x16cc5548cfb1036 0xbd25f2c63d0c4a 0x170c2984ddb8a42) (w 0x6a436b4ddd89c6 0xa5448641a98f12 0x9426efc28111e6 0x1c6c51f80e30c96)) (q (w 0x354c1ea464b8dfa 0x1f943f0877f105e 0x354e24385b317ba 0x378640d89c917b9) (w 0x1a926f1c9d31519 0x8aa6f2c36b06d2 0x11246d14de7850a 0x9940438d409bd3))) (q (q (w 0x37b63128bde9bd7 0x2b5233ac675095d 0x11fc5d24def8ae6 0x37c63578632974b) (w 0x9e464fcc9f045d 0x352e6a58ace9be7 0x242a6fac6c11215 0x243a6fbc9110d6a)) (q (w 0x2b5a6fcc90b0d76 0x28c417823b051e 0x189c5ee8d530fc2 0x36ac6f74d538b66) (w 0x20846e64dab8ae6 0x37bc3ec87d513ae 0x84c4654dfb8ae6 0x6044fc4dfd9202)))) (q (q (q (w 0x18a42438d530b66 0x236435788da9aa7 0x38065ff890e9bff 0x25aa6a9c39b1aa5) (w 0x2a4a701c96f0d76 0x2bac4dd8acf017a 0x111c25787c30f8a 0x8c46f5822c9c0b)) (q (w 0x381e22688589bd7 0x28a2704c2751519 0x1aec4c24e0b8566 0xa546f44e0d9312) (w 0x352c5ae4de98c92 0xe6c70280c3017e 0x314414a88288187 0x352e1328281001e))) (q (q (w 0x224702c453178d 0x114c3d283b49c1f 0x9fc1174e118112 0x385666988ca9c27) (w 0x30a70bc57319f5 0x383a061c627090e 0x190c0074e198736 0x18f42b98d989c37)) (q (w 0x387e0a288589c3b 0x38860a284490ce9 0x1b4601d81a30da1 0x2a6a711cac716b9) (w 0x16ec3484a9b8166 0x19822ddc625052e 0x6045ee4a219442 0xa3c3fa82391392))))) (q (q (q (q (w 0x16cc2b98e1d0bce 0x15ec5544e258c4a 0x15cc6788dee9c4f 0x15e43b68db89c53) (w 0x360c62289df0606 0x1f944e9872b0cc6 0x311617483770fbe 0x1e843ea8d931611)) (q (w 0x1ed26c9c4d50596 0x9946f94e2b80fe 0x12d451386689be7 0x38b609f844d144f) (w 0x5245218a870f89 0x346668c83ca9c5f 0x290a70dce1b0cc5 0x19a415c8825145e))) (q (q (w 0x2e7a15cc447169e 0xae2521c9bb13a6 0x51451342b986ee 0x35c45404a27889a) (w 0x17c41f4b9f888e 0xc1c25a84ad0b5e 0x1df451785131b82 0x206c41088251392)) (q (w 0x18a41bb8b4f0cd2 0x1f742f2405f85d2 0x1e843ea8ce48fbb 0x38b2672c6671042) (w 0x16b46444d7186ee 0x38c63bf87d89c5b 0x19ec33e828908f1 0x175419783350aae)))) (q (q (q (w 0x193435486a503fe 0xddc5948b089c67 0x9fc70d4e358596 0x19645c04e1b84ca) (w 0x38de47086629703 0x38e63ea88211c35 0x2e7271dc63d0d1d 0x26ec3bf8a69017a)) (q (w 0x8e2534c7df0fca 0x145a71ec23d0256 0xba416584d514d2 0x2acc30583d294d3) (w 0x13545a64e3f890e 0x1b7e36f83d8969b 0x39061bc814b0969 0x390e1d580b507d9))) (q (q (w 0xb8a722c1270559 0x378c4164e47865e 0x392653f8b169bc7 0x2c4a725caa7186d) (w 0x11245308e4d8112 0x16cc4fb4e4f827e 0x1d6e3ad85289ca3 0x35ea594cb290765)) (q (w 0x14a4614832f0aae 0x20bc61b4e5389be 0x395e2c6867c9cab 0x340e24384831a05) (w 0xf5a72cc2cb076d 0x357e57589c91abe 0xb146d24e5b85d2 0xcda6d2c3170a52)))))) (q (q (q (q (q (w 0x1f5c3334e5d92c2 0x39861bb83029cbf 0xf2a5b5cb6b02bd 0x23d43bd4e6385ba) (w 0x399629f89a291eb 0x28c00c808701a9 0x275c1eb8305076e 0x1f443ec8aeb0e56)) (q (w 0xe6c26a82cb09de 0x4141db4e6785d2 0xe6c17482cb0a2e 0x1aec536410589aa) (w 0x1e341758c9894db 0x32661ce86d90eee 0xcda479c00f11e5 0x239419b4e6992b2))) (q (q (w 0x1efe32a87be9cd7 0x36fa40fc591103d 0x14ec6dd4dbf8b26 0x39b66fa89049b77) (w 0x2e52630c26b18c1 0x137c6314b958b2a 0x456323811498c7 0x1fa267bccf71a1d)) (q (w 0x89c0b547e984ee 0x33863208ce082d7 0x2dda5c8c5451721 0x1ac5b54b7784e2) (w 0x1f8e41d87e296d7 0x32ca0a1c1430df5 0x4c05446fb9112 0x32ce3238d888153)))) (q (q (q (w 0x37ca513c277144d 0xd846814d0f84ea 0x357e3148d5e9a07 0x2f02600c3611801) (w 0xd8467f4bc186c2 0x287e3128a1e99ff 0x20fa379c0130de5 0xd8c6ab483f86c2)) (q (w 0x34a61b08d289aaf 0x30b26c4c6271c7d 0x18a47334c2d86c2 0x281e3128a069be7) (w 0x29026e1c39f1b85 0x189c4fc4a4198ae 0x1e6e15e879a93f3 0x88e111804f0449))) (q (q (w 0x1bdc3c885b30701 0x1b5c3b982ed0676 0x4c25784ad00c6 0x7ac567811b06c6) (w 0x20945178bb91566 0xf4c41087a10766 0x2bac1cd8627090e 0x199440d8a0919de)) (q (w 0x2a208dc4470c7a 0xafc68140a98582 0xbb613a89d4844b 0x29ca3b9c62914d1) (w 0x86455149d582ea 0x1b9c22f867a94d3 0x16742c58c9294e7 0x340e39583029547))))) (q (q (q (q (w 0x324a0a7c727029d 0x344a393c5950b0e 0x26c7094c938a8a 0x2f5e23e8bd69c27) (w 0x38fe229839b178d 0x514733c4871b45 0x112c3344e6f889a 0x26ec4e98dcc9ce3)) (q (w 0x16041658ce49b9b 0x12e02587f29ce7 0x1fce34981eb0d1d 0x141a73aca010c59) (w 0x29d25c7c53f171e 0xeea73bc58102ea 0xb2c6e44e79888e 0x2eb62998bac9cf7))) (q (q (w 0x17da73ec4471365 0x27521a8c5fd06a2 0xe641da4e7f8596 0x32362368c8c9d03) (w 0x22f2621c5b31885 0x2da2741c8b71ca2 0x1ae44cf4e858042 0x2412743c9a7130e)) (q (w 0x212a744c9110d6e 0x198a745c8570d6e 0xd5c33f4e8d8c02 0x1abc3268e8f8cfa) (w 0xffc20882f29d23 0x3a562b984f29d27 0x229c4578e831169 0x39444844e839162)))) (q (q (q (w 0x241448588fb1222 0x3a6617985309d2f 0x261274dc63d1565 0xbba74ec8b1042e) (w 0x15cc4d24e9f86ee 0x13b2750c991133e 0x16cc70b4ea382da 0x328e3658ca29d4b)) (q (w 0x2d0c63682e7179d 0x13225a1c9c91412 0x2bd474c4bcf881e 0x3a66416869098db) (w 0x3a52753c0871b99 0x2b52754c17705a6 0xfdc1794c439886 0x344c1794eab8816))) (q (q (w 0xddc5604ead9b66 0x3abe0c08af49583 0x74e0e881d30459 0x6d2758c24312b1) (w 0x6d602b833303a6 0x2a420e9c07b045d 0x1ac46f24eb394de 0xdac5cb4eb58c9a)) (q (w 0x28f44b04b9786ce 0x190c31e8e6b1d6f 0xccc1b4832b06d6 0x31444a24e6b8662) (w 0x9f44f688e511fe 0x25444958a811282 0xd9c1b485390a8a 0x90458a88689d73))))))) (q (q (q (q (q (q (w 0x9f44728c51128a 0x28243ea8eb911fe 0x994554881b1042 0x85610a82ba962b) (w 0x25145d98bc10262 0x250416489ed0802 0x1a4454084eb0b72 0x1d943ea85bb1716)) (q (w 0x206c41388211412 0x239447f82951552 0x24ac26a862504fa 0x17f429c854512a2) (w 0x18f458a89490d82 0xd9c1b2836906d6 0x2c561328915108a 0x133426783c308f9))) (q (q (w 0xa1457f815b0462 0x154028836506d2 0x11f6120886882b7 0x23fc5cf894113a2) (w 0x2544495815b1292 0x1ad42fe85390a8a 0x76c0eb8b1512c2 0x15941b2836b04ca)) (q (w 0x1dc20adc3311546 0x14e429441d78a22 0x379430b836706d6 0x25423b8c9610d6a) (w 0x2a023b8c77103ae 0x2512542c447150a 0x131c18283f705d2 0x198443484370046)))) (q (q (q (w 0x1cac41086c115fe 0x2a143ec87d51292 0xd941b48a810596 0x2a1450d8940950b) (w 0x29da542c7710c7a 0xae02884050056 0xac53bcccf1281 0x151453586391292)) (q (w 0x1dc431e8a851256 0x26453b402b8aca 0x18cc11786c11292 0x18f401589510a72) (w 0x207c551815b0ee2 0x22ac2b289550662 0xcac69985aa8057 0x9820adc4e70666))) (q (q (w 0x986329828103a6 0xab43b8c18b0471 0x56c29c8eb504c2 0xcac273802b0b56) (w 0x255402b80550666 0x15c3b8402b836a 0x6d6156815b972e 0xffc4a0811b1289)) (q (w 0x18dc12088691456 0x1b0435a894912c2 0x23fc1108275101a 0x14fc464805700a2) (w 0x253436d85970e4e 0x255419883330056 0x2cd4445402b9156 0x22ac12188fe84c3))))) (q (q (q (q (w 0xae01585ab92b2 0x2a3236dc3a70799 0x390c4a24727903a 0x140c18882e28ee3) (w 0x1c02188c3cd0792 0xb4371480d8296 0x99413b8260903f 0x25660be8b7084c3)) (q (w 0x222a53bc281045d 0x9f40da4a859c26 0x1ad402a817d045a 0x17e402b85f50442) (w 0xd941b585ab0a7e 0x6d6028802b12aa 0x2a8e15b82af1b45 0x111c08d8627090e))) (q (q (w 0x28ac1ff8941128a 0x18f412088690c6e 0x252435d895d1156 0x17d435a89610d82) (w 0x25541b583650056 0x9d46794b158b56 0x2504335894896e3 0x21141ad89d115fe)) (q (w 0x16ac0da894d122a 0xa547374bb39cd6 0x9f414288e51116 0x25044f68a1b128a) (w 0x2ecc36089490cd6 0xcc419983690656 0x2454422836706b6 0x22ac0da894d12aa)))) (q (q (q (w 0x39ac4a886250b56 0x33dc13b8a849767 0x39ac5b888c91766 0x254426a85451256) (w 0x21a40da894d0a72 0x16ac58a88ab0482 0xccc198832b12aa 0x17ec6118220950b)) (q (w 0x1441b2836b0d76 0x16ac015895500ae 0x33dc33589408057 0x356c51e89d11292) (w 0x39ac54289610d6a 0x904434802b12ba 0x14e42a288ab1256 0xd6c1b4836b162a))) (q (q (w 0x16ac4aa8915108a 0x982015c1b5129a 0x14619883330656 0x2bac0dac0a307b1) (w 0xe6c69f83d284c3 0xae01588fe8b57 0x25424aac535172d 0x358a542c94d1aa6)) (q (w 0x222c4ae8b158512 0xb2c6e88449088e 0xcac4e889410736 0xddc24383310666) (w 0x39444a88955129a 0x90447f4b978056 0x2e5e5cb8bb390d2 0x150c29e8a851281)))))) (q (q (q (q (w 0xac5cb892b080a 0x2322542c6350c66 0x19ac2bd894d02fa 0x250449582b91bd6) (w 0x318443489d10822 0x18ec326824112ba 0x28f46f288ff11ca 0xda41b58a8512c2)) (q (w 0xac48a884506b6 0xd9c1b487710c6a 0x245656386608ee3 0x2a1616585730766) (w 0x2ecc3b88aff1291 0x21a470c888a8ee3 0x24c04b8941128a 0x14411780991c86))) (q (q (w 0xccc1b4832b1cd6 0x14647f83670662 0x222c1cd84871c41 0x390c04b8941128a) (w 0x258411780870132 0x257435e86af1292 0xccc1b4832b00a2 0x23fc3b883670662)) (q (w 0x66c180892a80a3 0x14a427981810a7a 0x134c39d87d50a62 0x33cc66e88271042) (w 0xd9c1b58e6b0cc6 0x14413288ff042e 0x25340ba802b0aee 0x30544954ac792aa)))) (q (q (q (w 0x25144f689411cfe 0x25244b081451a96 0xa2435e86af1116 0xda41958ac712ba) (w 0x1dc41b383310666 0x14401588ff042e 0x3692563c955129a 0xd941b5853d0822)) (q (w 0xd964aa894d06ce 0x252435b82ad1425 0x21a41b2892b06ee 0x2d4441087d50482) (w 0x23942b986430cc6 0x2324143827d12ba 0x1544aa894d158e 0x23fc10b877100ae))) (q (q (w 0xd9602882650056 0xd9e1b4836b1479 0x16d415d8d430079 0x222c2f3844d028a) (w 0xa143b287230e52 0x209c411837d06ea 0x2d44464816d02ee 0x190c6798e290cc6)) (q (w 0x1adc4a4836711ca 0x13542b98ea512c2 0xd6c19883330656 0x23fc10b8771108a) (w 0xd944a8805104ca 0x3d8056 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250518020),(7,16711630906),(18,9740061028098951421956),(19,9740205152083120300036),(21,1695856),(30,1121510115058163753),(31,66497856833787026402869393),(37,13540261456164526620678),(40,136903090733097),(47,93546427848871889607731289011886767291816757372092422),(51,126940162754778232313184264),(78,583981373029461656867476285911297927299145),(83,152834129723415),(84,3136320309993406652420),(87,8302007728899599098009),(91,76775054668777454925660358),(97,4686035998007800537113),(98,102762089251003545854091273),(116,1126004373065261213),(117,120409141239978),(124,102761830983064717237657620),(130,292184982837838984368496099348),(131,13577312605488040771629),(134,8117522257818525302908),(136,1585320401322631191),(137,14093884496544901898271),(138,15237582615369187237914),(141,4686035998007800537148),(144,126940679326662691903455254),(153,703177749821822150881258446868),(161,1062181872851422762905601449992),(166,1582186419313723367543556622385158),(167,1947304454500553425822304321011718),(173,127558718447806),(174,123156108116120),(176,77380587593332633129042108),(181,124825391170226766032961571),(195,1324083581899038754),(212,65798611401359282513404559324264660998),(218,12618253054838561235014),(219,128655344099495),(233,1540251),(235,1540199),(238,14093884494345543311407),(249,633902075796053851399440351440),(252,16040427691),(262,742796666782169733297973993489),(266,96716463925156081215733777),(270,1085480771773636766),(273,16107577516),(274,38387305919409498479984711),(281,15369347229),(298,94905178115550791399137306),(304,15237690713305317564486),(333,4103509998749566675668713971934376837274386438),(336,311984466277949301900057903110),(348,309519165960682797818228252732),(362,11953940561512800755716),(363,11953940565911115702276),(370,125359158362309),(373,179226167279687),(374,37783433377453643022049312),(375,37783433377473435439431728),(377,14362935495),(378,15436677319),(379,15436792007),(392,70428046519326764671738004),(404,12950091770787864870978),(417,1531270608053706772),(420,119688341966159519812812806),(421,129661279064764051601522700),(424,9445818464106941358256),(426,8560320698774942449828),(434,136904701501481),(447,12396644407632368042000),(448,12396716465226405969936),(449,12396716473473078722576),(456,596747853952022052270171693201),(458,1080987069898653896),(459,1008921229187940496),(464,1824007332880351315),(468,76775054659769705311027350),(472,13134536690778379681813),(497,70126220951343373172916375),(501,9482774990553374834841),(531,124826092304153396034289690),(554,980563363679057017564230549533),(569,9335025397028340605076),(571,9298226489421435977940),(574,113809654554665),(585,12913288357932669026334),(586,12913288357382577635358),(592,1008928926708973726),(593,1144037465621504158),(594,1144036915530088606),(597,38388006967749042118295600),(677,128657491853352),(678,28683330126454147512456834814838543505086860214300),(679,1603342497420714052),(682,128452869835063674763231274),(725,19608202276108986149908894951907295273),(733,14093884496543895527471),(734,277332120402588647808542720046),(735,13503584177088541573166),(736,13503584176538450182190),(744,9445881521098995515567),(746,1080995317913796782),(747,1144046262788374702),(748,13023973340269211557975),(778,126035018231859363464044579),(796,136905372737737),(805,234970917046957106232311789917721866099207077441437702),(821,170161456236168507727740851050985552158726),(824,25994783020972103023329286),(826,29319919527918515347783700),(842,1720444884026638398),(843,1477220814650114065),(868,1751936541212590084),(869,14352044320389790793794),(870,1769950939722072068),(871,1787965338231554052),(872,12629004745081068440525784533113552900),(873,1805979736741036036),(874,14794766178158820032578),(875,14610172612439680614406),(876,1842008533760000004),(877,120960574849172),(878,139105066270805),(879,13023932792477858709526),(880,123314344747336099095494722),(881,87971199090824),(882,3547417),(883,16980598910),(884,193140408490553001469529890820),(885,3318025),(886,3350793),(887,1582216129874555527191914881269764),(888,1359895),(889,1764762774112797123438590556241924),(890,3350797),(891,14351918195407746891782),(892,14462598659850004201478),(893,386269332112014665571836854288),(894,14794640053176776130566),(895,127243058301481241373081635),(896,15089787958356128956422),(897,1769964137351905363),(898,3481929),(899,3252501),(902,3252503),(904,9335025397028340605081),(906,3449113),(907,120960776315090),(908,3219739),(910,3350811),(911,3416349),(913,3547421),(914,3481959),(915,38388007003783336561180717),(916,3481969),(917,3514697),(920,3252519),(922,3350823),(925,3547433),(926,3219755),(928,3350827),(930,309515537707317774504882896908),(931,3481901),(932,3547437),(933,3252537),(934,3350841),(935,3383611),(936,3416379),(937,3547451),(938,3350845),(940,3350847),(941,77682228711892985113526463),(946,3547457),(947,3187055),(949,3219781),(950,3252549),(952,140754200158249),(953,31133566489239492302782489),(954,12433582936723997425730),(958,3449161),(959,3514711),(960,3219805),(962,9445872513900143747292),(963,1531332181376016466),(964,14610298737421724516418),(965,1139548707924156542),(966,15053020595190753755202),(967,14499618272979467206722),(970,3285329),(972,1080989263283986472),(973,37726371519691933227391263385283329548183045980164),(975,13909408032113662918716),(976,3449173),(978,1535796199658586172),(980,17046683673),(982,1544788004811014176),(984,1067470223769706644),(986,140200283291802),(987,137454725931218),(991,1148547663124029610),(997,1540247),(998,56824125757407282324054101),(999,13577312605487772540976),(1001,12987016787981905764384),(1002,3449189),(1003,3121509),(1006,292188005484523999757662289990),(1008,3449191),(1009,1697280617460084637700),(1012,85838345315541998721253396),(1013,130307765665957),(1016,1153058409979633880),(1017,14093884496544902397999),(1021,1139547611097522392),(1022,837764099160416317),(1025,15237560108916392214578),(1026,9187519006129589387428),(1027,13577312604387119996973),(1030,1012664271464551554390421651462),(1031,13134590743870720811049),(1035,1139457437653475349),(1036,13577312604387119833129),(1038,25569468534),(1039,900807896673190032),(1044,14130498728526183006240),(1045,13134568225872583958569),(1055,2150175607069896720337866078683142),(1093,1053962173263609884),(1135,292183169190877664491053121606),(1136,3121495),(1137,12138489076939800231958),(1142,2393574425531799634104970014957638),(1143,1121528813736173784),(1144,136904701681880),(1145,12483231802),(1146,1481734860644696132),(1162,1535796200598241372),(1196,125906632155284),(1237,12986944727088997072925),(1238,139646433435713),(1239,12544240884268099321929),(1240,303125),(1241,4612235524110300315740),(1242,1711436585125773371),(1243,262470492037476332791580901380),(1244,77380587570812985590685902),(1245,3416405),(1246,1720444884832141391),(1247,139105067114622),(1248,3481957),(1249,15302230164),(1250,1360021),(1251,1884309),(1252,3383655),(1253,2941285),(1254,1126028565139980498),(1255,1360025),(1256,140754200207513),(1257,3416445),(1258,34155881083305464107999273),(1259,3514709),(1260,9187455939787927240776),(1261,1540117),(1262,1085495068914892973),(1263,12101528030949210136584),(1264,12987070831177568092189),(1265,3991994022093142498183660141172383771250524166),(1266,1013423177534283929),(1267,14020088513048594579485),(1268,120960776315028),(1269,120960776315033),(1270,1121518367436087494),(1271,1126004373065261205),(1272,137454121869525),(1273,292188005484501479009538326576),(1274,3449175),(1275,4685968447312595968073),(1276,6124891050103695663186),(1277,16779067605),(1278,12987079838376689066016),(1279,3088743),(1280,3449209),(1281,139103389237435),(1282,1540262),(1283,314473646385412905921453350953),(1284,3383679),(1285,96717644530288698295975965),(1286,94906395879884483602112562),(1287,12986944728738130567197),(1288,972895731106496665),(1289,1556633),(1290,1253439),(1291,15369470125),(1292,1745060),(1293,1745084),(1294,314473646569925404647940931632),(1295,38387896287284599861264432),(1296,1661896990164615260),(1297,972895731307823254),(1298,1589821251701588036),(1299,4612172460518827106333),(1300,37783433305411993916112928),(1301,136904768659609),(1302,636376444422170651739676778644),(1303,3514721),(1304,2892097),(1305,140754200355045),(1306,140754200436965),(1307,1153061709319864508),(1308,1153058409979617496),(1309,1013428677709635732),(1310,140203706269883),(1311,2150158270771006118235229424582662),(1312,61146779985817524696903957444972232710),(1313,15385147558010427047996),(1314,140754200223957),(1315,3137889),(1316,267425576998903236601678430228),(1317,1343641),(1318,15436603559),(1319,15436406934),(1320,1884310),(1321,1153058409308528856),(1322,977391630326628438),(1323,9482581286284998475860),(1324,117108324352148),(1325,977391630326628436),(1326,136904567357641),(1327,9445872513899338105005),(1328,1535780805421957152),(1329,1540249),(1330,14295449750),(1331,136904567234713),(1332,34156213151728085561057297),(1333,136904768561305),(1334,9335178538109248176301),(1335,3416421),(1336,3023205),(1337,9445872506202085826686),(1338,309521886043610277204814233612),(1339,16980074644),(1340,113260503416976),(1341,113262516904097),(1342,3088727),(1343,2924885),(1344,13134568225872584286281),(1345,1603338098971279396),(1346,309521886228262389718572482633),(1347,15385147560759206051860),(1348,1711436584052031547),(1349,118761551593620),(1350,14020097521898190503981),(1351,12961311744027297408778765592730583044),(1352,27918278774),(1353,1531274456680013844),(1354,1153061709319864540),(1355,16979959972),(1356,1153060609606656197),(1357,2089119),(1358,1139538264443338925),(1359,1062977070912282820),(1360,1153058409979388057),(1361,314473646569853338256736264253),(1362,1148557009912398040),(1363,3137917),(1364,1711437685778645052),(1365,1139548708125474840),(1366,11806776430441095626784),(1367,1153058409979510985),(1368,17114292374),(1369,14093884496543493054526),(1370,9445881521098324631742),(1371,12581539681536896794656),(1372,9297996750854388424749),(1373,9408979025753261441212),(1374,1126004372998037658),(1375,1157564209166024768),(1376,13171484234766650777648),(1377,12544348970109400285204),(1378,8707908163813708046537),(1380,14056711752231344799776),(1381,1720444882952634419),(1382,94905362591999278646181930),(1383,12618104422856248696854),(1384,13577312604388260847633),(1385,1531276106215890964),(1386,1603340847884836900),(1387,115457101755155197662519358),(1388,186922681524244),(1389,1085496718383685828),(1390,990912329042010308),(1391,1085496718383702214),(1392,77380587593335932066791632),(1393,9408979020804519690448),(1394,1040457422299799716),(1395,120960574963908),(1396,37783433413511580522160188),(1397,3383639),(1398,7748766872050815147557787460485182),(1399,114861087508179586625536036),(1400,15385147566807593746468),(1401,9482770507296993689696),(1402,14429765785),(1403,12101573072442572193800),(1404,1603349094557589540),(1405,940942028867007173638538887204),(1406,12987016787982039982112),(1407,140754200305817),(1408,1153058409174204617),(1409,1144031961552691283),(1410,140754200223897),(1411,14429962393),(1412,12544240884268099248148),(1413,12544240881519320178708),(1414,17047683198),(1415,12544222866021097381913),(1416,1153061709117382719),(1417,102762421346442267177754644),(1418,16979828889),(1419,13134568224771998818340),(1420,1761446),(1421,1535783004847767588),(1422,139646432976921),(1423,1228863),(1424,136904835670165),(1425,15975173135897138167840),(1426,12986944727638082101280),(1427,1143997876692066345),(1428,27808430166968156451012616),(1429,1947311891813782304172406491709446),(1430,1556519),(1431,516135),(1432,136903694819516),(1433,140754200109209),(1434,1540253),(1435,2072733),(1436,1153058409308422345),(1437,14295728285),(1438,16980287645),(1439,14295728281),(1440,139647976980564),(1441,8377170021392622178190477824417893),(1442,140754200305877),(1443,14020088513050473963580),(1444,12986944727638283100185),(1445,1715930838434857028),(1446,108203214751036999385817126),(1447,37783101313557162728325168),(1448,37783433377477283730128944),(1449,140754200305879),(1450,4612068869479650795545),(1451,309521886043754412736338427924),(1452,1228839),(1453,1531291499445788692),(1454,12544348973407935283220),(1455,31133492715770148257054724),(1456,13245293721362373328918),(1457,32644723813298474989461524),(1458,314474552895301184349811351588),(1459,37783433305407045442699284),(1460,12101501001654192971784),(1461,123156108116105),(1462,1139548159443697773),(1463,9372081033454781399241),(1464,37783433323428589636788265),(1465,13423091849),(1466,14020097521897922068509),(1467,1711436584387567645),(1468,1616842849465811012),(1469,292182262238213496642069905476),(1470,31133308234820811571667012),(1471,9408924972660920434886),(1472,140754603065531),(1473,12618253054838091432006),(1474,3088753),(1475,25233924183),(1476,66497856833785376866992273),(1477,14093884498194169839678),(1478,12618104424505784590406),(1479,633902076091224275676240150724),(1480,9187564039926101622936),(1481,1148550411634647238),(1482,1085493419445952713),(1484,13577312604388260913200),(1485,1080989263283986477),(1486,12618104419007823659030),(1487,309517654618958859791048974396),(1488,972895727750684808),(1489,140201558532240),(1490,12618577332155284381778),(1491,995415928669397190),(1492,1855605648533454880),(1493,9298154428528259072029),(1494,77380661380308378211451056),(1495,9445818464105129156753),(1496,1711437685778513980),(1498,1657456062095818800),(1499,9445881521098995851454),(1500,58492968690803916469930165103328043077),(1501,1157556508693053598),(1502,881516070392514679996881862677),(1503,13134568224772871331913),(1504,2576128491667288936085706539925510),(1505,25233924199),(1506,999917878962077849),(1507,37783433282889047305846804),(1508,9408965508355698909374),(1509,1153061707172241598),(1510,12987070831177568067609),(1511,75263934305763912938946713),(1512,3137913),(1513,1761470),(1514,12101519022649973981192),(1515,76170296584038411727503456),(1516,8781695141208057897161),(1517,114860497212360430753120276),(1518,13208400242012121243686),(1519,108203546859990918712041510),(1520,1121515610670022720),(1521,99136086609449551411879961),(1522,38388006967749042118336572),(1523,140754200436967),(1524,139104932995303),(1525,999917878961684551),(1526,9187528014428489039944),(1527,1153058409979502793),(1528,1153058409308414153),(1529,107598567364772951415431204),(1530,128657491853376),(1531,1139541012483776576),(1532,9445872497403911209004),(1533,224496517633718386492145986908729745885438107503951876),(1534,1724940786938282032),(1535,1157564209166270528),(1536,2576128492272046993798200480104454),(1537,9445872508950931800237),(1538,193520556695584),(1539,107606942186582415551791124),(1540,1153058409174196425),(1541,13208400238163696074790),(1542,3023177),(1543,83572883161112),(1544,14093884496544566927422),(1545,136904701649097),(1546,136904701567177),(1547,1052319159613538030652645515312),(1548,1884375),(1549,16779067607),(1550,9999548444),(1551,11678310503),(1552,1139514621116645404),(1554,13134536697925339783204),(1555,12581143384562575417380),(1556,76775645036654204836135110),(1557,139100904849436),(1558,2576128492272047016320048250077190),(1559,408364763334237644928849831261654726410261),(1560,41376623184034244842216458500226392084),(1561,1531270607986597908),(1562,136904567349449),(1563,14093884491596093177915),(1564,139103523086484),(1565,1212477),(1566,279807093454676733519435530269),(1567,14093884482798926413883),(1568,144294679154193265947890597661805279051782),(1569,38387564223370526038818852),(1570,32793836950263614883335763026935582667937665269820),(1571,1884183),(1572,1556629),(1573,1008892082800304153),(1574,1080995318115123374),(1575,13134568224772871004201),(1576,14093884482798926438459),(1577,32644723813294625893433412),(1578,1153060609606779037),(1579,202317723459632),(1580,542249776619250733435481800708),(1581,144296506903552030783294527347498240049158),(1582,1117010363855863927),(1583,8707854107422026203217),(1584,138542827675707),(1585,1062976521022054601),(1586,136347495243801),(1587,13577375657532494487600),(1588,1531277205727518740),(1589,1603343596932341796),(1590,8781690634857906225305),(1591,12986944727639021322271),(1592,14093884491596093202491),(1593,139100905013276),(1594,12986944728738533384224),(1595,12616794140),(1596,35738222026792),(1597,115457101795695838296940591),(1598,66498742336049359281422377),(1599,1139514619774337048),(1600,1540133),(1601,12986944727638283100177),(1602,1603340847750127651),(1603,94565583691817),(1604,1153061709118554207),(1605,319511),(1606,77380587521250845002809429),(1607,1053962173800874068),(1608,954846692007116841),(1609,136905372639433),(1610,14462814868371346866222),(1611,15237542077474378661910),(1612,2194621922925877764432064081780312815494373252957877616644),(1613,564532698138107373520033136656),(1614,1062976521022021796),(1615,12616990748),(1616,202317723697231),(1617,2150173129678439523142843855552528),(1618,186923151433795),(1619,193520556802127),(1620,14020088513050473832525),(1621,12101424440460527869977),(1622,1080967821934297116),(1623,1531274456948449348),(1624,95118292713536),(1625,4685981958111075426377),(1626,250093812170447533426222350340),(1627,1153061708514549982),(1628,886468435639804851462169215014),(1629,1603340848153272388),(1630,1711436583582261277),(1631,1603340297994346537),(1632,132506655170733),(1633,1715922041267961924),(1634,4612068861783069401113),(1635,1878069772278267964),(1636,16779067611),(1637,1531305792627163204),(1638,136904634474695),(1640,106390084321065884673318929),(1641,1417373),(1642,1589839396126556220),(1643,508950193501503496),(1644,1031427679834177564),(1645,136904567431369),(1646,37783433377461889225039913),(1647,37783433282889047305912380),(1648,562999986905186364),(1649,12987070831177568526368),(1650,309521886043794948981476851772),(1651,107606942218116410311876681),(1652,1139547610493493463),(1653,13134644785966536302633),(1654,37783433377478385120968764),(1655,14093884496544365551703),(1656,1607853794636169276),(1657,37783433323428589301243945),(1658,7261736540485657030424716431319110),(1659,12483272765),(1660,1715933587817988144),(1661,38388006967750141965467696),(1662,1022435876964696212),(1663,8032096675049588280127517135863814),(1664,108203214782563297026940963),(1665,1932088225506574404),(1666,1121528813467664583),(1667,128654404575399),(1668,1153061709118038183),(1669,10536615980),(1670,4295327772),(1671,8389107757),(1672,1343549),(1673,136904768659657),(1674,7859258841836089974932),(1675,9445872508951536042110),(1676,8412688192243150422164),(1677,2892105),(1678,140204713124056),(1679,1139547609755222205),(1680,1139547609755222164),(1681,16980410516),(1682,1711436583984922653),(1683,102264782463034),(1684,240189082819596848264240037894),(1685,1212453),(1686,1884313),(1687,9408979025753261588670),(1688,2941271),(1689,139104932995304),(1690,75264340179174478960689301),(1691,140204712935634),(1692,137454121836757),(1693,139104932995301),(1694,137454121885915),(1695,849262534061933683024857694249),(1696,37783433305408145155653652),(1697,1343509),(1698,139104932864213),(1699,1607835650211070020),(1700,32644723813301223768604740),(1701,5132066180989867623318502043418656),(1702,35666780080896418228256788),(1703,15237542090120171896902),(1704,13134568224771864559652),(1705,38387564200851428122222677),(1706,1416267480067549217976298903756539765817999366),(1707,2576145827663652890332513010057222),(1708,140754200207561),(1709,140204444491929),(1710,137454725947602),(1711,15237506057473788264470),(1712,309520676712106431784424095804),(1713,12617752729),(1714,2576170576490284032236265043787782),(1715,990910679707459780),(1716,1589814653826416708),(1717,292187098531859823111512309828),(1718,12618104422856248696902),(1719,1062977070778040389),(1720,309519165960682791220285775897),(1721,1144016571611725974),(1722,1253437),(1723,16979959961),(1724,5460799255151855288412),(1725,71335183677961896250147016),(1726,563016481123360860),(1727,1711489362825265212),(1728,118761685950662),(1729,1711436585461702716),(1730,21103644591356310488466182758950109190),(1731,125908376985753),(1732,115465033918153988346789950),(1733,1711436585126092892),(1734,9371959421970587009174),(1735,15680196381248863150088),(1736,309519165960660277070439751721),(1737,15532622436356573536329),(1738,15369347225),(1739,140204444623080),(1740,38387896287284599861002288),(1741,34156139261161302376448008),(1742,118780098020886115820675078),(1743,1013428677710069917),(1744,170159296240658023963203384199825284186116),(1745,314473646569853338256736239648),(1747,616564568016516616730908983448),(1748,14462814860124271362078),(1749,38388006967746293205008420),(1750,2555846082063747991168796903096350),(1751,1711436585058664493),(1752,1121517267924459668),(1753,136904768676053),(1754,17114063001),(1755,9445881521099398504607),(1756,11953940565911115702281),(1757,1085496718316462281),(1758,9335178533708785746077),(1759,1139543212379906244),(1760,13208400238163494576175),(1761,7140254967139149950700523096711237),(1762,118211795796121),(1763,12987016787982040137801),(1764,107606942218116409841975316),(1765,1711436585059000380),(1766,15385147566806989971476),(1767,777463219196379063835288641562),(1768,29319919527918515348176964),(1769,119311374540937),(1770,37783433305411991768399901),(1771,12544348967910376710164),(1772,14020088513049400090684),(1773,128106528039079),(1774,1085496718316322982),(1775,9335169497916993634367),(1776,14056950469402760618022),(1777,14130777986340447813677),(1779,95118762942612),(1780,2576158202832952989968498403049501),(1781,6051095073206873808981),(1782,13208440776058035019814),(1783,13134644792563942072356),(1784,140204713124072),(1785,534836342184368728903346888740),(1786,1157562008532287552),(1787,1157562001888510016),(1788,1157562001754292288),(1789,309519165776233375328737984532),(1790,954857686586523697),(1791,9482747944760381505580),(1792,1157562001888608320),(1793,9482747966750479745108),(1794,37783433251362199170162708),(1795,5756068766866727477272),(1796,14020097521898190544941),(1797,309521885637935054161132904508),(1798,9482747973347549511776),(1799,37783433251362199170162713),(1800,37782916742528135302717465),(1801,12550643865),(1802,116558769324076),(1803,38388006967750141495705648),(1805,14020646996240860422252),(1806,38388006967746293205024816),(1807,5756068751471416713240),(1808,29319919496391667547873300),(1809,14056981987452118515732),(1810,4686036006804967432240),(1811,14020097521898995810349),(1812,37783433377474536360345636),(1813,140200283291799),(1814,1153061709117513823),(1815,309514329408777539721235734548),(1816,2924887),(1817,633902378470248625024712556756),(1818,279804977834523939713377796104),(1819,1544803399852982332),(1820,13172096768850221047916),(1821,14093884498194169970782),(1822,1360031),(1823,37783433260371047692345364),(1824,12986944727637813633041),(1825,14899929286),(1826,1144019321196232859),(1827,129207918723269),(1828,12581165902560712269860),(1829,14056991003448674074683),(1830,102762421346442267177754649),(1831,30528955996469640005132313),(1832,4685981958111478079561),(1833,628946084066479765022702108870),(1834,15495837041198019100731),(1835,9445872513899741094076),(1836,12544240880419607224340),(1837,124825944802264447441248278),(1838,1144042962843959422),(1839,13171538285659498971196),(1840,12101573072442572193860),(1841,8449581680390569533588),(1842,9372067513860141072496),(1843,314473646569853337156889067552),(1844,1117021365079736440),(1846,1157562000948854848),(1847,2576175541550174855654607950430237),(1848,14020088505352818630716),(1849,309521885785499995703800725549),(1850,28253823094),(1851,309521885785355860172880551948),(1852,12544348973407935168532),(1853,107606942218116409842016276),(1854,37783433413511580186583125),(1855,34155881083312061513310249),(1856,1531339877957410836),(1857,76775645018635407139078184),(1858,12101501001654193168401),(1859,9482743415871583944800),(1860,1157562001888378944),(1861,1157562001888378887),(1862,1711436585864364092),(1863,1153060609606656188),(1864,1148557009912176828),(1865,136903761911961),(1866,13134644792563807584292),(1867,76775645018635406198628416),(1868,15348263093557152038974),(1869,14093884498192760496190),(1870,1080987062314213425),(1871,309521886228262392466546065456),(1872,9298276037813899034733),(1873,1603372184301772898),(1874,38388006967746293205008432),(1875,15385255662544969498709),(1876,107599010140682712871411717),(1877,136904298930375),(1878,136904768659655),(1879,14429659175),(1880,136353333911593),(1881,23958855798),(1883,1071978770997928062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25040588deb1289 0x21a4147809f0476 0x1d9411882410576 0x222c0a28b77104e) (w 0xccc195828502fa 0xac47f82170662 0xf44a6805104ca 0x29ac23e435b8c86)) (q (w 0x33741bb892b0a86 0x99447f835b1192 0xf44a6802b00a2 0x4c45eb435b8c86) (w 0x18bc15d82851b0e 0x56c43487651192 0x33ec12088350af6 0xab42d98295186e))) (q (q (w 0xd6c4a486b712c2 0x85c3b8805700aa 0x2544028826511fe 0x253432f802b06ca) (w 0x28b202ac8e5007a 0x28ac02bc231074e 0x16cc75b415b813e 0x19a441187290bce)) (q (w 0x21a40ad894108a6 0x222c464857b0482 0x253402a827f04fa 0xda4195836b007a) (w 0x85c3b883310666 0x2544028826511fe 0x30da01ec02b06ca 0x51414a80559052)))) (q (q (q (w 0x222c4a4896111ca 0xa2435e86af0502 0xd944a8803d12ba 0x23fc10b805104ca) (w 0xac19883330656 0x3e2015ceb10ee2 0x74c12f403d81ea 0x3d673a882e80a3)) (q (w 0xac47f40f9987e 0x74e21b8b6c8057 0x358a195c57b0cc5 0xac4554331850a) (w 0xcce17483d28057 0xd6e109857b19f5 0x6000872d02f5 0x39f20bdc573173d))) (q (q (w 0xdf464143658ae6 0xda61748e6086cf 0x18d21b5c7310691 0xb1c1d9447d8d7a) (w 0x1d9e3b387908e5b 0xcf6257833d0965 0x1dc63018577189d 0x229a1f1c3e30479)) (q (w 0x14d445948458a7a 0x222e2b98cec90d3 0x2a12455c9c109d5 0x23263028601088e) (w 0x279202cc02b00b1 0xac4dc48e58056 0x24ae0158a7891ff 0x2e8a10ec02b0439))))) (q (q (q (q (w 0xac53d49418056 0xcde0158336928b 0xea20b0c02b02c1 0x1f0424a402b8056) (w 0x233431488d28753 0x2526314897291a7 0x253645a8629115d 0xf0428384e1066d)) (q (w 0x223c314889492a3 0x257621b83ce92ab 0x258648186291211 0xcda4dcc46f17e9) (w 0x18a44b149e58caa 0x2a5253cc969145b 0x1abc4b74a7b8aca 0x1adc4c44ac792e2))) (q (q (w 0x2bcc4d44b6d8d5e 0x18a44bf4af396da 0x604147823696db 0x26725d1c0a3172f) (w 0xb144ae4b6d96da 0x2ece28f86a692bb 0x62a53dc43714f5 0x173402c4bd79a12)) (q (w 0x313e35887849847 0x2dfa641c6590c39 0x167c54a4ccf8a76 0xb7c19b4d8788de) (w 0x36961c084ac85bf 0x19fa6f2c2c5153d 0x118419b4e1988c6 0xb7c2854e6b88e2)))) (q (q (q (w 0x167c19b4eb18cae 0x8fa75bc58d1d6b 0x11bc19b4eb9854e 0x3af632a87b69d77) (w 0x21ca75fc58d0a19 0x25da760c87b0c4a 0x2db65b686250c4e 0x240a761ccc31761)) (q (w 0x21b2762c9110c4e 0x3092763c87b0c4e 0x18144d74c258c06 0x3b2610b87ce935f) (w 0x16267cccf90cc5 0x2b402c4ecb8052 0x250411c823b0312 0x21b431488729d9b))) (q (q (w 0x57e027815e9d9f 0xb7a5b3c08716cd 0x1d42fb4ed18cae 0x87c0aa839080eb) (w 0x37436781a8843f 0x181c128824f01be 0x193469741a98c02 0x17de3008dd88723)) (q (w 0x34be4678591066d 0x376635a86b71309 0xc0a388c3f50e21 0x161c7344ed38ef6) (w 0x189c4be4ed58b2a 0x189c4b94ed79352 0x189c4bc4ed99316 0x19640744edb9346)))))) (q (q (q (q (q (w 0x195c24f86ac81d3 0x3b762bd8b4e893f 0x2f1a5dbc655176d 0x8d43554edf810e) (w 0x174c15486ac9dc3 0xc1434b80249dc7 0x317662e89a6804b 0x240c772c241115d)) (q (w 0x2274313888e9dcf 0x24f4313892e9dd3 0x25c431389629dd7 0x11ce05084729ddb) (w 0x1b126aec64f1ab9 0x3bbe31b86350a72 0x33c778c1551255 0x394e29a8e52819f))) (q (q (w 0x20cc4dd877f0139 0x1a3a04ec39b105a 0x162779c7f30b7a 0x46c4564ef580b6) (w 0x39fc4834ef7915e 0x2fa4460890b1ca6 0x23ec08d890f0516 0x240c45189051202)) (q (w 0x38fa145c2651222 0x39fc4c94ef98c7a 0x46c45d88d91342 0x259c6438d549df7) (w 0x211c456896f12d6 0x3bf677d893f122e 0x3bf4496811b1275 0x25f433589749dfb)))) (q (q (q (w 0x2464457892f12c6 0x3bf477fc8491286 0x268a77ec649052a 0x25c44ca88db1cfe) (w 0x3bf677e88bd127a 0x261474e82951aa9 0x212c49889811312 0x262c4b989471236)) (q (w 0xb277ece531dfa 0x3445dd8f01809a 0x137c29480ab0476 0x38244b34f038c66) (w 0x1dfc567896f1196 0x3144416883313a6 0x3bfe3248eff090e 0x5fa782c7d709e5))) (q (q (w 0x3c77e85391e06 0x33c132828b0462 0x26c144827f050a 0x3a4c20883ff1ac6) (w 0x5146f4428b8812 0x46c13e889b001e 0x37a613284871df6 0x25f44ba863d0cd5)) (q (w 0x250c48c88af1df7 0x9946918de91092 0x394c1ff8093045e 0x37a62088e930812) (w 0x232c77ec27d14c5 0x31442f5800f0aee 0x1f0c3e48a090e52 0x85c1bb814515fa))))) (q (q (q (q (w 0x25ac4b3888d090e 0xffc6f48963115a 0x104474984091ca6 0x352c5d8893a9bd3) (w 0x1f1411789d304ca 0x85c71084af010e 0x121c1cd81450892 0x24b44538887126e)) (q (w 0x10441ff8de9125e 0x28943e94de98812 0xe6c0a284490596 0x25c444e89951346) (w 0xffc6f4897f127a 0x104474984091ca6 0x73c07983b69bd3 0x1d943a489d70576))) (q (q (w 0x15dc5f987db0fb2 0xa1c00788cf052a 0x3ce13282cb0502 0x262431e84531509) (w 0x8c4117816d01e6 0x261474e839b0126 0x24c44b288911302 0xffc6f4898b12e6)) (q (w 0x3a4c2048e530516 0xddc6e84de98822 0x121c1cd84490596 0x23ec44189071216) (w 0x244448189051202 0x10441ff8e531bd2 0x37a614584091d26 0x20d40a2820b1645)))) (q (q (q (w 0x1a5445d889b11b2 0x3a6274ec4870236 0x25f4224863d1486 0x39ba74cce9d111e) (w 0x22344b78e6f8c7a 0x9941478e9912c6 0x24c055822f0476 0x16b42f78a9f058a)) (q (w 0x2fa426f8cc10a52 0x12ba74cc5390c66 0x51422482cb144a 0x46c44d893b1326) (w 0x24ba512c4870736 0x250c48c88af1df6 0x8bc1328a251092 0x289620883ff0126))) (q (q (w 0x3a7622682771451 0x121c77dc1450c7a 0x258c446896f1e07 0x10241ff8e99144a) (w 0x8ea512ce9317d2 0x290c055875f155a 0x17bc1058a9f058a 0x137c660852911b6)) (q (w 0x2fa44d485390c66 0x236c13e822c9d33 0x27042778ceb02da 0x182432187a3001e) (w 0x2654165866b0766 0x51422482771d32 0x25c444e89a90736 0x257c45e897f127a))))))) (q (q (q (q (q (q (w 0xffc5128857124e 0x2fa42048e930822 0x2a7c2f78528944b 0xb14165898109be) (w 0x199441087a10766 0xe6c31e845304ee 0x24c44b288911312 0xffc512898b12e6)) (q (w 0x2fa42048e930822 0x8ea512c5390c66 0x994147822f019a 0x18f408d809d0d26) (w 0x220c48784870892 0x240c482890111f6 0x37a45f48a251222 0xffc20884090516))) (q (q (w 0x60400c819a813b 0x8f4068828b8e76 0x111c33280ab104e 0x23cc0b689a50c92) (w 0x384c11882650512 0x261c067809b1ac6 0x2ff2512c99f042e 0x23cc46b8c510af6)) (q (w 0xddc709897b050a 0x25b449c83f51676 0x267c10b8a2514b6 0x289658a89a5130e) (w 0x2ff67098f010559 0x8f411d80d10312 0x33c04d84130162 0x26c61d4de9875e)))) (q (q (q (w 0x2964722823a9d33 0x14cc29681890156 0x274c704899109be 0x23cc46b8c51105a) (w 0x384c4bd82f3050a 0x37a44b683f51676 0x26c4868987134e 0x296a6f4cb15134a)) (q (w 0x3a646f48a550236 0x261c58a89a5144a 0x27445c89a7121a 0x18f413b866a944b) (w 0x49401680d09bd3 0x82c5644f01809a 0x269446b863d0cca 0x3c04156828104fa))) (q (q (w 0xa3c049822f04ca 0x2c411e823b0312 0x22e41d784490826 0x261c4868145134e) (w 0x82c4148c509593 0xa1c14088d711e6 0x37526efc2651bbe 0x121c6ef89a50c7a)) (q (w 0x27c117897b04ca 0x22e4564896d07ea 0x289444c8145134e 0x2b2604e8987121a) (w 0x24c74d8a771349 0x28c479823b051e 0x2bac5048acf18a2 0x3c1e22484af0f86))))) (q (q (q (q (w 0x2b2452a8a5b090e 0x269c5128899028a 0x27604e8987121a 0x12ba512c2e11b7d) (w 0x2ef45844ac98276 0x3c261658a6f1376 0x3bca785ca0918a1 0x3bce21d844b0af6)) (q (w 0x11bc1de8d5d066d 0xd4c51243bd88be 0x3c362438d6c944b 0x3c3e09a81410dad) (w 0x1f4a788c8090c59 0x2ff40684f13945e 0x33c055809b0476 0xcda78ac9cf0312))) (q (q (w 0x155c1d68c29172a 0x137c54f80850a52 0xc54189812702fe 0x8ec06882ad061a) (w 0x384c14280ab0312 0x26c78a8d630462 0x298a093c9cf019e 0x24c780430d8502)) (q (w 0xc4e11d830d055a 0x90c45d8b7510f9 0x274c049822f04ca 0x99411543159016) (w 0x2c41898314972b 0x90c45843158c5a 0x49c04e83151853 0x2c411e818907fa)))) (q (q (q (w 0x228218ac09d135a 0xc3412188af18a2 0x27278ac8091412 0x3a6c4574f178486) (w 0x8ec1478f171176 0xc5478a88091412 0x3a7218ac0ab013a 0xc543164e9d828a)) (q (w 0x30a404e89ad013a 0x6241894315813a 0xc4e05883fd047a 0xa3c1868c3f11b9) (w 0x240c0558f158476 0xc5448289110626 0x35d45d843139412 0x274c189890f089a))) (q (q (w 0x49c44188091016 0x18b418a89051222 0x7d40c5409d813a 0xc4e11f825d024f) (w 0x225418ac2e9110d 0x44c031814c9e2f 0x5363f984af095a 0x3c6612e81270471)) (q (w 0x3c6e4bd840912c5 0x3c7644c84091119 0xcda69fc2cb1a7d 0x294278fc58908c6) (w 0x3a6444c4f218162 0x5146ea4f2384ee 0xb2c6a384ee9bab 0xf40a64f2589aa)))))) (q (q (q (q (q (w 0x274696403d895e 0x16ec2dc8c00813b 0x2e5c28b4f278d22 0xf4c305860f0d26) (w 0x26925cbcaeb1392 0x3ca658a8e990236 0x61a5cbca09172d 0xab2795c6cd0e5e)) (q (w 0x16fa0afc12502be 0x20743324f2d8fda 0x34c035892a9e5f 0x3cc6058806b81aa) (w 0x8b2799c5111a59 0x13546754f358502 0x377c0a288989e6f 0x2ac0694ddf962a))) (q (q (w 0x82c15d81311e73 0x3cf616e8a8a9e77 0x236279fc05b1781 0x27a44564f4184fa) (w 0x5146d184370892 0x228443e8649052a 0x22bc2438a77162a 0x111c5514f439e62)) (q (w 0x22bc24388ad1dee 0x10dc4f44aa38c7a 0x314441689d31762 0x375443e827f1142) (w 0x18f4551822f04ca 0x22bc2438f431176 0x2a8e04e82431e62 0x2a8a6eac5ad0d29)))) (q (q (q (w 0x3cc44bd4aa38126 0x3cc277bc09b1e52 0x5147834f298126 0x121c4b68ef71132) (w 0x17d277bcf2912f6 0x26441b6899f0a66 0x12c42d685650af6 0x28bc71d8669151a)) (q (w 0x1d7c3b18a0913a6 0x285415d44b18eba 0x113410584b11e0f 0x9f444c88d7028a) (w 0x269413284871c26 0x25ec04f822f1bbe 0x2dd444c44b19e52 0x274c79d88d7050a))) (q (q (w 0x30fc41a882d0eca 0x269425888f3052a 0x8bc1328ddf0d86 0x3ca44bd8ef7013e) (w 0x27455189991172 0x28c78a44b19e66 0x121c5758a0907aa 0xf2361c39b1e22)) (q (w 0x204c50489bb145e 0x46c31688091016 0x1b0c487863d088e 0x210447e80b90736) (w 0x117c4dc403d890e 0xe9c6ae83c90d87 0x26e601e8901013e 0x5345548daf1de5))))) (q (q (q (q (w 0x204c50489d3145e 0x53631e88091016 0x220c0a682851181 0x2e1c40589d316ea) (w 0x8bc13289b9121e 0x121c01e8901013e 0x24244868f291206 0x12c447e88f91082)) (q (w 0xf6799809d0172 0x261a0a6cef101a5 0x12c645889050486 0x394446a403d807a) (w 0xaa4dcc8cd118a 0x354c4494aa38162 0x377e3628634987f 0x3a7a778c2171c49))) (q (q (w 0x39444434e9f842e 0x2b5a779c895112e 0x27245048bdd165e 0xba45b04ef78b66) (w 0x2a8c4814b61969a 0x2e5a74bc2f51d2e 0x20a20dacaeb036a 0x31c410b814504d2)) (q (w 0xa544bb8979111e 0x223478b8f0c9053 0x3c561bb892c972f 0x51450784b31c06) (w 0x20cc3bf8a2f172e 0x3a0c41484871566 0xa5432482f51546 0x3d0e0498d229e77)))) (q (q (q (w 0x2c5432f8f3b11e2 0xc3400786350d76 0x35a79dc03d013a 0x2a8c11d830f02be) (w 0x22ba0afc6370162 0x30fc44b48299052 0x380a61fc88d112a 0xaec50788ad042e)) (q (w 0x28bc61f814504d2 0x2acc41a88330eca 0x150c0af8829090e 0x192414a8f3b0a7a) (w 0x197c31b830d001e 0x27431a86bb162a 0x34844f44829807a 0xe6c6e84c3f813e))) (q (q (w 0x241c48182cb090e 0x3a5c1bb88f11e52 0x354c4814dd191f6 0x150c0af8909120e) (w 0x24042248dd10a7a 0xc344148df91106 0x197c58a86bb187e 0xf404e86350c6e)) (q (w 0x3bfc051814c82bf 0x384c1328285001e 0x223a0a6c09b1ac6 0x212448c89751bd2) (w 0x24bc4b188af1286 0x34fc5cb482992fa 0x225444988871e2e 0x1f1a5cbc87d111a)))))))) (q (q (q (q (q (q (q (w 0x24ec2248a0f1b26 0x3bec4b7899b1326 0x5344148487172e 0x37ac0b68df2829b) (w 0x241c47d89030c7a 0x5346fc89011212 0xe9c68c414d8c6a 0x28c0c08b609053)) (q (w 0x20a25b0c23b0472 0x2a8c0a68b97813e 0x176c29f854505ea 0x18d40af8eef0d8a) (w 0x53601e809d0c6e 0x2f020afc4e10ac5 0xf4c503851309b6 0x2a8c4b9839b05d2))) (q (q (w 0x212c48d893105ea 0x1bda48dc9830b66 0x26043c88bdd030a 0x246c17c854306fe) (w 0x17a40a08135067e 0x1dfc39287290576 0x20d441988310eca 0x260c2d98c711b32)) (q (w 0x192410b884b128e 0x332a37bc269052a 0x3cc3ec822f13ae 0x224410b817517e6) (w 0x233a079c2cb162a 0x25cc1cd80f31aee 0x14f479489811262 0xc3447586f711e2)))) (q (q (q (w 0x2c5461f889112ca 0x197c31a86371c1a 0x2414458803d013a 0x358c44840f3829a) (w 0x38fa37bc26504ee 0x25923c8cdf31362 0xcc44488791172e 0x13545b888cf0dee)) (q (w 0x14fc551898112e6 0x377c4c1893105ea 0x18f431b8eef16de 0x22c448280f31312) (w 0xf604e803d029a 0x3ce31681b51011 0x24b20a6c9ff0c59 0x3ca37bc3d905d2))) (q (q (w 0x2b3c37b40f385d2 0x24c05580d48def 0x23ae38288108f23 0x246e055892b01a5) (w 0x3cc41f380871d01 0xf458649838162 0x1f4c732863693ff 0x2bac69f87c3132a)) (q (w 0x1e42586c2e9173a 0x37cc4ca4b97813a 0x5b44bf893d0a7e 0x8c47988b6f1bbe) (w 0x18dc4ce809b162a 0xc3e18782f497bb 0xab429f830d1bbd 0xb4082804d132a))))) (q (q (q (q (w 0x8f4043818103f6 0x2c34051823b01a6 0x2dac45e899d127a 0x22742248911028a) (w 0xc3c551897f17ba 0x2744ff8b970c6e 0x41601e898b12e2 0x32c1da8ab70475)) (q (w 0x85c1348d23010e 0x150c18689a311ee 0xe6c0828b6f0a8a 0x11241878aa312fe) (w 0x18dc5ee889d028a 0x262c488897113fe 0x2e5c01e88bd013a 0xb2c2248b288197))) (q (q (w 0x24f444e839b06ee 0x14f458a897f1346 0x18dc7778f290a72 0x6406588f1132a) (w 0x27fc4c5809d172e 0x62a065c03d12e2 0x2dbc41441058362 0x269c4e8815b187e)) (q (w 0x27445e809f0486 0xf6065803d1222 0x2a0a04ec0a3192d 0xb2c46240cb8596) (w 0xb4c27741b191a2 0x1e8c30488aa85a7 0x26760b684ee9157 0x2f024ffc063029d)))) (q (q (q (w 0x1c240474a8385a2 0x5c40bb808f8da6 0x5c64dd8f091612 0x29da369c13b1019) (w 0x1924710800f010e 0x14dc26f8a9c8e13 0x58629f8160901b 0xb4a54ec45f1d75)) (q (w 0x2fac28b42d382ee 0x58635d8160956f 0x368c41682b7198d 0x382a15bc63d1716) (w 0xade31e82b7055e 0x29aa584c09b01a5 0x1aec51c4b0d8a7a 0x2dae3ce83b29653))) (q (q (w 0x2e5e6ab8d650d21 0x23d616588f50605 0x5146d1860b0e11 0x117c16f47098892) (w 0x236413588be97bb 0x31c62a18ac497d7 0x32e264bc81b0cc9 0x4b42514cb985d2)) (q (w 0xb7417a89ed07d2 0x32e2251cdb10796 0x20cc418877f0e4a 0x332e2b28b16998f) (w 0x2fca691c589066d 0x2b062bb82131582 0x354e1b183610d29 0x1f4c518ca310575)))))) (q (q (q (q (q (w 0x2b226e8c2131acb 0xddc4034ac98916 0x21c11548078aee 0x1e846a883b29bbf) (w 0x37a64108d518faa 0x223a6f5c2e31acd 0x138475f4df39de6 0x348e2cc8d229c07)) (q (w 0x16cc4e48a0915d9 0x382e0b684f295db 0x9dc61d809b1139 0x379e04d8de69c1b) (w 0x1422732c5751969 0x3c7c33e450989c2 0x36f635d8dbd0cfe 0x12d2740c48b1aad))) (q (q (w 0x36fa222c44506ea 0x3f2512c785144a 0x3a0434940fd8386 0x79c28a41c38d22) (w 0x30043cb8da49d03 0x3ac19b4da58e02 0x19f474781d10b22 0x1e453b40eb8ca6)) (q (w 0xa5400781d18476 0x82c42e4e97851e 0x11d42cc86829d7f 0xa2435d8dbd1556) (w 0x2aae121885a8d07 0x2fa44394dbd807a 0x39041b788751e4e 0xfec25a886506ee)))) (q (q (q (w 0x21b43848a09145e 0xaec6a5875d0ec6 0x514224820b1a42 0x57442c885d18fa) (w 0x8bc1328289050e 0x21bc41b88630cbe 0x29dc00786491d2e 0x19b463e4ef390b6)) (q (w 0x1484501861d0c66 0x7ec1f6818b0a4a 0x121c11d823d10da 0x1c2403c807d08fe) (w 0x197c04b815d10b2 0x21dc7798e9710de 0x21d2336c03d1b7a 0x1f4c162836d171e))) (q (q (w 0x2c625c7c3bb096a 0x216a6dec079149e 0x1e32336c03d0cda 0x13c448e47558eaa) (w 0x22e2278c2c3057a 0x3bfe1228efb8482 0x26ec5ad4f178cda 0x122c5648da30f8a)) (q (w 0x3cee1208c769e3f 0x294477385251c85 0x1e411e807d1406 0xddc7274f45845e) (w 0x305445988a71e8f 0x227c0c58ee702fa 0x3d245f488b69e93 0x4c0644f498316))))) (q (q (q (q (w 0xcc15e81c30dd2 0x40c1dd8445006e 0x26ec38a8a2f03ba 0x1d843b18a090e3e) (w 0x374415d875d0ebe 0x5242248f1f0426 0x22da374c2690c92 0x6e4374817f02c2)) (q (w 0x121c7a2800f1e92 0x1c2423f83610906 0x8ec11e828f03f6 0x8b40438f3b00f2) (w 0x19b478b8241045e 0x2140fd8e4482c3 0x1c7e120887c8e2b 0x309c58947618512))) (q (q (w 0x28d445a88a71166 0x22dc33b8be917de 0xa0432f810d1dce 0x90444f86e90112) (w 0x368c1b08483090e 0xa543b080890892 0x57478b800f0c92 0x58414482870502)) (q (w 0x586336803d0292 0x584613c2411161 0x37a433041618cda 0x2a9c330466d8596) (w 0x37a655588769ba3 0x3c5e77f8e45807a 0x9dc42c80971875 0x3cee13f8b349e3f)))) (q (q (q (w 0x16b42b28dd10d21 0x374631e85fd0bfe 0x22ba7a2c3fb16dd 0x3d144534f4997a6) (w 0x9fc43e4f4b915e 0x21c044822f1e9b 0x3d3e7a580c50192 0x1b943d08a2f096a)) (q (w 0x28c4138821104a 0xabc11d88f30cca 0x18ac342828f052a 0x30c0a484470c7a) (w 0x307461d4f518482 0x4c3384c1d84ee 0x1f8c113864a8027 0x224045800f1076))) (q (q (w 0xdbc00980c91e9e 0x7840328f4b018a 0x1a4415d8ca5096a 0x1d9437287a1145e) (w 0x2084412874f1412 0x3074332881b104e 0xd8424584831ea2 0x9040a480c3056e)) (q (w 0x1a141d78f1702c2 0x285a325c4470c7a 0x694367467184fa 0x15c40e781cb006e) (w 0x30b442c867110ba 0xd2447984b51e76 0xac414a82b3052e 0x390441387490c56))))))) (q (q (q (q (q (q (w 0x111c3328825145e 0x20dc433866b10e2 0x1b96431863d1e3e 0x514616cf3b10b1) (w 0x19c442e820b0576 0x14fc2cb85f89e9f 0x82c43a836d10ba 0xaec3e984b50402)) (q (w 0xeac38a823a9ea7 0x25c38ac0b51632 0x3d4c0a288591eab 0x1b9434885ad1e9e) (w 0x20dc342866b10e2 0x46c436886710c6 0x209c3b2881b1412 0x20945178865056e))) (q (q (w 0x111c31e8f1f0cca 0x46c4368f4510b6 0x58401e864b1e3e 0x192e34283af1e2e) (w 0x21e4372c2411175 0xebc0b0864b1e2f 0xaea0b0c685007a 0x1c6c0df86fd052e)) (q (w 0x5143f480e50206 0x9f413f885d10b2 0x92c118822d010e 0x1d94433883702da) (w 0x28bc56488270e46 0x111c78f8bb1104a 0x7942a985bc837f 0xb1c56681c31e4e)))) (q (q (q (w 0x1d3c5ae83bb0c26 0x28bc72088210f42 0xa543488483104a 0x2ec440d8a090c7a) (w 0x6fc0078d43088e 0x219472082b70906 0x21b44128f45145e 0x218c78f811b1762)) (q (w 0x5b4342803d106e 0x6fe223865f02c2 0x4c7a580c50191 0x12d434881e100ca) (w 0x1f1441687a10576 0x2a1c410875f0e26 0x8c460e80871762 0xadc1b0848b1ea2))) (q (q (w 0x6fc0a482410186 0x197c0b0816d0d0a 0x3912032c4470c7a 0x19477f80650d0a) (w 0x31604b889880cb 0x6fe11682811e2d 0x70e14a800f02da 0x786120824310ed)) (q (w 0xade43c82451349 0xade15b8f351a4d 0xf40e1829502da 0x70e03281610d0a) (w 0x5b4342803d037d 0x21920dfc06502c2 0x30244dd8a2f171e 0x19e4436875f0ec6))))) (q (q (q (q (w 0x21c46a582bb0cee 0x5d40a2844918fa 0xa2442e885902ba 0x8b40438a9704ca) (w 0x9040cc88791de6 0x5b4342803d075e 0x6fc0e1806502c2 0x1a1401e885a8b7b)) (q (w 0xdbc793464b8b7a 0x364c727882f06f2 0x28d445a88a71166 0x22dc33b8be917de) (w 0x1924452810d1dce 0x1c242438449001e 0x227c37483af0ec2 0xd841188087152e))) (q (q (w 0x1d843848483001e 0xa240ae883b045a 0xf4325822d1176 0x1940b0816d0d0a) (w 0x1962de81bf0386 0x7820b0ca4715f9 0x6fe342803d00ca 0x70e342803d10b6)) (q (w 0x6fc2dec2451171 0x8ea032c0650386 0x151418e41bf8f96 0x90443741c387f6) (w 0xc763428065007a 0x274c56681bd0cc5 0x22c20dec63d0ea2 0x6fa032c065063a)))) (q (q (q (w 0x9f442e431d851e 0xc7450a864b90be 0xa047a046e9852a 0x21d42bd8be48e13) (w 0xfdc47888ef10e6 0x6ba3a8cef910da 0x16040e58cbf190a 0x9243a8887102ea)) (q (w 0xd2437c874b0e7a 0x8c404381030066 0xa6414b82950c56 0x20dc15782b10566) (w 0x39214bc45310ce 0xa5c6f44425884a 0x209c3a4872300ca 0x114c33288210faa))) (q (q (w 0x1ba418e827f10b2 0xabc31e829510be 0xf5c17e819a852f 0x21b4432839b0766) (w 0x1940bf80b519b6 0x1cec40d8aeb0372 0x199441087a1104e 0x28c0b6863d08a6)) (q (w 0x60442d828f0476 0x2164158828f0472 0x217c374831d04fe 0x37a414b82af052a) (w 0x3d3445040b5942a 0x5d42bb8c42852f 0x2e746988518863b 0x74443c46e985d2)))))) (q (q (q (q (q (w 0xa541478a1310be 0x15ec25540b5816a 0x1d2e2d986e883a3 0xcfc1bd84db147d) (w 0x32cc2f485e70a26 0x21c219fc2e90b66 0x28d4432886d169a 0x21d4360863916a6)) (q (w 0x1d464e48a091822 0x21d443886c11469 0x334c42e857b1e6e 0x1994331845310b2) (w 0x6043a887d11036 0x15ec42e47518c7a 0x38744388be50ce2 0x2e723b0cf1f042e))) (q (q (w 0x21c41748a159a7e 0x2d4c51a886510da 0x2162564c6c10c72 0x274c65e885d19a6) (w 0x33ec416885f0af6 0x85c60885b30ec2 0x8f40518ac910ea 0x18f405a80650ea2)) (q (w 0x1cb45e047519e3e 0x1b045f3472d8736 0x355472988708ec3 0x20dc342886d05e6) (w 0x21d4432886710c6 0x8c40438ac2971f 0x2c5c089816d172e 0x1d943d087d50576)))) (q (q (q (w 0x206c41388211412 0x2aa41bd83710b6e 0x15cc16582ef1c2e 0x2e3c1fb88f110e2) (w 0x21943b08875042e 0x3c7c3a888731826 0x2d403283af0c7a 0x1d464338863106e)) (q (w 0x60437480a3149d 0xcfa374c5b30a22 0x2e740c287af0e4a 0x27e405184910e96) (w 0x2bb43fa86e9047a 0x218c41b82170b66 0xba41cd885b10ce 0x21b423e840b10ca))) (q (q (w 0x1ba603286bd16a6 0x1ba443a8c471591 0x1ba6032885b0a22 0x27e6501807d14ed) (w 0x21c2bb81751491 0xb2c54b823110ba 0x66c17f85ea9407 0x2bac39d87f9173a)) (q (w 0x2fcc3e887db0faa 0x8bc143885d0aee 0x29260b680a300f2 0x13bc246801d1cc9) (w 0x2704349819b09e6 0x1e9c3d18a090e76 0x43421b83b30f3a 0x292411d82ad024a))))) (q (q (q (q (w 0x14744fc885f0c92 0x20dc1d781810312 0x18cc342886710c6 0x21c4501816d0596) (w 0xe6c5f488751466 0x219435e8b5310da 0x216c43c847d0816 0x8f403c8c389493)) (q (w 0x21c410b8a031492 0x21cc5f48a3310ea 0x21b4432839b0dd2 0x1af423e8b530816) (w 0x19442d875110f2 0x10fc33246e9816a 0x280e0b68dde8ea3 0x2f92374c6e91bd1))) (q (q (w 0x29267128573056a 0x8bc3cd827d001d 0xecc5e382d1010e 0x199441087a11036) (w 0x21441cd848d08a6 0x1f541698b8b12a6 0x282434885b91042 0x9dc22986651036)) (q (w 0x2dc446a8331112e 0x2bfc3608a4909aa 0x2ada169c63d00ca 0x293e57a80b10302) (w 0x2e2c23f82d312f2 0x199440d89c91412 0xcc444b827708a6 0x292445b8b7111aa)))) (q (q (q (w 0x151c17c84d50c7a 0x144457f86c109ce 0xb4e032840f0c6e 0x15d41bf86470ee9) (w 0x17a46338c110282 0x1fd441782bb0bce 0x1f9c4e487e10eca 0x50459547758b66)) (q (w 0x1ca415d85e9026a 0x4d641a88310eca 0x3c5e082a31de9 0x15d409a8c370d2a) (w 0x8e471e8c430ace 0x2f7c0c0818f030a 0x4d610b85b30eea 0x2f7c2b3ceaf12f9))) (q (q (w 0x298c1328775026a 0xc7446c83311136 0x256c4d088bb042e 0xbe41698855124a) (w 0x144425384e70a8e 0x18dc57f86c108fa 0xcca09ac065081e 0xcc446642d38736)) (q (w 0x19c41564575911e 0x26c11d887f03f6 0x3cc457a80b10936 0x2f3c23f82d30aea) (w 0xaec21b84530262 0x19420786850cca 0x274c41a87650c7a 0x126e419877f105a))))))))) (q (q (q (q (q (q (q (q (w 0x99413b8cd91a21 0x17a42bd836d0936 0x20c439485b31b32 0x1e3224dc63d1822) (w 0x22a4124843f0e9a 0x85c3328d83114a 0x151a124cca9056a 0x18dc28882f90936)) (q (w 0x19457f86c1081e 0xafc1618512856b 0x10fc0318ca28937 0x224a3a6c6650576) (w 0x9dc6888d6319b2 0xad424d874d04ca 0x315c2f485690af6 0x1ca465482491b32))) (q (q (w 0x20c43b289d30e4a 0x16cc6088835105a 0x4d4032862b094e 0x92631e80b50dd2) (w 0x34c44b80871c7d 0xba45ce80a31612 0x564051892a856b 0x25e417482b5173a)) (q (w 0x28245c5847f178a 0x2bfc360840f15d6 0x2ac58442b58c7a 0x103c3bac1570e9b) (w 0x114c15a8c968fc3 0xbd43f0889704ee 0x9244c78cdb126e 0x2bfc36085110c7a)))) (q (q (q (w 0x2d4374813500ca 0x1244503833e8493 0xad610b82e905a6 0xe6428c82fb076d) (w 0x2bd450880870302 0x17a415a897d1e62 0x26ec3bf87250e52 0x304441688331062)) (q (w 0x11f44ad892510aa 0x85c2d98065081e 0xf5c38580a6856b 0x1f941b8877f0f1e) (w 0xba4248851313e6 0x103c23f8bc512fa 0x16cc4ad892500ca 0x191c322860b0c12))) (q (q (w 0xb4c2b38514867f 0x20cc418877f0e4a 0xad4304833f0d2a 0x85c66d893b05ea) (w 0x268445d89930b66 0x144405a81350492 0x103c57f86c108fa 0x226209ac0650dd2)) (q (w 0x21f2124c8d70662 0x924121889f0662 0xcfe13b89e6856b 0xad42b3c2751c4d) (w 0x18f4608882d13a6 0x304441689d3067e 0xfe45e246958c7a 0x63c5a6897b0fcf))))) (q (q (q (q (w 0x264426a82cb09de 0x2e2c316847f1172 0x272450487d51402 0xbe417a881b1042) (w 0x90c4c8482f8a22 0x2e2440f49e79166 0x235c0ab809b050a 0x29bc4ce481f9132)) (q (w 0x227c43e880b1bce 0x281e16582430c5a 0x226440f8e991afd 0x20bc19f8e09140e) (w 0x135431e806505f2 0x18b445c482f93ce 0x2f145e0897a940f 0x145c15d82e70282))) (q (q (w 0x13b4168818f0332 0x248c23f84d509d6 0x8520ccc24310a6 0x15fc5e041418282) (w 0x248c13b81990282 0x22620ccc24310a6 0x25ec0cc82158eea 0x90c49c840d149e)) (q (w 0x16ec23f85b9140e 0x1f545008b8b0d22 0x20844e48a090eca 0x18f4032881b104e) (w 0x10343ba419989aa 0x284649c8899140f 0x90c4538a0710f9 0x20bc0cc833f1422)))) (q (q (q (w 0x6664f3863d00ca 0x9dc22981410e59 0x53c02d802c905f 0x55c04d82bb01a2) (w 0xad444c82750416 0x12441eb80a3105e 0x1f9c4bd839b05d2 0x16e449188531172)) (q (w 0x1a442dd862d08fe 0x1e845008d531716 0x20845758a090eca 0x194253881b104e) (w 0x2d437481350c7a 0x53e28882f905ea 0x13c5fe818b046d 0x26c05580d1005a))) (q (q (w 0xb2417c89902ae 0x1f9c06888af1e7e 0x2e2c2dd847f0156 0x20240ab809b1412) (w 0x18b441d88a510fa 0x2aa42c2882f0486 0xcfc15a82751b5e 0x1a1417c82f5029e)) (q (w 0x4d431e851100ca 0xd2a0a7c0b50dd2 0xc5c2c28039058a 0x248c4bd82f71782) (w 0x1e5c1c1898310a6 0x82c15d81130e02 0x255c429863d094e 0x267c49c838d081a)))))) (q (q (q (q (q (w 0x114c5c5847f00ca 0x1d3201cc2770282 0xe415d88990262 0x1e8434885bb0b72) (w 0x20844128a090eca 0x18f4288881b104e 0x82c13a8065081a 0x24e42a08d9511ae)) (q (w 0xcfc10a4039933e 0x22e449c840d0072 0x21f201cc63d00ca 0x103440e833f0eea) (w 0x53c01c8243114e 0x66434a863d00ca 0xe605a86e9026a 0x2c41868d8d1789))) (q (q (w 0x1a5c3be8066829f 0xd41b982c70042 0x1c343c786fd1e1e 0x29c2dc870b0e1e) (w 0x1a442dd848d0922 0x2bac50481b507ae 0x8da01ac2e90736 0x13c0268181055a)) (q (w 0x34400c802d0336 0x1cdc3ae82bb0262 0x19c324803480cf 0x8c4479816d0156) (w 0x248c17c868514ee 0x22e4105895710a6 0x22646bb88d704e6 0xd64bd8093162a)))) (q (q (q (w 0xd4033c3f91e51 0x1ba405a8065134a 0x1a5a01ac039026a 0x1c3c3c786fd058e) (w 0x16ec05385b90e16 0x29dc45086490d22 0xf5c24684910126 0x20ec1cd80f305d2)) (q (w 0x282457588a9114a 0x18b440488130e56 0x22bc1fc814e8333 0xd412188bb0332) (w 0x1ba405a80650d0a 0x144417c82f50072 0x34c014892a806b 0x103404980ab0f22))) (q (q (w 0x1e6c450414f9272 0x21c00682d114ee 0x131c21b8a930766 0x123445b86bf071a) (w 0x1a4c60885b908fe 0x202c50489bb0d22 0x229c1cd862d1012 0x3ca20ccc8a91076)) (q (w 0x74c5ad4215881a 0x29dc0b6808715aa 0x26ec53782811e6a 0x18ec324880b1142) (w 0x85445781990c5a 0x229c45d89e7081a 0x666032814f0486 0x74e6088bd11785))))) (q (q (q (q (w 0x17d401485c70441 0x7cc4ee831b0bfe 0x164c1c6854111fe 0x22da0f9c40d0d7e) (w 0x22840f9864903a6 0x22ec10a82f7061a 0x6642888685114e 0xe401a814f0486)) (q (w 0x1ba405a8065026a 0xcfc3eb8e94806b 0x25d444789790596 0x2c2c53f8e948073) (w 0x9dc71f41358596 0x224c09a8896829f 0x21c04d8039029e 0x15cc71c8e94826b))) (q (q (w 0x25d44bc80390596 0x15cc6788e948333 0x16dc39641d38596 0x2e2c34881410b62) (w 0x208450487650f42 0x114c19f881b104e 0x247444981f38c7a 0x85631e81d3109a)) (q (w 0xad62298cc3067d 0xc6e4c788970596 0xc6c0e9821510d1 0x30ec0cc839b0fc2) (w 0x5b431e8135045e 0x2bfc36085471496 0x19417c840f0c6e 0x4d6032840f1e52)))) (q (q (q (w 0x21c04d814f1131 0x16040ba8f048333 0x10dc66f42159c12 0xad444c8e99103e) (w 0x25ea18dc2f90736 0xb2c10a831b00ce 0x19409a88b91322 0x53c44a41358c7a)) (q (w 0x34a10ac0870136 0x7cc44a80ab02ae 0x213c31e82151876 0x23bc4788997123e) (w 0xcfa10ac065081e 0x11fc44a8b8b154e 0x25dc7988bc50136 0x23c445a82f5042a))) (q (q (w 0x18f417c8065081e 0x141c3ad8dd0842b 0xad44cf82c50a66 0x1b444c845303e6) (w 0x1640688e1300de 0x3c040c488e5055a 0x30ec055823d0476 0x25ec179839b0332)) (q (w 0x18f417c80650d0a 0x137c45c88531246 0x4d410a899900ce 0x3dc1d9413580ca) (w 0x1d944eb82bb076e 0xab207bc7db0fb2 0x8ec11e8f010312 0x2fcc38481998156))))))) (q (q (q (q (q (q (w 0x1f84132889b01ee 0xb2c1cd8093045e 0x2bfc36089a1042e 0x11f4525816d1176) (w 0x25f20f9c2f9081e 0x266c4c981f31e52 0x32d20f9c40f08fa 0x301c1d9808d0882)) (q (w 0x2f0210ac2cb09de 0x1a44349814103ca 0x1d3c5048765159a 0x23cc10a879d0f4e) (w 0x18242c1809314ee 0x13bc65f84f30c22 0x248c4bd839b01ee 0x9cc165895710a6))) (q (q (w 0x5d41058b151132 0x26940338d7711ae 0x1a140f988b91322 0x266a07bc13500ca) (w 0x856207847d11e2 0x6660498a770331 0x3dc10a8999134a 0xbe40328685026a)) (q (w 0x26c0a7887c81ef 0x207419f4135810e 0x624156824b052e 0x2ac11e823b1e02) (w 0x1a144578135045e 0x22ea09ac63d05f2 0x22d403381350332 0x3dc17c80650d0a)))) (q (q (q (w 0xee207bc0f70486 0x1e845c581411506 0x209c4108a090eca 0x9dc229833f1036) (w 0x18f4043809b112a 0x4d61cd891f109e 0x1234248806318b5 0x1f545c582bb09e6)) (q (w 0x209c4108a090eca 0x5b43318b511036 0x16dc09a82311876 0x85c2b98a1d0b62) (w 0x25dc49a8639132e 0x213c4a7891f131a 0x18f403288b51332 0x25ec609892e826b))) (q (q (w 0x21142078636829f 0x2a0c27941999172 0x1d943ea8b8b0282 0x206c41388211412) (w 0x16c42db88870cc6 0x1f8410b857319f6 0x24dc48988431266 0x18f403287611826)) (q (w 0x856118816d1876 0x34c06c80ad1d95 0x273a18dc40d11ca 0x24e41a5c31b0312) (w 0x664049814f042a 0xd407b813500ca 0x19403380b50dd2 0x9dc70241358dd2))))) (q (q (q (q (w 0x666043809b10fa 0x198c10ac8e107ad 0x17e4297856505ce 0x2ba445b838d0a76) (w 0x7fc05188a104d6 0x8e411e82a303e2 0xe6c0cc831b0312 0x229c45a8067115e)) (q (w 0x4d4315824313ce 0xd407b80650c7a 0x2bfa09ac0b50dd2 0x26644cd81998d7a) (w 0x304c23e893a86e7 0x24c1a54383881e 0xe0c1dbc9390697 0xdce07b806506e6))) (q (q (w 0x22d21c1cb231029 0xd2e12188a70696 0x4d407b806506e6 0x4d605a86e9006a) (w 0xdce4cc8cdb1269 0xedc246c40f11e1 0x19409a834b06e6 0x2d4374803501ee)) (q (w 0x18d43608546806b 0x2d6460540b58c6e 0x84c08340f79392 0x20843ea8a80826b) (w 0xad21a5ce090b02 0xa5472542b58736 0x19c443e800f067e 0x1e642bd889f0466)))) (q (q (q (w 0x22dc5f288b70c7a 0x21f21b9c8b5183a 0xb2c44f82b519a6 0x229c4598ee70696) (w 0x1b0431c8a3516a6 0x18f412088b506e6 0x1f540438dc8856b 0x5b441082310f42)) (q (w 0x1e6416581d30cc6 0xd2e45388b71166 0xd2c7298eab11e1 0x307415a87611826) (w 0x1a141d788bb0c7a 0x6043a542b58482 0xdce11d82390146 0xede01a82b500c9))) (q (q (w 0x2e7400789f51ca9 0x8f44e280a314ee 0xba41b9828f149a 0xaea1b9c8a7116a) (w 0x21f41098491827a 0x8b454b8289113e 0x31dc2ef84908a5f 0x14bc0b68229162e)) (q (w 0x192414a8c790d22 0x271428e89f9001e 0x1e9c3b2879d1412 0x21a458587a31382) (w 0x3b9c40b863306e6 0x102c45386bd16a6 0x90403283b708fa 0x2fcc44f4491806a)))))) (q (q (q (q (q (w 0x8c4117816d050e 0x2c2c3d189c10922 0x205c319837310d2 0x229c35e8b531dce) (w 0x1941db847d0816 0x8f21b9c0350482 0x2c2c0c0879d013a 0x22d445982e90ee6)) (q (w 0x2761cd8be9146a 0x229c04e8373116d 0x1af45a988171dce 0x9041db847d0816) (w 0x212032c065006a 0x15204ec0b301ce 0x22e202ac29504d2 0xd4120824500ca))) (q (q (w 0x21cc778887080cb 0x246a073c87910ea 0x61a027c31b009e 0x9d41ad431b86d6) (w 0xdae26a8b7086b7 0x394a1b9ccd3113d 0xede4788cdb1d56 0x124615e82c309d5)) (q (w 0x341a297c40f11dd 0x3c6412d865b020a 0x34145c841058472 0x1b0457f425b8816) (w 0x27e428e89c48b77 0x194419b45c794ee 0x1a562cc83368bbf 0x2d1a374c40b08f9)))) (q (q (q (w 0xc6a384c8791e3e 0x2f7c348801502c6 0x8241ae89c91412 0x3a94676881b0436) (w 0x15cc31e8aa91b56 0x2e0c07b41638b66 0x1e7407bc2e915d6 0x8c210dc39b1616)) (q (w 0x3dc04387d1133a 0xe6c16584d50436 0xc6e2ac84e48437 0x3c7a348c40b1671) (w 0x2562385c26514c6 0x9dc46b88f3018a 0x235a062c27504d6 0x2c5444c470d9aee))) (q (q (w 0x1d2e58a887c8e5b 0x2d32057c3f9015d 0x18a4169474d8c52 0x1d6e3138f0c85a7) (w 0x3c023aec6291cb5 0xb0c65a47738256 0x1bde31486f68587 0x2bb23bac629198d)) (q (w 0x30ac63b47918c4a 0x1f5e1ae89fe8f2f 0x32e23f0c6271cdd 0x10ec6b048178c52) (w 0x20be3028c98903f 0xc72426cca71b49 0x5f4414431d841e 0x20be1cd882e909f))))) (q (q (q (q (w 0x22561098d77113d 0x6fa470c4df1835 0x284c43c835b0c96 0x19414a8689051e) (w 0x21dc60a8864837f 0x24ba344cec11d8e 0x21da472c97b14d6 0x6fc50988ff9d2e)) (q (w 0x6fe032861f051e 0xedc4388573177d 0x1f5415d814510de 0xcfc41388210eca) (w 0x216c10b85db075e 0xae43eb491b90b2 0x68442d857b19ba 0x1d3c1288acd021e))) (q (q (w 0x21742b382ed1036 0x3bc79d800f19a6 0x21dc3448f1f1236 0x1a1443c88371d82) (w 0x187c30186010c0e 0x2db2087c1bf00ca 0x5b401c42b99e42 0xebc1798e531496)) (q (w 0x34a01cc2f90c02 0x159e05883ff0126 0x1d9415d81310072 0xe6300833f104e) (w 0xffc77788f103e5 0x3b6201cc03912fa 0x4c40a28567029e 0x25f460a893a829f)))) (q (q (q (w 0xaec3af89d3067e 0x35d43008039029e 0x85c2ed82b90073 0xffc794414f9c26) (w 0x53c15ccee903e7 0x337446b414f9c26 0xddc4c889590e16 0x261c49c80931192)) (q (w 0x317479483f914aa 0x53e300814f134a 0x494057830f01ad 0x18d431b82ad0d8a) (w 0x2c457a83ff03f6 0xe2057cb6d160e 0x1234362403981de 0x2dc44ba41259466))) (q (q (w 0x3cc22b3c97d0aea 0x26c2b3857587fe 0x180c30080390572 0xab201cc0af024a) (w 0x62404980af8ee6 0x2c1c0588a55047a 0xe462e89991e52 0x1a140a782170bb6)) (q (w 0x19430f86270c4a 0x3bba01cc10f037e 0x22d4457806707fe 0x1a1408780391172) (w 0x19430f86270c4a 0x11fc710886e8073 0x149428e8e4319d2 0x21c42c8b1913f2)))))))) (q (q (q (q (q (w 0x19e53b809714ee 0x43e22481451ac9 0x43a0a7c3f708f9 0x2cdc42c447d84d2) (w 0x19c479847d0acf 0x3b040df8605042e 0x21dc0a7886f0d12 0xe43428ec70c3e)) (q (w 0x2392033c85b00ca 0x25dc4b9847d17da 0x66458a82b903e6 0x85c18682b991e6) (w 0xc3444a82b88faf 0x84c23e42b98fae 0x1c344c388f31272 0x1cb41fc830d14aa))) (q (q (w 0x19c15c8c5d1e52 0x189434281bf0072 0xe6032861f0c4e 0x189445a40678482) (w 0x1b120dfc06700ca 0x30741a58a33076e 0x6fc45788bb182a 0x180434283af00ce)) (q (w 0x6fe2ed80650c4e 0x187c0df80671171 0x53c45741bf80ca 0x2c3c2248a60829f) (w 0x229c458887d06ee 0x2cdc62588b5182a 0x1894313814f115e 0x6fc01c80650c0a)))) (q (q (q (w 0x19e03388b900ce 0x19a0a7c56109c9 0x21e201cc039048a 0x2db2033c97d0162) (w 0x21da0dfcec1160e 0x3b6a15cc8750ec2 0xae45838c5d0ec2 0x3a7443741bf837e)) (q (w 0x3a744b943b78c02 0x19c30083b7160e 0x3cec44740678476 0x19e0338c2d160e) (w 0x19a1dbca1310ed 0x1a1447f8ec10572 0xa54479828f0072 0x19a15cc68b0c4e))) (q (q (w 0x1a1415c81bf061a 0x1a2c313828f0072 0x19e032829511e6 0x13ba0dfc57f09d5) (w 0x7cc4bc42b98382 0xbd4551456190ea 0x18d431b86c10a8a 0x1a2e7608b6d07fe)) (q (w 0x21c438a8f4f10b5 0x21c3b287a1135e 0x17dc5e388271042 0x21bc3448f1f088e) (w 0x18143008ec710f2 0xecc2f78de48d13 0x208426f87a10a52 0x19ac22385f712ea))))) (q (q (q (q (w 0x2464424894312fa 0x22bc775826512e6 0x29ac7498a6307fe 0x1d8431b86330d12) (w 0x1a142b0868b0a72 0x181430080670072 0x1a2a033c0650c4e 0x1a14033856117d2)) (q (w 0x19e03286270072 0x8bc156825911c1 0x3c8c33545618ee6 0x17de4ab892310a6) (w 0x17dc4d2830d015d 0x24c0c485611322 0x8ec4c389391172 0x3ca41fc83fd047a))) (q (q (w 0x21dc62e89990162 0x194300862500ce 0x5428b40678d0a 0x16cc1ad4017802e) (w 0x21740be8a18815f 0x197c0738875015e 0x1b045a240e78a22 0x12bc0da87c28ac3)) (q (w 0x36cc43682e9090e 0x50479345f78c4a 0xa5450487651716 0x15fc325881b104e) (w 0x13546bc836b0cca 0x8bc2fb853f10e2 0x21bc0a2844d0132 0x39c64988650ac2)))) (q (q (q (w 0x218c41b86250c7a 0x1bc41ec40e79e3e 0x20cc3ba877f0302 0x21b455982e9090e) (w 0x1584432886f0e2a 0xa5405788751926 0x9fc142885f10ba 0x39c42c80a11676)) (q (w 0x19c342886b10ee 0x39e79986250c7a 0x8c4201804f109d 0x2ac0354141813e) (w 0x17de04f84030ac3 0x2f041e9468992da 0x3a544368ec705f6 0x34640b683990746))) (q (w 0x2bac3ea80990462 0xdc41bd881b1042 0xbbc38485b10b6e 0x219447888711c2e) (w 0x197c3428c130802 0x3c7c43188370c7a 0x5b1842e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19948899517284196164878340),(7,16711630906),(9,3173191286739758669840),(11,1612353544697692167),(18,812168457568843949980946464772),(19,9740205152083120300036),(21,9371954914522669039766),(26,572022029566877720),(28,69826572361793),(30,139653010366582),(31,66497856833787026402869393),(37,13540261456164526620678),(39,1013428676904296596),(40,137451705696443),(42,314470925933212748697324224541),(43,9482747978302399094932),(44,11678236816),(47,93546427848871889607731289011886767291816757372092422),(50,69826907906113),(51,572023129078505496),(53,118757524684948),(58,77380144857966264442298513),(71,19948530528352378747404292),(78,115459392512148),(83,152834129723415),(84,3136320309993406652420),(87,4686036006804967137325),(90,9187514501981078749384),(91,76775054668777454925660358),(97,4686035998007800537113),(98,9150616453602135777341),(101,13134545706773861965860),(103,119307817427097),(115,38388006999271488180527128),(116,1148522371202113693),(117,9445872479811658948773),(121,38387859416311701195907145),(122,25703686262),(123,124825944770738150538100809),(124,38387859416308402191056955),(126,5760474216501333891119185895047188),(130,1035932380517851290),(131,13577312605488040771629),(134,8117522257818525302908),(135,2292152471272627305893066048929821),(136,1585320401322631191),(137,14093884496544901898271),(138,15237582615369187237914),(141,4686035998007800537148),(144,126940679326662691903455254),(146,76776087826070366322466969),(147,15436439719),(153,703177749821822150881258446868),(154,13577312605488040910893),(160,123709353730201),(161,1062181872851422762905601449992),(166,24093073526),(167,126459139874987),(173,1157562008801550489),(174,123156108116120),(175,9224444023324234522794),(176,14130714920552032182304),(177,2576175540341064595628536025808936),(181,124825391170226766032961571),(184,69288058031465368289522438019762814982),(189,309519165776233378077517357116),(195,1324083581899038754),(204,139104932864153),(212,28683296633139009825909550060605538817114374193156),(216,8412616112100734443564),(218,124826276879686571702018118),(219,128655344099495),(222,8458079279273944582846546448883757),(223,13134644785966536564804),(225,75264524570042476713771144),(232,38388006967746290453446701),(233,309521886228262385869476298788),(235,1540199),(238,14093884494345543311407),(240,136349642924073),(249,16711868569),(252,16040427691),(262,742796666782169733297973993489),(266,14056950456756967358486),(269,4353895527688249712713),(270,132503030833310),(271,8892235962171398496401),(273,16107577516),(274,38387305919409498479984711),(281,15369347229),(292,1116976828280832028),(298,94905178115550791399137306),(301,1121528813467541656),(304,15237690713305317564486),(325,15975632544290010636324),(331,103907741466652),(333,4103509998749566675668713971934376837274386438),(336,311984466277949301900057903110),(346,76171514127650086214705177),(347,9150323734470032105530),(348,107598419790827508229087277),(353,30529029805962833669701636),(361,12618036868861838139465),(362,11953940561512800755716),(363,11953940565911115702276),(367,1053968221517553861),(370,125359158362309),(373,179226167279687),(374,37783433377453643022049312),(375,37783433377473435439431728),(377,14362935495),(378,15436677319),(379,15436792007),(390,16980074649),(391,128108541304969),(392,70428046519326764671738004),(393,9224407969235293659286),(394,7379400247656378327068),(397,130307564798179),(398,4685981958111746170921),(404,12950091770787864870978),(405,14020088513050473627693),(408,11611119769),(409,103367511472574634396368969),(411,15705260236),(414,1585320401457225760),(415,14020088513048594620445),(417,1531270608053706772),(420,119688341966159519812812806),(421,594280135007961212327693877288),(424,9445818464106941358256),(426,8560320698774942449828),(429,4686036006805436899373),(434,309521886523486867637536563285),(435,12987016787981905403921),(436,99136086636484344456749124),(437,37783433332437438158970921),(441,10536452136),(447,12396644407632368042000),(448,12396716465226405969936),(449,13909137799641668386848),(456,1148557009912447166),(458,1080987069898653896),(459,1008921229187940496),(464,1824007332880351315),(468,15053110669932885622814),(472,13134536690778379681813),(475,136352193511448),(478,1139537714150580437),(497,8560329705974532858022),(501,9482774990553374834841),(530,1270060728543592475),(531,124826092304153396034289690),(546,12987016787981436035104),(554,980563363679057017564230549533),(569,1139529467410686109),(571,9298226489421435977940),(574,2292152471272627305893065981820957),(582,1121523316178034841),(584,195720318328899),(585,12913288357932669026334),(586,12913288357382577635358),(589,1612353545167495235),(591,1148548761561784510),(592,1008928926708973726),(593,42208039755684025570193541756507275412),(594,1144036915530088606),(597,38388006967749042118295600),(600,16644833376),(632,1603406818917769252),(644,1062978720246833316),(663,1121528813736173721),(677,128657491853352),(678,28683330126454147512456834814838543505086860214300),(679,1603342497420714052),(682,128452869835063674763231274),(688,14496768148),(691,139098421690392),(698,136903627317396),(725,19608202276108986149908894951907295273),(728,338959623475702568277579805178856355471384),(733,136905372737689),(734,136343804248089),(735,13503584177088541573166),(736,13503584176538450182190),(739,139103859171515),(744,9445881521098995515567),(746,1080995317913796782),(747,1144046262788374702),(748,13023973340269211557975),(751,139105067155660),(763,15101239449),(778,126035018231859363464044579),(796,136905372737737),(805,851263896349409304),(821,170161456236168507727740851050985552158726),(822,309521886043794948981476892708),(824,15369461933),(826,29319919527918515347783700),(833,9335174030105936855064),(836,1117016412914647124),(837,9372067518258254635032),(840,1153058409308496073),(842,1139543212782600410),(843,1477220814650114065),(865,1139539363417989184),(868,1751936541212590084),(869,14352044320389790793794),(870,1769950939722072068),(871,1787965338231554052),(872,12629004745081068440525784533113552900),(873,123616244075262640916799494),(874,14794766178158820032578),(875,14610172612439680614406),(876,1842008533760000004),(877,120960574849172),(878,139105066270805),(879,13023932792477858709526),(880,123314344747336099095494722),(881,87971199090824),(882,138546787131417),(883,16980598910),(884,139104932864201),(885,3318025),(886,3350793),(887,1582216129874555527191914881269764),(889,1764762774112797123438590556241924),(890,3350797),(891,103370979897314603919138838),(892,14462598659850004201478),(893,386269332112014665571836854288),(894,14794640053176776130566),(895,127243058301481241373081635),(896,15089787958356128956422),(897,1769964137351905363),(898,3481929),(899,3252501),(901,68723839311896),(902,1139547055435218988),(904,1139528917520195737),(906,139652406657172),(907,120960776315090),(908,3219739),(910,3350811),(911,85766269272089),(913,3547421),(914,3481959),(915,38388007003783336561180717),(916,3481969),(917,3514697),(918,1139547055435218972),(920,3252519),(922,3350823),(925,3547433),(926,3219755),(928,3350827),(930,309515537707317774504882896908),(931,3481901),(932,3547437),(933,139098488897564),(934,13208332683068834390054),(935,3383611),(936,14020088513048997437500),(937,3547451),(938,11695713173775615361090),(940,3350847),(941,12618144956902162473030),(942,15237506057473788289046),(944,136905372786913),(946,3547457),(947,3006801),(949,3219781),(950,3252549),(952,13134617770966043172905),(953,900824939506114708),(958,3449161),(959,3514711),(960,3219805),(962,9445872513900143747292),(963,1531332181376016466),(964,14610298737421724516418),(965,1139548707924156542),(966,15053020595190753755202),(967,14499618272979467206722),(968,15237582624166085443646),(970,3285329),(971,139091174031388),(972,1080989263283986472),(973,37726371519691933227391263385283329548183045980164),(975,13909408032113662918716),(976,3449173),(978,1535796199658586172),(980,17046683673),(982,1544788004811014176),(984,1067470223769706644),(986,140200283291802),(987,137454725931218),(991,1148547663124029610),(997,1540247),(998,56824125757407282324054101),(999,13577312605487772540976),(1001,12987016787981905764384),(1002,3449189),(1006,292188005484523999757662289990),(1008,38388006895679900658155549),(1009,1697280617460084637700),(1011,1013431976379072665),(1012,85838345315541998721253396),(1013,130307765665957),(1016,1153058409979633880),(1017,14093884496544902397999),(1021,1139547611097522392),(1022,837764099160416317),(1025,15237560108916392214578),(1026,9187519006129589387428),(1027,111225344823623436009480237),(1030,1139537714687320237),(1031,13134590743870720811049),(1035,108211478892378172974243878),(1036,13577312604387119833129),(1038,25569468534),(1039,37783285731457754636795964),(1044,1026939476592099476),(1045,13134568225872583958569),(1047,32702359267595289713600295000233718136685224574980),(1055,2150175607069896720337866078683142),(1058,1121524415822626856),(1062,32154452271064085514196671098464081357266514739206),(1063,7969952816525930176660),(1076,1121524415822856232),(1093,37783433377478384651206716),(1109,1535795100147032132),(1129,1035945573583085612),(1135,292183169190877664491053121606),(1136,137454457495767),(1137,12138489076939800231958),(1141,3088713),(1142,2393574425531799634104970014957638),(1143,1121528813736173784),(1144,136904701681880),(1145,12483231802),(1146,30528771529030002891366470),(1162,1535796200598241372),(1173,10805756048),(1184,17114325136),(1186,12819243169),(1188,1008923972261961824),(1190,126458199466024),(1192,584377824689841339382474907852),(1194,1035945572509343772),(1196,125906632155284),(1198,972894627433259077),(1200,126458199466048),(1237,12986944727088997072925),(1238,139646433435713),(1239,12544321954009664102473),(1240,303125),(1241,4612235524110300315740),(1242,1711436585125773371),(1243,262470492037476332791580901380),(1244,594275903767804233058056151084),(1245,3416405),(1246,1720444884832141391),(1247,139105067114622),(1248,3481957),(1249,15302230164),(1250,1360021),(1251,1884309),(1252,3383655),(1253,2941285),(1254,1126028565139980498),(1255,1360025),(1256,140754200207513),(1257,3416445),(1258,34155881083305464107999273),(1259,3514709),(1260,9187455939787927240776),(1261,1540117),(1263,12101528030949210136584),(1264,12987070831177568092189),(1265,3991994022093142498183660141172383771250524166),(1266,140204578652364),(1267,136354743484481),(1268,120960776315028),(1269,120960776315033),(1270,1121518367436087494),(1271,1126004373065261205),(1272,137454121869525),(1273,292188005484501479009538326576),(1274,3449175),(1275,4685968447312595968073),(1277,16779067605),(1278,12987079838376689066016),(1280,3449209),(1281,12616769557),(1282,1540262),(1284,3383679),(1285,96717644530288698295975965),(1286,94906395879884483602112562),(1287,12986944728738130567197),(1289,1556633),(1290,2393579379407576959946722193514518),(1291,15369470125),(1292,1745060),(1293,1745084),(1294,314473646569925404647940931632),(1295,38387896287284599861264432),(1296,1661896990164615260),(1297,972895731307823254),(1298,633901773896662857417586540744),(1299,4612172460518827106333),(1300,37783433305411993916112928),(1301,136904768659609),(1302,963886876476629076),(1303,3514721),(1304,13023694084103609909280),(1305,140754200355045),(1306,140754200436965),(1307,1153061709319864508),(1308,1153058409979617496),(1309,1013428677709635732),(1310,140203706269883),(1311,2150158270771006118235229424582662),(1312,61146779985817524696903957444972232710),(1313,15385147558010427047996),(1314,140754200223957),(1315,3137889),(1317,1343641),(1320,1884310),(1321,1153058409308528856),(1322,977391630326628438),(1323,9482581286284998475860),(1324,117108324352148),(1325,977391630326628436),(1326,136904567357641),(1327,9445872513899338105005),(1329,1540249),(1330,14295449750),(1331,136904567234713),(1332,34156213151728085561057297),(1333,136904768561305),(1334,9335178538109248176301),(1335,3416421),(1336,3023205),(1337,9445872506202085826686),(1338,309521886043610277204814233612),(1339,16980074644),(1340,1035945576267440212),(1341,1153061709318824029),(1342,3088727),(1343,2924885),(1344,13134568225872584286281),(1346,309521886228262389718572482633),(1347,15385147560759206051860),(1348,1711436584052031547),(1349,118761551593620),(1350,14020097521898190503981),(1351,12961311744027297408778765592730583044),(1352,27918278774),(1353,1531274456680013844),(1354,1153061709319864540),(1355,16979959972),(1356,1153060609606656197),(1357,2089119),(1358,139103926198485),(1359,1062977070912282820),(1360,1153058409979388057),(1362,1148557009912398040),(1364,1711437685778645052),(1365,83571004416024),(1366,11806776430441095626784),(1367,1153058409979510985),(1368,17114292374),(1370,9445881521098324631742),(1372,9297996750854388424749),(1373,9408979025753261441212),(1374,1126004372998037658),(1375,1157564209166024768),(1376,279804977834492407918379769892),(1378,8707908163813708046537),(1379,9482747966750614061140),(1381,1720444882952634419),(1382,94905362591999278646181930),(1383,12618104422856248696854),(1384,13577312604388260847633),(1385,1531276106215890964),(1386,1603340847884836900),(1387,115457101755155197662519358),(1388,186922681524244),(1389,1085496718383685828),(1390,990912329042010308),(1391,1085496718383702214),(1392,77380587593335932066791632),(1393,9408979020804519690448),(1394,1040457422299799716),(1395,120960574963908),(1397,3383639),(1399,114861087508179586625536036),(1400,15385147566807593746468),(1401,1157562001888608352),(1402,14429765785),(1403,12101573072442572193800),(1404,1603349094557589540),(1405,940942028867007173638538887204),(1406,12987016787982039982112),(1407,140754200305817),(1408,1153058409174204617),(1409,1144031961552691283),(1410,140754200223897),(1411,14429962393),(1413,12544240881519320178708),(1414,136904701452441),(1415,12544222866021097381913),(1416,1153061709117382719),(1417,102762421346442267177754644),(1418,16979828889),(1419,13134568224771998818340),(1421,1535783004847767588),(1422,139646432976921),(1423,1228863),(1424,136904835670165),(1426,12986944727638082101280),(1427,1143997876692066345),(1428,1139547611097506008),(1430,1556519),(1431,516135),(1432,136903694819516),(1433,140754200109209),(1434,1540253),(1437,14295728285),(1438,16980287645),(1439,14295728281),(1440,139647976980564),(1441,8377170021392622178190477824417893),(1443,14020088513050473963580),(1444,12986944727638283100185),(1445,1715930838434857028),(1447,37783101313557162728325168),(1448,37783433377477283730128944),(1449,140754200305879),(1450,4612068869479650795545),(1451,309521886043754412736338427924),(1453,1531291499445788692),(1454,12544348973407935283220),(1455,31133492715770148257054724),(1456,57428330327222574518034505),(1457,32644723813298474989461524),(1458,314474552895301184349811351588),(1459,45037099016155850703781948),(1460,12101501001654192971784),(1461,1855533629716447300),(1462,139653413519479),(1463,9372081033454781399241),(1465,13423091849),(1466,14020097521897922068509),(1467,1711436584387567645),(1468,1616842849465811012),(1469,292182262238213496642069905476),(1470,31133308234820811571667012),(1471,9408924972660920434886),(1472,140754603065531),(1473,12618253054838091432006),(1474,3088753),(1475,25233924183),(1478,12618104424505784590406),(1481,1148550411634647238),(1482,11007066173),(1484,13577312604388260913200),(1485,1080989263283986477),(1486,12618104419007823659030),(1487,309517654618958859791048974396),(1488,972895727750684808),(1489,4228177943),(1490,12618577332155284381778),(1491,995415928669397190),(1492,1855605648533454880),(1493,9298154428528259072029),(1494,77380661380308378211451056),(1495,9445818464105129156753),(1496,1711437685778513980),(1497,77380661420841874503483559),(1498,1657456062095818800),(1499,1153061708111863998),(1500,58492968690803916469930165103328043077),(1501,1157556508693053598),(1502,881516070392514679996881862677),(1505,25233924199),(1507,37783433282889047305846804),(1508,9408965508355698909374),(1509,1153061707172241598),(1510,12987070831177568067609),(1513,1761470),(1514,12101519022649973981192),(1515,1153061709118488743),(1516,8781695141208057897161),(1517,114860497212360430753120276),(1518,9335106469518751998149),(1520,1121515610670022720),(1521,99136086609449551411879961),(1522,38388006967749042118336572),(1523,140754200436967),(1524,139104932995303),(1525,9297996777242667491372),(1527,1153058409979502793),(1528,1153058409308414153),(1529,107598567364772951415431204),(1530,128657491853376),(1531,1139541012483776576),(1532,9445872497403911209004),(1533,224496517633718386492145986908729745885438107503951876),(1535,1157564209166270528),(1536,2576128492272046993798200480104454),(1537,9445872508950931800237),(1538,193520556695584),(1539,107606942186582415551791124),(1541,13208400238163696074790),(1542,3023177),(1543,83572883161112),(1544,14093884496544566927422),(1545,136904701649097),(1546,136904701567177),(1547,1052319159613538030652645515312),(1548,1884375),(1549,16779067607),(1550,68723839311912),(1551,11678310503),(1552,1139514621116645404),(1553,1148550412170936464),(1554,13134617764367899893796),(1555,123151745294361),(1556,123153423269953),(1557,139100904849436),(1559,408364763334237644928849831261654726410261),(1560,41376623184034244842216458500226392084),(1561,1531270607986597908),(1562,136904567349449),(1565,1212477),(1566,279807093454676733519435530269),(1567,1139547609419653273),(1568,144294679154193265947890597661805279051782),(1570,32793836950263614883335763026935582667937665269820),(1572,1556629),(1573,1008892082800304153),(1574,1080995318115123374),(1575,9408979025752724644060),(1576,14093884482798926438459),(1577,32644723813294625893433412),(1578,1153060609606779037),(1579,202317723459632),(1580,542249776619250733435481800708),(1582,1144050659156230263),(1583,8707854107422026203217),(1584,138542827675707),(1585,1062976521022054601),(1586,136347495243801),(1588,1531277205727518740),(1589,1603343596932341796),(1590,8781690634857906225305),(1591,12986944727639021322271),(1592,9187541524128665870537),(1593,139100905013276),(1594,12986944728738533384224),(1597,115457101795695838296940591),(1598,66498742336049359281422377),(1599,1139514619774337048),(1600,1540133),(1601,140202900865211),(1602,1603340847750127651),(1603,94565583691817),(1604,1153061709118554207),(1605,319511),(1606,77380587521250845002809429),(1607,1053962173800874068),(1608,954846692007116841),(1609,136905372639433),(1610,14462814868371346866222),(1613,564532698138107373520033136656),(1614,1062976521022021796),(1615,12616990748),(1616,202317723697231),(1618,186923151433795),(1619,193520556802127),(1621,12101424440460527869977),(1622,1080967821934297116),(1623,1531274456948449348),(1624,95118292713536),(1625,4685981958111075426377),(1627,1153061708514549982),(1629,1603340848153272388),(1630,1711436583582261277),(1631,1603340297994346537),(1632,132506655170733),(1633,1715922041267961924),(1634,4612068861783069401113),(1636,16779067611),(1637,13135149189123929612324),(1638,136904634474695),(1639,9408924972110828871878),(1640,106390084321065884673318929),(1641,1417373),(1642,1589839396126556220),(1643,508950193501503496),(1645,136904567431369),(1646,37783433377461889225039913),(1648,562999986905186364),(1649,12987070831177568526368),(1650,309521886043794948981476851772),(1651,107606942218116410311876681),(1653,13134644785966536302633),(1654,37783433377478385120968764),(1655,14093884496544365551703),(1657,37783433323428589301243945),(1658,7261736540485657030424716431319110),(1659,12483272765),(1660,37783433377478385120804912),(1661,38388006967750141965467696),(1662,1022435876964696212),(1663,8032096675049588280127517135863814),(1664,108203214782563297026940963),(1665,1932088225506574404),(1667,128654404575399),(1668,1153061709118038183),(1669,10536615980),(1670,4295327772),(1671,8389107757),(1673,136904768659657),(1674,7859258841836089974932),(1675,9445872508951536042110),(1676,8412688192243150422164),(1677,2892105),(1678,140204713124056),(1679,1139547609755222205),(1680,1139547609755222164),(1681,139104396091610),(1682,1711436583984922653),(1684,240189082819596848264240037894),(1685,1212453),(1686,1884313),(1687,76473302856242410617045036),(1689,139104932995304),(1690,75264340179174478960689301),(1691,140204712935634),(1692,137454121836757),(1693,139104932995301),(1694,137454121885915),(1695,849262534061933689622128803881),(1696,37783433305408145155653652),(1697,1343509),(1698,139104932864213),(1699,1607835650211070020),(1700,32644723813301223768604740),(1701,5132066180989867623318502043418656),(1702,35666780080896418228256788),(1703,15237542090120171896902),(1704,127243427466073787505082404),(1706,1416267480067549217976298903756539765817999366),(1707,2576145827663652890332513010057222),(1708,140754200207561),(1709,140204444491929),(1710,139103993389266),(1711,15237506057473788264470),(1713,12617752729),(1715,990910679707459780),(1716,1589814653826416708),(1717,292187098531859823111512309828),(1718,12618104422856248696902),(1719,1062977070778040389),(1720,309519165960682791220285775897),(1721,1144016571611725974),(1722,1253437),(1723,16979959961),(1724,5460799255151855288412),(1725,71335183677961896250147016),(1726,563016481123360860),(1728,118761685950662),(1730,21103644591356310488466182758950109190),(1731,9445881522747860492493),(1732,115465033918153988346789950),(1733,1711436585126092892),(1735,15680196381248863150088),(1736,309519165960660277070439751721),(1737,15532622436356573536329),(1738,15369347225),(1739,140204444623080),(1741,34156139261161302376448008),(1742,118780098020886115820675078),(1743,1013428677710069917),(1744,170159296240658023963203384199825284186116),(1745,314473646569853338256736239648),(1747,616564568016516616730908983448),(1748,14462814860124271362078),(1749,38388006967746293205008420),(1750,2555846082063747991168796903096350),(1751,1711436585058664493),(1752,1121517267924459668),(1753,136904768676053),(1754,17114063001),(1755,9445881521099398504607),(1756,11953940565911115702281),(1757,1085496718316462281),(1758,15436800149),(1759,1139543212379906244),(1760,13208400238163494576175),(1761,7140254967139149950700523096711237),(1762,118211795796121),(1763,12987016787982040137801),(1765,1711436585059000380),(1766,15385147566806989971476),(1767,777463219196379063835288641562),(1769,119311374540937),(1770,1720506457818644542),(1771,12544348967910376710164),(1772,1157565308677783648),(1773,128106528039079),(1774,1085496718316322982),(1776,14056950469402760618022),(1777,14130777986340447813677),(1779,95118762942617),(1781,68916889258322026468835528),(1782,13208440776058035019814),(1783,13134644792563942072356),(1784,140204713124072),(1785,594280739987717642372718010396),(1786,1157562008532287552),(1787,1157562001888510016),(1788,1157562001754292288),(1789,309519165776233375328737984532),(1790,954857686586523697),(1791,9482747944760381505580),(1792,1157562001888608320),(1793,1139539913710534820),(1794,37783433251362199170162708),(1795,5756068766866727477272),(1796,14020097521898190544941),(1797,1603372184301772868),(1798,9371635109465061597245),(1799,37783433251362199170162713),(1800,37782916742528135302717465),(1801,12550643865),(1802,116558769324076),(1803,38388006967750141495705648),(1804,9445872513898667016349),(1805,14020646996240860422252),(1807,5756068751471416713240),(1809,14056981987452118515732),(1812,37783433377474536360345636),(1813,140200283291799),(1814,1153061709117513823),(1815,309514329408777539721235734548),(1816,2924887),(1817,633902378470248625024712556756),(1818,279804977834523939713377796104),(1819,1544803399852982332),(1821,14093884498194169970782),(1822,1360031),(1823,37783433260371047692345364),(1824,12986944727637813633041),(1825,14899929286),(1827,129207918723269),(1828,12581165902560712269860),(1830,102762421346442267177754649),(1831,30528955996469640005132313),(1832,4685981958111478079561),(1833,628948804444721803117698023622),(1835,9445872513899741094076),(1836,12544240880419607224340),(1838,1144042962843959422),(1839,13171538285659498971196),(1840,12101573072442572193860),(1841,8449581680390569533588),(1843,314473646569853337156889067552),(1844,1117021365079736440),(1845,128657693253789),(1846,1157562000948854848),(1848,14020088505352818630716),(1849,309521885785499995703800725549),(1850,28253823094),(1851,309521885785355860172880551948),(1852,12544348973407935168532),(1853,107606942218116409842016276),(1854,37783433413511580186583125),(1855,34155881083312061513310249),(1856,108203214782563297027153967),(1857,76775645018635407139078184),(1858,12101501001654193168401),(1859,9482743415871583944800),(1860,1157562001888378944),(1861,1157562001888378887),(1862,1711436585864364092),(1863,1153060609606656188),(1864,1148557009912176828),(1865,136903761911961),(1866,13134644792563807584292),(1867,1139547603445751871),(1869,14093884498192760496190),(1870,4612235510914549817373),(1871,2535603291981925519085945703858217),(1872,9298276037813899034733),(1873,1603372184301772898),(1874,38388006967746293205008432),(1875,15385255662544969498709),(1876,107599010140682712871411717),(1878,136904768659655),(1879,14429659175),(1880,631425288764845945698136006820),(1881,23958855798),(1882,1139541013557977306),(1883,139104127590618),(1884,140200283259030),(1885,1139539363418030293),(1886,140203505000658),(1887,6346364544236862644248),(1889,38388006873160804150575164),(1890,139652338999360),(1891,1144031963297800216),(1892,111225344864155832655814697),(1893,905319193217540233),(1894,140203235942544),(1895,1035945572240908312),(1896,9408970009756571443397),(1897,1873541430350757956),(1898,9150670558377631498360),(1899,1144052858179518583),(1900,1144037465016688736),(1901,1144046261109710960),(1902,37783101241492970278354989),(1903,45037099016153101924712508),(1904,9445881514501053145239),(1905,1148555359436914863),(1906,117653516066841),(1907,14362001433),(1910,1144031967324332116),(1911,9372081033455251226840),(1915,1022576860198437436327948197975),(1917,136347495440409),(1918,12550774937),(1919,16643530777),(1921,4686035998007800373277),(1923,11806605293655255547936),(1924,15385039471619370197028),(1925,15237582615368918638651),(1928,27649843318),(1929,15827815375333176713248),(1930,7822320269307241201745),(1931,138548666662977),(1933,8006850782430895980628),(1934,8006589573652508475420),(1935,684615867199627288),(1938,31133566511757491043901476),(1940,14497276057),(1941,19948973304261590514712580),(1942,14462814868921438257198),(1943,4612235524110300184636),(1944,118761685459092),(1945,1253479),(1946,16980074660),(1947,13134644787066249257001),(1948,118757994471572),(1949,1532061),(1950,1031443076219478164),(1953,16980410521),(1955,34155881083312061513179161),(1956,12751388712),(1957,76776087826061560497373224),(1958,103916398510108),(1962,139652406657181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28cc4328e9f10e1 0x3bbc43786c5080a 0x197c34288750b62 0x31422d8cf1f0c7a) (w 0xa1442f885d1bc6 0x3a7442c8b3b04fe 0x1bc62438f1f0c7a 0x198c33283470a99)) (q (w 0xaec1ea813b0c26 0x21414a80ef0146 0x1dfc117885f051a 0x10d43b2875313a6) (w 0xf1420b89f10cba 0x20d44168833077e 0x170c677850705be 0x14a410585ad0bde))) (q (q (w 0x21c466084df10ba 0x21b476384870de2 0x21bc6d98ead0c66 0x16c43b085391dde) (w 0x219c43b88731e3e 0x19c342886b10c6 0xd1e073863d0cbe 0x134c0cd818118d9)) (q (w 0x1f5474a84ed0602 0x209c410816d0e76 0x2d44331892d1496 0x385c2b98c130b5a) (w 0x25ac4b38969042e 0x13c05a43bf8c7a 0xf1604f840f009f 0x304c2a6c84f02fd)))) (q (q (q (w 0x103c04f8231078a 0x270a1dfc70b077e 0x25b40a083c5813e 0xd1c0738067077e) (w 0x4940ad89688283 0x1a140a0868915fe 0xd1c073865f00ce 0x4961ff8f1a81cf)) (q (w 0xfd479441418c6a 0x5044b683bf98ba 0x39c01e86c50c4e 0xd1c32f80670d0a) (w 0x1a2c0928eee81cf 0x1a142dd803d0c4e 0x17dc1df803c824b 0xd1c073812512da))) (q (q (w 0x39e03386850cbe 0x10144368e5110c9 0xa1c502414187e6 0x4d46f6885d0302) (w 0x3bdc41887f50e4a 0x189474b886d15ae 0x26453b43478b66 0x1542d8c85f077f)) (q (w 0x11ce2398859028a 0x3944438854310c9 0x18dc239886d068e 0x351443782170282) (w 0xa1c75f8d4a8283 0x21b40a28099045e 0x1aec3418a4510b2 0x3514437814110ea))))) (q (q (q (q (w 0xa2470f8d4a8283 0x21bc4368099045e 0x34846d843479a8a 0x85c1a383f30132) (w 0x5044398be910ea 0x39c435887710f2 0x56c027414180ce 0x103c0cc896f013e)) (q (w 0x1444312803d15fe 0x14f42a6404f8d0a 0x10240ad8231068f 0x266c04f89d11456) (w 0x39c0a0804f12de 0x7cc776404f80ce 0x11ce2048c3e83e7 0x13c0cc803d03e6))) (q (q (w 0x13e0a080670d0a 0xf20f9c46513d5 0x1a141fa840318ba 0x31740f9803c8b77) (w 0x25b44d285bb1e52 0x1a140738141009e 0x18940b1404f80ce 0x506027885a81cf)) (q (w 0x22dc07383471169 0x8c40ad88b3024a 0x27c4e884091456 0x13c32f8c1d115a) (w 0x22ea073c0670282 0x39c4568409187e 0x22e40a0804f00ce 0xa1c536404f809e)))) (q (q (q (w 0x39e427823080cf 0x9d442f895910b9 0x1b043f8412584d6 0x58e16f83c68283) (w 0x1a1477680391db5 0xd1e12088ac83e7 0xe41a345bb80ca 0x17dc12088b68bef)) (q (w 0x1a0e2dd804e8bef 0x1b043b08b5316d9 0x17dc34286830d13 0x16045b245f7809e) (w 0x1bc61a3804e8d17 0x1c260b689c11849 0x307416584471d85 0x90445988a71162))) (q (q (w 0x2e478b804f0c0a 0x17dc34186f1009e 0x10641cf83d28bef 0x2d620080b48d07) (w 0x2dc19684291bd5 0x2de1f983a313da 0x13a378c3f31b01 0x10040a047538482)) (q (w 0x1dd60508a3a8283 0x2dc3ebceef05e9 0xe7c1ea40b787e6 0x22c478188ae8fe3) (w 0x355c05187f09063 0x1a341b8837b0476 0xbb4177828f0532 0x2bac31e821306b6)))))) (q (q (q (q (q (w 0x20843ea84911036 0x39a14cc5731552 0xd6e44f80e78132 0x20ec45786270532) (w 0x50445b42998802 0x1dd443e40b5816a 0x100405a8299027a 0xa5c785881a816b)) (q (w 0x21f41b98b3b1c12 0x2d441888b1115e 0x2d63a985f7009e 0xa6628882f50de1) (w 0x21f21adc3f306b5 0xd6c6cf82ed027a 0x50445b8bd3051e 0xe8c1f9863d116a))) (q (q (w 0x5063428299016e 0x13c0a080b5114d 0x2cea05ac7530bee 0x99450d414184fe) (w 0x12cc68d83068533 0x2d414c85f686b7 0x2d43a988b2816b 0x12463a988ba816b)) (q (w 0xad445640b5816a 0x1fc08242b58482 0xad615a804e820b 0x383c5e3829713b5) (w 0x9044588c1d088e 0x1bc679d88908bef 0x1814125863d0bed 0x22c22fbc34700ca)))) (q (q (q (w 0x904773871516ce 0x189c302863d0d0a 0x23cc135834700ca 0xad615a804f0bee) (w 0x22dc45a80af113d 0x2d4478875301ce 0x100405a88ef056a 0x1b7c5e640af856a)) (q (w 0x22d424382e90146 0x3b9c11d88a71162 0xa3c3428b6d0482 0x5041f9871f01cf) (w 0x3b9c3f088b08bef 0xfcc38f87158482 0x2f322fbc1410bee 0x18f42438cef148e))) (q (q (w 0x1c7a3bacc271dca 0x16b41f987750282 0x17dc29a84df0a52 0x144a2fbc3f305e6) (w 0x197416f477589b6 0xf5430981bc8fe3 0x17e45dd823b0146 0x2742818505146a)) (q (w 0xf3410088b706da 0xe9c15d8afd0966 0x1d943bf8a2f0462 0x20cc1b980a1086e) (w 0x21f46d18835105a 0x524313848718a2 0x229c45888af0fc2 0x9ac14a863d0482))))) (q (q (q (q (w 0xfcc2fb88f30a0b 0x2bc15a80b5009e 0x1bc407387148bef 0x50429f8df28de3) (w 0x1bc407387e18c6e 0x39c38a87e081cf 0x19744f840e78de2 0x17bc2e18a9f05be)) (q (w 0x137c52985290d8a 0x1a1417980e70a6a 0x128c03c8a2281cf 0x39c77783a305ea) (w 0x1f5c6c040e78d0a 0x23cc07386850a0a 0x2d402785f701ce 0x141a057c0af056a))) (q (q (w 0x2bc24840b58b2a 0x39e082823a815f 0x2bc082cefb009d 0x16142b8878c815f) (w 0x124674b80ae856b 0x3ac31b86bd0829 0x1e4528817f0b8e 0x2e4140822d045e)) (q (w 0x7cc2dd40eb877e 0x7cc34485ba83e7 0x2db42dd43bf8d0a 0x7ce34281f30ff6) (w 0x128e76c806512c9 0x2e41df841503e5 0xefe1438c0283e7 0x5820f9cd4503e5)))) (q (q (q (w 0x22c42438c510292 0x7cc12088af116e 0xf642dc8c4082c3 0x22d417489f7171a) (w 0x99c15d820517d2 0x12cc19e889f06f2 0x1d943bf8a2f077e 0x368c41a8833086e)) (q (w 0x189c0a4848718a2 0x20ec45288af1162 0x58435d82411152 0x229a0b0c64903e6) (w 0x23cc0b081f38482 0x1244057804f01d6 0x1f0c5048dd481d7 0x2bf429a84df0a52))) (q (q (w 0xbcc34288b71d06 0x22bc4588487114e 0x193c328816282c3 0x351445641638c32) (w 0xcf6457862700ca 0xcf4458814902c1 0x13c0758d3b0482 0x3462075c491015e)) (q (w 0x5861f983a30132 0x22dc3128be91169 0x22b201cc03900ca 0x2bc075803902c2) (w 0x23c417a41618ea6 0x22b41f98d81067b 0x58405787530072 0xf0c33f40af81d6))))))) (q (q (q (q (q (q (w 0x412075c28114ee 0x84c02a40af815e 0x122c5658dce80ab 0x21fa0b0c64901ba) (w 0x22d21e1c27f04fa 0x22ec3cc88b717ca 0x2bc02782411826 0x2e4057825b04ca)) (q (w 0x1ba40578cdb009e 0x18f45a3425b815e 0x22b408d88b08923 0x1a141208f4b1e2e) (w 0x2bc17c804f0172 0x23ca282c25b04ca 0x3b5c03245bb8786 0x14122f7c68512de))) (q (q (w 0x96c36285451a26 0x2ba2fbc0af0d0a 0x14162fb85051ab2 0x128a01cc0391159) (w 0x1d4c01c44a38d0a 0x84c45b45f78a0a 0x324c44f8d4b0cbb 0x3b9c45882870292)) (q (w 0x96c057804f0482 0x22d22fbc5f70a0a 0x227c43e88b700aa 0x18dc2a2853d0482) (w 0xa1c05785f707f6 0x96c02782891896 0x156282828111e6 0x96e4e281fb1891)))) (q (q (q (w 0x90477380c31159 0x96c0c58c130946 0x2bc027822f138a 0x271a12dc5ef00aa) (w 0x1c5a251c22f1826 0x15425145058c36 0x1014251cb6f015e 0x96e057868504b6)) (q (w 0x96c1fd86850945 0xb6419b425b815e 0xe21e3c3c705b3 0xe6027825b0482) (w 0xe420280551661 0x13e0828039815e 0x1a0202ac0990795 0x23a2082c6530502))) (q (q (w 0xd212dc85f160e 0x32ba01ac04f0c3e 0x90c02744a3887e 0xd42fbc8ad0bdf) (w 0x49413b8c0e806b 0x256444f412590f2 0x22ec43e82750136 0x22ec13588a08d03)) (q (w 0x91402746818d02 0x1ba613a8ab88d13 0x187c03246f197d6 0x36842754065809e) (w 0x1c5625182c309de 0x13ba2efc64f0bbd 0x18f44ad42c38586 0x19043a84753937a))))) (q (q (q (q (w 0x21f407488bc8ea3 0x196455a47d78786 0x215c4258e8b1092 0x1adc55a47e190a6) (w 0x2a1c3e28ce28ff7 0x1a2412087d69063 0x2a4c7a447d7851e 0x3fc390884b8f42)) (q (w 0xcfc31d8abd01b6 0x208219fc4530112 0x90444f833f1096 0xa3c3eb808908a6) (w 0x212e32c88bc8faf 0x19a2427cdd90d4d 0x2f244bd48958b0a 0xafc3c748c9930e))) (q (q (w 0x124e2498b9d0f76 0x1423ddc1eb0bcd 0x2322028c84b1e9a 0x157c683484f909e) (w 0x157c03f82628abf 0x22f45588239109e 0x208c39487ba909f 0xcc15084530cd2)) (q (w 0x1c8c07f8103022e 0x213c2bd8669104e 0x6e4125828f0fc2 0x1a9a3ddc4530112) (w 0x124c56747e183f2 0x3fc08b823b0146 0x19042c28aeb0e46 0x1e743d386010c7e)))) (q (q (q (w 0xe6c5498e0f1c22 0x114c044828f0f76 0x91402882b11096 0x1a2414787d70482) (w 0x12546198328822f 0x183c1ce87a10aaa 0x2084411860b0582 0x114c04486691c22)) (q (w 0x109438e82b48583 0x1fa45ae8c6915b2 0x209c41087230f42 0xca43a88dac8653) (w 0x1a2416085850ae2 0xdc01342c18112 0x2e74376810305fe 0x1e9c30082b50e46))) (q (q (w 0x2a4c6a084811c22 0x1eac41882c10736 0x12d438980c900c2 0x114c0448a870f8a) (w 0xa840f581e3114a 0x28c064801100c2 0x1f1408f84b50476 0x45c54388310e26)) (q (w 0x904028808908a6 0x92c14786890fae 0x9e13f80e88023 0x28fa030c44f1129) (w 0x42074c9191092 0x3532008c2af0566 0x2242298e050c02 0xe6c013888904ee)))))) (q (q (q (q (q (w 0xd841af87fb1286 0x45e344895f0cb2 0xa86344802712bd 0x222413b80891061) (w 0x45c4a381490542 0x441b0824512ae 0x147c0c54011851e 0x1a9c319823903fa)) (q (w 0xf8431a41178d6e 0x1752150c23b0d52 0x10542508545066a 0x18d4684812d0a3e) (w 0x8ec35486a70c66 0x1ad445b42af8472 0x2e41d782af0567 0x334422286ee856b))) (q (q (w 0x5b43a48a2f039e 0x19941188827104a 0x84c2bd80870116 0x20ec6a08149088e) (w 0x22bc45888a906e6 0x350215ac0ef056a 0x22bc458887d0112 0x190c1358bd3056a)) (q (w 0x90477d88f3022e 0x23cc1498291051e 0x1a2445e41178022 0x45e08b82b58482) (w 0xb061af8d6d1285 0x2d4a08bc245022d 0xca677d82ff8d6e 0x253445a821b1165)))) (q (q (q (w 0x22bc4538761146a 0xa140bf421b916e 0x102c120821a884b 0x124e77d86b70c6a) (w 0xdcc1eb857b1c6d 0x253445a887d05d2 0xd2c1cd8a3316aa 0xd2e2ed88af114e)) (q (w 0x28c31a840b0482 0x124c77d823b0d6e 0x23cc135863b0652 0xca608b828f0022) (w 0x208445a8d93114d 0x199429c85451166 0x111c35a8d97146a 0x904249c8b1116e))) (q (q (w 0x9ac08b863b1df6 0x1616194801111e6 0x31a426a80871af1 0x125445a88b30f32) (w 0x111c1e88c15186a 0x38c0d582548ddb 0x120441f8b0f1b3a 0x1bb4457839b1a82)) (q (w 0x1be445387bd0e36 0x28bc66887d30dfa 0x2084412874f0f42 0x28a419c86651036) (w 0x20ec2a58149088e 0x1a2445888a9114a 0x3bec12085db04d6 0x195c31d83290b0a))))) (q (q (q (q (w 0xa4c14881170caa 0x17ea008c01111e6 0xe6c5aa4117843a 0x420d5c87d115e) (w 0x3a2008c2b5048a 0x14e45bf40e99286 0x1ed40418c8284ab 0xb061b082c0856b)) (q (w 0xa8207fc44901fd 0x60c0b543298d5e 0xe741da416b82de 0x19ec14387ea8b0b) (w 0x1e425b822f0462 0xabc31a86330d52 0x3232157c6af0476 0xa1c52f46ed8512))) (q (q (w 0x1eee2ab83368f33 0x3154747867d08c6 0x22ca3dec2890d4e 0x19f23ebc89f02fa) (w 0x2f2c3ddce8f0f76 0x8fa3f5c6a70cfe 0xdf425a423f97ae 0x22e419482ae8ff7)) (q (w 0x1b74122828f075e 0x2e400882411176 0x167c54f40118d12 0x148c15a43299532) (w 0x1fac141823f03f2 0xad635783911d72 0x1fc14181f90f69 0x1abc1c882b50fd6)))) (q (q (q (w 0x1a240088b1c8507 0x16542a085f48023 0x15061538238856b 0xa82013c2a7004d) (w 0x365a150c659054e 0xaa40c547eb8a8a 0x365a418c23b047a 0x2e9411f48498a72)) (q (w 0x8fe15386590d52 0xd2a141c2a70505 0x190c10d82ed017e 0xdcc013840b11e6) (w 0x3bfc31a8b5310fa 0x2fe12282410022 0x23cc32182ed0925 0x22c41b980270292))) (q (q (w 0x4405f8eff10fa 0x128205fc2450482 0x1564352861d07b6 0xaac33e83370f76) (w 0x1ef4144847508c6 0x347443e86ed18aa 0x2fc45d86dd1172 0x2fe12282410d12)) (q (w 0x524479864305d9 0x22c41b98027116e 0x1adc35a88bb10fa 0x91405f8eff0d5e) (w 0x1efa05fc0110482 0x174c35342ed8b12 0x227a1a5c0591282 0x23cc2bd8821067e)))))))) (q (q (q (q (q (q (q (w 0xed45aa8e110f42 0x114c1208089027a 0x20427b8d36867f 0x375a1b9c0790462) (w 0x1fac20a43db8112 0x18ca231c6b50c6a 0x22ea23ac6351b4e 0x8b444f828716ee)) (q (w 0x13bc275816d038e 0x208439089c10206 0x2c4c1658d930f46 0x22d445988f309aa) (w 0x212451a82a1114e 0x112431586b517de 0x2150c2ff1162 0x37ec30280031a02))) (q (q (w 0x17844598e1109aa 0x32461a82130bc6 0x1f7c38988a70576 0x38bc54383770ebe) (w 0x20ec044813d0022 0x3472000c449114a 0x22ec3578e3307c2 0x22d441880a30002)) (q (w 0x22dc17f88b1075e 0x2fc09e80890542 0x37c2000ceff0482 0x38bc72788bb10d2) (w 0x460a88a706ee 0xbfc45882a1116e 0x90405f8089027a 0x1fac10d40019dfe)))) (q (q (q (w 0xebc2ed86b508c6 0xf6c1b988ba8007 0xba45ce87ab1376 0x18cc2058547114e) (w 0x22bc00186b70c6a 0x28c12088b5129a 0x3a09ec0b91062 0x18ac0d5833f054e)) (q (w 0x22bc00188b70736 0x90405f80ef0002 0x4320d5ceff0172 0xa0c15584a10852) (w 0x1b7435782af1c66 0x4f40ae81ab1176 0x1a240008003075e 0x2e412080bf01de))) (q (q (w 0x5b4665413d9dfe 0x86e1438a970cfa 0x93c06e81a10fc5 0x5e4308860904a2) (w 0x15dc5f98b6302ca 0x171c479821b113e 0x1e743d1874f1382 0x18cc45388691616)) (q (w 0x22bc31586b70d22 0x1b74157894100b6 0x1abc23a4165875e 0x4f40d588bb02ca) (w 0x9040008003116e 0x2e405f80891dfe 0x60088689075e 0x2e7a001c7790609))))) (q (q (q (q (w 0x10c425240118b02 0x18d42a28414817f 0x458e413d8c66 0x3c243e240018d12) (w 0x6ae57c866082cb 0x4a104c2090701 0x185416a40138222 0x93e23f8cb68437)) (q (w 0x22ea028c2a700a1 0x23cc13582670f2e 0x1f2c558405180a2 0x914028826911e6) (w 0x413286890482 0x313a000c689163a 0x185c75840518c9a 0xa861ab85a88507))) (q (q (w 0x164c0288a7312a1 0x2d2028cd870d0a 0x15cc6b840b585be 0xbfe04c89c2855f) (w 0x259a19fc2df0a19 0x11343e943738ae6 0x11d62c7850888c7 0xf4c6dc8d8f0f5d)) (q (w 0x19643f087b48927 0xd8c02585be8a13 0x1ab435b84a08097 0x26a4027890e8a1b) (w 0x124c5bd4559854e 0x1da40c2860f107e 0x311436585190a26 0xddc67685730ad2)))) (q (q (q (w 0x258c53c8a6905d2 0x112c49f8847122e 0x124e288843b088e 0x14644ef81950f9d) (w 0x208c4e4877d0e52 0xba4332881b1042 0x240a2c7c3770c52 0x199441187291d92)) (q (w 0x2732249c4930b1e 0x10c62508431066a 0x21822c7c2451555 0x171e2c788a3048e) (w 0xe9c1e687b71cd5 0x109459d45e18142 0xcda212c0a10462 0x11c423084251d7a))) (q (q (w 0x36bc4684461874e 0x9bc46e45e39b96 0x1856378890f1182 0x187232ec20b0cb9) (w 0x1a261e68ebd1da2 0xfa348c9410d51 0xe9c344403f850a 0x8c4230842509fa)) (q (w 0x28423086db0142 0x23040ba88a2884b 0x16045774461920e 0x11240b287d28d13) (w 0x13c4604165828a 0x37b45978c108db7 0x19f2376c9c91412 0x29fc58546f1957e)))))) (q (q (q (q (q (w 0x1e5e1f98d668e43 0x1ed619683350b4d 0x3a3c22f858d17e9 0x34723dbc67f0cfa) (w 0x7dc0d947bb8812 0x1efc5db81f784ae 0x1ef61d38ebc84af 0x13c4b8800110f5)) (q (w 0xb2c6a38bf28f97 0x28cc485890708c2 0x12823e7c8c117d2 0x1374353812f18b2) (w 0x146428b85ad0b5e 0x193442088fd11f2 0x1c1439289df032e 0x2df43d782cd058e))) (q (q (w 0x25841cd82d305d2 0x129c31a83ff1206 0xddc484847f0d5e 0x6ba0cbc8a31216) (w 0x72c39f863f0c86 0x23042bd86cf0cce 0x8bc118826502fa 0x210447c83b5010e)) (q (w 0x1be404481328e7f 0x1b34479826518e6 0x21844e28a77045e 0x63c39f890f0332) (w 0xdec16689050326 0x23e44ef830515ee 0x1d1c1cd884111fa 0x18ac0c281830e0a)))) (q (q (q (w 0x274c4dd87b30e46 0x2e7469f89070f56 0x18a40c0823d0146 0x65c719413385d2) (w 0x241401e86af0327 0x218439f890f0332 0x8c00e8191032a 0x176c1cd83af0266)) (q (w 0x26ec0c281830e8e 0x34fc48387ab13a6 0x60411e80a3173a 0x4ce48482e90c52) (w 0x6564858df91469 0x347431b8ddb0055 0x30d41ff8af50162 0x394c5b6402b8332))) (q (q (w 0x64a0cbc2f3007a 0x23ec0cb86af1466 0x6542ed802b075e 0x299c0cc89050cbe) (w 0x64e2d787748057 0x656334844b0f11 0x18b20cbc5810cd9 0x464349466d970a)) (q (w 0x13a349c29d04a2 0x274c5ed458f8b1e 0x67c37f473f9376 0x8f400980a90302) (w 0x330428588c102da 0x241c064853f09be 0xddc16583011216 0xfb41fd8ccd11f6))))) (q (q (q (q (w 0xe6425a88fd07ce 0x240c162860f0c26 0x20bc2b98c848153 0x242448388a31216) (w 0x23ec60a8c350386 0x28c06480190602 0x210447e88f90152 0xdb438987df0112)) (q (w 0x278423f8453096a 0x183c481813f0f8a 0x2432054c7d5058a 0x2e4054819f8b8e) (w 0x208458783db1866 0x1744f080ff0232 0x2439f87c5096a 0x199441387230206))) (q (q (w 0x114c1dd813f16b6 0x1c7407240a98112 0x4641a0863f0f1a 0x40c65e87510cca) (w 0x1e84391882101fe 0x12d44f080a90f4e 0x23f447c873f0f8a 0x2a609f84530112)) (q (w 0x15ec07fc2790cd1 0x8fc1538bb28207 0x2d4c3198ee70a82 0x2444300863b0c16) (w 0x19943d589051d12 0x114c39f80a91762 0x70e0448cbd11ba 0x66c009860318f5)))) (q (q (q (w 0x1f144168c310192 0x3c2401187130e72 0x30c48183fb11f6 0x1d8431b8905027e) (w 0x16c2b9890b0a72 0x60431e80590cc2 0xa3c15282a314a2 0x2ac411d823d1222)) (q (w 0x5f448388a300f2 0x8bc11688c102da 0x2240e1826504f2 0x32f446e845311fa) (w 0x30e70988828027 0x230432f82790c2a 0x113406188dc8193 0x30e33186690c86))) (q (q (w 0x23741388d631105 0x30c13280c91dfa 0x24446ad89048187 0x30e6ba8aa90186) (w 0x32601e85751d89 0x112479287cf1211 0x8c4441828702da 0x23ec4828b15045e)) (q (w 0xffc481839b0d5e 0x3c920e1c0c91a3a 0x8fe223839b1a56 0xffc31a817b1bed) (w 0x5ee6ba823f1206 0x23043218efd11b9 0x37dc45189d50cd6 0x210447e88f90c6a))))))) (q (q (q (q (q (q (w 0x242a11fcd750596 0x208406185731092 0x240c1cd83b30f42 0x5ec484823f07fe) (w 0x1a140e1890f088e 0x23ec16589050192 0x37d469581d282f7 0x24446ba863d15fe)) (q (w 0x23ec049817b1ab6 0x66448741c3920e 0x241c049817b0386 0x18940cc803c82f7) (w 0x24242088d1d1222 0x37820e1c17b161a 0x3a942d98491031a 0x244448586251b56))) (q (q (w 0x2c344848d5b0c72 0x189401e418d9aea 0x16c0d4423f9222 0x2584583828f1282) (w 0x6a642088fd11f2 0xbac4818eaf0a2d 0x1b6404387771a82 0x220c32181a90462)) (q (w 0xb4477e8de711ba 0x13ac64288c102da 0x1f546758ea91bde 0x206c410874f1392) (w 0x1fac48585730186 0x35d40c68905047e 0x242426a81c3121e 0x5ec17c8b0d1146)))) (q (q (q (w 0x5ee42088f9120e 0x81c51f41a994ce 0x5f446041c38432 0x2d3c2b2857b0a1e) (w 0x23e416282c70386 0x3b4a103c84111fa 0x16bc24942199486 0x207c1d782070c7e)) (q (w 0x18a41cd88df0912 0xddc48182e90432 0x284a103c8a3088e 0x242426f85290d3a) (w 0x5ec3198df7040e 0x24440d482f311f6 0x81e6ba89030236 0x2d3c02f84db0385))) (q (q (w 0x3654460405f86ee 0x1224163805f0af6 0xba440f88df0432 0x228c484896106ee) (w 0x81c29f85351216 0x23f447c89030736 0x111c6ba817b1082 0x17e48281a911f6)) (q (w 0x81e4608c871db9 0xe6410ccedf0461 0x28bc256847f07ca 0x220c3218cbd104a) (w 0x3bf40be8de711ba 0x14fc4858377040e 0x23c431b88a305ea 0x6a447d805f07fe))))) (q (q (q (q (w 0x35d40bd8905088e 0xba4099851880bf 0x1a3c23f87e71206 0x206c41189c91412) (w 0x18f43128d751762 0x14bc48585b31146 0x23ec6ad89111212 0x17c2468cdb05ea)) (q (w 0x5f46f3413382f6 0x321c2bd8cf88353 0x114c44181a91182 0x18f445185b30266) (w 0x14bc48889091216 0x35d402f8d5b091a 0xac487405f82f6 0x322015c17b00be))) (q (q (w 0x240404f87bb0332 0x12240e1405f8056 0x370c5dc82c9169e 0x183c58688fb06ee) (w 0x13b463589090c06 0x228c2268def1d2a 0x8c4441890302da 0x1f5451784251e62)) (q (w 0x206c410882515d6 0x37dc48385730186 0x32434289d102b6 0x210447e88f9120a) (w 0xac4808409013e 0x30e02f890f1aea 0x228c483818d0a99 0x27c4e8823102b6)))) (q (q (q (w 0x243c01589010812 0x198202fc0c300be 0x46c6fb40c39696 0x20fc67140c99cda) (w 0x24ac482805b088a 0x210447c8131098a 0xecc23b8d6e8267 0x4cc0848437097e)) (q (w 0x72c01881a1034e 0x1d243d08a2f14ea 0x209c41088250c86 0x220c13f8e1b11ba) (w 0x2041d6857b1c22 0x197c0be88c1190e 0x8c40b6805f10c2 0x20c1cc861b0c5e))) (q (q (w 0x8bc13289010192 0x1bcc2478ace8213 0xcec02e8bfb0dde 0x3aa43b88c8503ca) (w 0x29d466e81cb09e6 0x2bac3a487d519f2 0x206c41388210c86 0x386c4608c8711ba)) (q (w 0x38444418cd304fe 0x32408489070ae6 0x210447e88f91202 0x8c40b6805f10c2) (w 0x228c1cc822f04ca 0x33ac4514109874e 0x28c46083d50c1e 0xa3c441823b19a6)))))) (q (q (q (q (q (w 0x1f545178e9b179a 0x20844128aeb1412 0x121c02f88611036 0x2dd45468d0c8267) (w 0x34d4118417b8266 0x18720c6c17d0b2e 0x1ec427d8bf5085a 0x1f0c5e641998b0e)) (q (w 0x17841748883036a 0x141c54f86171212 0x66624383cd0332 0x1de2103c65b0fe1) (w 0x6d61748305036a 0x80c0de829d147d 0x112c0cd89d31b5e 0x1dfc1ea86130cca))) (q (q (w 0x16c051873b13a6 0x8ec41a882d1066 0x60420b8cef00b2 0xb7c2d685cb1776) (w 0x242456f85290a5a 0x2374146809d036a 0xb1427e861d040e 0x5b413281990046)) (q (w 0x8bc08484871146 0x23044818ec50462 0x3ab46d9809911f6 0x23f447c8c93031a) (w 0x39b402f88611082 0x37dc31e86bb0d6a 0x242c29f86371bf2 0x240c35a8f54813b)))) (q (q (q (w 0xa3430a8df90192 0x4ca064c90b0d76 0x14e46d989031d8a 0x20843ea8ad51212) (w 0x8c42c08a8d02da 0x240404e80a1120e 0x37dc7368df90192 0xa3430a88c10d6a)) (q (w 0x327a064c90b0d76 0x37e473689010152 0x1aec30a8a1b0213 0x220a064c0c91216) (w 0x424054813384fe 0x3247368df91202 0x240a084c05f10c2 0x28bc4fe80b7816e))) (q (q (w 0x2744838a8d104a 0x324c441844d027e 0x1aec6fc81090282 0x3244608df71cda) (w 0x242c35a805f10c2 0x37e44608d0f1bea 0x1e8441080128193 0x3b1473340139c9a)) (q (w 0x4c47d83fb1206 0x8ec528828f1dde 0x241c226813f00f2 0x286c33888831202) (w 0x218431e8cd3045e 0x1aec67b826500be 0x334c06440138d6a 0x28a424380b68213))))) (q (q (q (q (w 0x18f435d809d1926 0x2a4480813f089a 0x32400981091106 0x21846fc8e6d1bee) (w 0x37d448586b500be 0x220c13880a88027 0x2de0098632813b 0x3264858761138d)) (q (w 0x4c485805f0279 0x4f600986348213 0x10520c6cb1b1615 0x18cc29c805f1b7a) (w 0xbe4064813d0132 0x2da064c0131216 0x23ec09ec90b0a8a 0x1f1c4fe40c98192))) (q (q (w 0x6d62df85148333 0x14629f80511471 0x334c1328e731181 0x275c7268883045e) (w 0x13bc79287d90c16 0x23ec26a82cb0192 0x2404223805f10c2 0x80e5f3890a837b)) (q (w 0x3741ec89f50241 0x195c35241218912 0xe2c65b85f317ea 0x81e02c82ad00ee) (w 0x81c154817b1221 0x9f4218815d121e 0x334c14381d503b2 0x4ac0bf83a7005e)))) (q (q (q (w 0x240c4b0853f120e 0x4ae482826500be 0x121c0fe86ab1221 0x2d8411c818b08fe) (w 0x241c48281090256 0x8bc4b0890b0a7e 0x240c064823114a2 0x80c47d80b71212)) (q (w 0x100450a89008213 0xba452880a30212 0x2424451890312c2 0x2dc29f89070406) (w 0x3932084c8fb1216 0x243c3ec8c7313ae 0x8bc0b681bd09de 0x218426a80c90462))) (q (q (w 0x23ec48082cb00be 0x42452283f7120a 0x242c05b853f120e 0x4f431a82031212) (w 0x3262e48b80816f 0x2ac2009c013016d 0x360448140b78162 0x4c48482f51ca2)) (q (w 0x150c482891111f6 0x2fd2084c6370a6a 0x163427f867915ba 0x42668e81088257) (w 0x19ec3db859f0255 0x42423286bd02c6 0xddc74441098c6e 0x4ae2f385eb0b66))))))))) (q (q (q (q (q (q (q (q (w 0x4f62da81850a31 0x58e1cc8b830479 0x160c0e7834509e5 0x62e32a85d082f7) (w 0x2aea0dec5ad1a9d 0x272c56a42038c9a 0x160472f42078e9a 0x2b3406e8a8e847f)) (q (w 0x3cda06ec64904a2 0x1134081423f847e 0x1843a887888547 0x4c48642a59b5e) (w 0xd066be84ec85d7 0x2841c5c3f51e61 0x188c212803c87cf 0x171c25383e71206))) (q (q (w 0x187c01e85c687cf 0x284a1f6c4a71222 0xfb42e3821f1282 0x32c210fc90b11f6) (w 0x87e487821f0ae6 0x26bc3d187091bcd 0x2e40b8880b0c5a 0x241c2e3844701de)) (q (w 0x210447c821f0466 0x5c648783e71202 0x87e042828f1419 0x2ac1d58bd30e9e) (w 0x181c311881b1206 0x18543218f2f0cca 0x171c04d8e1311ba 0x5c41f38901088e)))) (q (q (q (w 0x1d5413d4171921e 0xecc675866905a2 0x202c4dd8a6f13a6 0x182c31f86410c5a) (w 0x8aa119cd7d0c02 0x198441087d51d46 0x23e4125827f0466 0x171c04d80ef11fa)) (q (w 0x240422381711afa 0x23ea119c90f07ce 0x240c6738f3107fa 0x208431187a10faa) (w 0x237432186611cfa 0xf9c48084470466 0x171c04d8171121e 0x8ec1d5821e8467))) (q (q (w 0x39f45c386071206 0x2084500881b0e9e 0x2ac22386430cc2 0x243c46e81a90c2a) (w 0x26c0b883e71202 0x384c11989070b8e 0x274c57d41718b8e 0x15cc275421f94de)) (q (w 0x29bc0ba86888467 0xa9c509427b93a6 0xf9e3ea823285a3 0x22d4696824110e5) (w 0xa740b043ed9212 0xa7604c8cfc82c3 0x66220bc0930dc5 0x392472641998f42))))) (q (q (q (q (w 0x11161fd86348863 0xcaa23bc72117e5 0x15ec40c432b84de 0x190421d8660891b) (w 0x124e3588a94891f 0xf2225fc15b13a1 0x72a262c3a307ea 0xff45d044fb834e)) (q (w 0x118e0a2846289fb 0x6aa27fc4471511 0xcaa0d5c8250fb2 0x7e412e450f8c86) (w 0xd2297c6590d4e 0x15cc2f2454d8002 0x161621f85848aeb 0xeca2e8c5870be9))) (q (q (w 0x111c54285e19156 0x28cc1f645f38596 0x14e629c83ec8c73 0xbd2299c53307d9) (w 0x144417b42f58a22 0x137e26f83ec85ef 0x1392271c4e307d9 0x14741f644e58a22)) (q (w 0x148e29183ec8a3b 0xfb228dc51b07d9 0x17241f645258a4a 0x14a629483ec8b93) (w 0xfb2296c52d07d9 0x14c41f6452b8a56 0x175628885d48a63 0xfb229dc53b07d9)))) (q (q (q (w 0x14f41f645378a6e 0x152628885488a7b 0x151a29ac53507d9 0x170c1f645478a22) (w 0x173e2e783ec8b87 0xfb22e9c5d307d9 0x172c1f6451f8a3e 0xbc617883ec8b97)) (q (w 0xfb2290c52107d9 0x6241f645278a4e 0x190657283ec8313 0xfb232dc511138d) (w 0x1efc1f64679982e 0x1b8e5f883ec8d13 0xfb2379cc9d07d9 0x144460c46ff98c6))) (q (q (w 0x1c4e5c983ec8e13 0xfb2390c8f107d9 0x36fc1f647479b6e 0x1d566dd83ec8ea3) (w 0xfb23b0cc1507d9 0x2f641f64775953e 0x1ede40283ec8eef 0xfb23dfcddd07d9)) (q (w 0xf8c1f647cf975a 0x49e288812687c7 0xfb23efc84507d9 0x2fa41f647e1999e) (w 0x1f9e77183ec8fc7 0x25523f8c51116d9 0x144446948058a22 0x20b62888ece903f)))))) (q (q (q (q (q (w 0xfb2417c51112c1 0x35741f648339d9a 0x211672983ec906b 0xc4a406c80d07d9) (w 0xef41f643138a22 0xc3e288830e877b 0xc6a425ca2507d9 0x23841f6431b8a22)) (q (w 0x21a656f83ec909f 0x39a12ac25507d9 0x14446de40e78a22 0x212642483ec90e7) (w 0xfb2194c32907d9 0xd2c1f642ed85da 0x20c628888308697 0xfb244ac5111899))) (q (q (w 0x2c341f6425784ae 0x22d65f383ec9157 0x53a064c0c907d9 0x183c061414f8a22) (w 0xb2c2b985f30c16 0x10141e540c3888e 0x122c08984ae87db 0xdce1b9896a8227)) (q (w 0x142e26f85350a15 0xfae1ff83eb0c69 0x1ec206ec26d01b9 0x14461d3826d8132) (w 0x141a2f9c01f16d1 0x16216dc2db0a86 0x170c2b147b18fce 0x18b23f3c64f09c6)))) (q (q (q (w 0x1a921c1c2130706 0x137c30e48c98b92 0x21bc6bb898891a7 0x2412470c9650002) (w 0x5d45f948e59852 0x34bc22f88e091d3 0xa1c1018e910cfa 0x2624373898b0372)) (q (w 0x261c482804f15e6 0x3ec44848e191ca 0x10dc1338c55039e 0x275c53b83b3001e) (w 0x1f6c3ec80870e92 0x1b9c0ba88e908ee 0x238446782130aee 0x2c144b9839b130a))) (q (q (w 0x104449882cb1312 0x21bc0278af30c6a 0x23944c389050002 0x3ee4c089651162) (w 0x2744448cc2710dd 0x24140278af301f6 0x259207dc8e5130e 0x3ec033800105fe)) (q (w 0x241402789890dce 0x1a9217fc8e5130e 0x11fc470c4930bda 0x3c9469f8d6d086e) (w 0x24c44a482e90736 0x37c43f1897312ca 0x21bc58287bb1542 0x22c4467817505fe))))) (q (q (q (q (w 0x262c4c080fb00ce 0x13c57989890dce 0x3ee4728987120a 0x3ec17fcf330c71) (w 0x261c482804f15e6 0x3ee482889111ca 0x7423ddcc271209 0x13c4c541d1841e)) (q (w 0x114c48a83da9123 0x1a7476c803c9163 0xffc29480ab0476 0x18e429a84df1d26) (w 0xf63dd886f0e42 0x18ac7368dd91121 0x83c2d98a1c9123 0xf2467c63d0af6))) (q (q (w 0xf63dd886f1e66 0x26144488f331169 0x21ba448c7bb10de 0x20a2472c7bb1e66) (w 0x190c0e989650812 0x3ec0bf827d001e 0x2604114816d04ca 0x22ac4988891007a)) (q (w 0x292c3dd886f11ca 0x21bc53187bb10de 0x7ac2df403d8f76 0xffc19e83ea81f7) (w 0x18b413d880a867b 0x190c40e832a8f77 0x207660f82388657 0xb2c1dc860f0465)))) (q (q (q (w 0x18244e082328773 0x3a4c39048298f46 0xf4258486f908a 0x12c634684ae807b) (w 0x117c1e08adb1cb9 0x2ca468b853f08de 0xdbc22584b48783 0x6566e5819486df)) (q (w 0x144a448cdfd12d5 0xf4a472c35f06c6 0xd841af8b8714fa 0x23c6000893e91df) (w 0x27241e9860f11c9 0xc1c3bc88ff95d6 0xd841af835d0046 0x242602788fc920b))) (q (q (w 0x255c35b891592be 0x246626a87dc922f 0xf4223839b11bd 0xd741ff840f1286) (w 0x23f248dc36106be 0x52447e491d8002 0x23b61cd88ec923f 0xf2497c51f0471)) (q (w 0x247c602440b8816 0x245c01e877d0f8e 0x85c62b49178c56 0x18b44758302923f) (w 0x24c6478886691d7 0x1bfa49ac54d127d 0x170c57049478b3e 0x1ade35b803c9293))))))) (q (q (q (q (q (q (w 0xf235ec6bd0079 0xfdc01e44018802 0x1ace359803c87ef 0xf235fc6bf0079) (w 0x119401e440f881e 0x100e201803c88cb 0xf2360c6c10079 0x11b401e44b7896e)) (q (w 0x55e0ab803c88db 0xf2233c4670079 0x11a401e46b98d72 0x11ae235803c88d3) (w 0xf21c3c3870079 0x125c01e44998932 0x127624e803c892f 0xf225cc4b90079))) (q (q (w 0xe3401e44bb8976 0xe3e1c7803c871b 0xf21c9c3930079 0x12f401e43898712) (w 0x130e261803c897b 0xf2260c4c10079 0xfe401e440d881a 0xfbe1f7803c87f3)) (q (w 0xf222cc4590079 0x117401e445b88b6 0x54e0a9803c88bb 0xf20acc1590079) (w 0x131c01e44d189a2 0x132e265803c898f 0xf2266c4cd0079 0x133c01e44c98992)))) (q (q (q (w 0x128625384a0807b 0xe520aec4a702b9 0x129c1cb4395894e 0x133e25386c6872f) (w 0x11e220ac4a70829 0x129c23d4479894e 0x104e253841288f7 0xad2253c4a70d89)) (q (w 0x1aec02842b5870a 0xe16153850880a3 0x18e2199c6290665 0x189446745098d5e) (w 0x14602883c08d8b 0x3caa05ac32d0169 0x19243494015802a 0x6ae2b981aa8783))) (q (q (w 0x3ca090c1370241 0x18a407b40f38c4a 0x4de22d833681ef 0x2a94433840511e1) (w 0x13c29e895f14d6 0x22a2349c8fd12ae 0x233e47e86c78486 0x90c05746938d26)) (q (w 0x2be45488fd0d26 0x326a478c24311f9 0x4433494d8c72 0x298c433494f91fa) (w 0x286c49f49518002 0x23f24a8c8fd12a2 0x8c66b4955848a 0x1f8c4a988a90cba))))) (q (q (q (q (w 0xa1c463895512ae 0x1a4c494895111fa 0x25862008634918f 0x250c224839b11e9) (w 0x2c1449f840f1296 0x1abc4e886350c72 0xd7c1ae86c712ae 0x1bec47e80af12be)) (q (w 0x11c18f83230512 0x254419280450092 0x231c43386931252 0xd7c1ae88ec815f) (w 0xd7c47f469386c2 0x1a92463c62906c2 0x2bac78845f18be2 0x103c200893091db))) (q (q (w 0x1b1c4ab86bd0c6a 0x231c78848f591fa 0x23fe4a180af0c52 0x255c35d890900a1) (w 0xd7c6b6490991fe 0x34cc4ab493186c2 0x2744433495191fe 0x151449488a9120a)) (q (w 0x1dfc498893f12a2 0x252c26a88e50fca 0x1aec05789430c52 0x257a498c8ff12ae) (w 0x242447e89351be2 0x23fc4ab89310a7e 0x255c6f889149213 0x3b2447e493191fe)))) (q (q (q (w 0x22a449488c70fea 0x250c05783630a86 0x254c47f895711ea 0x23f2463c9311212) (w 0x24244a988a9123e 0x135447289c90fea 0x250c31488c71296 0x32ac43340af815e)) (q (w 0xd742228b051252 0x231e35780af06be 0x2914433891d127d 0x255c05786bb160a) (w 0x17a460688c6815f 0xd74027821712be 0x255c057895306c6 0x22a447888a911fa))) (q (q (w 0x231e1fb8634815f 0x32da09bc469026d 0x1cc26348f58932 0x255443340738996) (w 0xd742b9891891ff 0x2bc4ad836306be 0x14dc26f8ac49213 0x24764b089569233)) (q (w 0x247e18380231151 0x24c61d284590e2d 0x2472472c4d511c9 0x1adc48a48cf919e) (w 0x233c363891592ae 0xd742ba46c791fa 0x233e057895b06c6 0xb1416e88eb1251)))))) (q (q (q (q (q (w 0x250a475c35f06ba 0xf341cc83a307a6 0x10dc22688890142 0x204c5758a2f095a) (w 0xd7c1ae862d1012 0x2bc4ad86c706c2 0x233a475c8eb123b 0xe64477466d8cda)) (q (w 0xc2c05089430792 0x14ec3f088890eee 0x24a421b844d0b92 0x38ec18184ad12be) (w 0x28243958a2f11ca 0x18b440488131392 0xd841b1835f06ba 0x252c057895b0d8e))) (q (q (w 0xc2e48e82c511d6 0xbc43aa8ba705b1 0xc2c33689528eab 0x1412185c8eb1296) (w 0x2392282c3f10eaa 0x19b44a98505029a 0x15418588eb1296 0x156185861b07e2)) (q (w 0x329c52c82610f85 0x2544f58437085e 0x1b1c1b0835f080e 0x239427182d911fe) (w 0x250c48e8f111392 0xc2c475894b00aa 0x204c1628d0280ab 0x154494862d123a)))) (q (q (q (w 0x23f202ac35f06ba 0x256c1b080959d3a 0x257c21286fb015e 0x11402a86010c3e) (w 0xc8c18f8049008e 0x18da02ac6c7064a 0x90447e414d8a7a 0x180467642619152)) (q (w 0x324c4a985731212 0x22ac13284bf1296 0xd74130886714c6 0x255c057895b06c6) (w 0x222c4a9426180aa 0x256c1b1835d0a72 0x257a16cc601015e 0x1544ab86271092))) (q (q (w 0xc2c6d980e88617 0xc7c0248047008a 0x1544ab83250646 0xd8c1ae888a8617) (w 0x141630080af12b6 0x1544ab82d90615 0x3a216cc50512a6 0x257c35a8629148a)) (q (w 0x14144a982d90c4a 0xc7c0248047008a 0x1544ab83250646 0x109404a86fa85b3) (w 0x1141b0862512be 0xc8c18f8049008e 0x1b1c057895b064a 0x36cc4ab40958c02))))) (q (q (q (q (w 0x1a6430e430b80aa 0x14a44af8633074e 0xc2c4a182f30c4e 0x326c04a84df0a6a) (w 0x124023804505b2 0x255c1928323063e 0x25614c826100aa 0xd7418389171489)) (q (w 0x24a402a895706be 0x984494802304c2 0x329a14cc8671152 0xf2c21b82c51ad2) (w 0xd7414c809f098a 0x98449486c706be 0x1544ab83f30746 0x27c2048d188533))) (q (q (w 0x2dec4ae88de85b3 0x27c25f82d90732 0xd841af835d0812 0x250c04a805512ae) (w 0x1b1c13089290532 0x252c3fc857485b3 0x14e429a877d12a6 0x22a40118905060e)) (q (w 0x256c1b1835f06ba 0x25402a8957015e 0x98449482991286 0x247a04ac2d910ce) (w 0x254319891706ba 0x1544ab82d910ce 0x1561af82611252 0x2414433891b0c69)))) (q (q (q (w 0x15449f80af12b6 0x22d42b98952812b 0xb2c301862918a6 0x24fc1af835d0d26) (w 0x986057895b00aa 0x254c4a586291211 0x18cc2a285430a7a 0x328214cc4451286)) (q (w 0x24242b986011442 0x150c29e89531296 0xa6448a84470a8a 0x24fc057895b0c56) (w 0x29ac4a7429980aa 0xa6614c8055127e 0x2d7433280871875 0x329c3e289bb13a6))) (q (q (w 0x256c02a893f088e 0xb663028601015e 0x250c31482611299 0xb6448a863507ee) (w 0xc7c0248047008a 0x24a431583250646 0x231c07442d98532 0x124023804504c2)) (q (w 0x24a41928323063e 0xfdc07442618532 0x11c0228635012a 0xc94191831f0092) (w 0x253416c82991252 0x124023804504c2 0x22a41928323063e 0x2c140118866808b)))))))) (q (q (q (q (q (q (w 0x2bac3be82c1060e 0x111c65387c30f8e 0xd7c1ae88a9008a 0x15449f80af12b6) (w 0x11616c82991252 0x1ad447e8ec912a5 0x2824394875312be 0x329c45487c30f92)) (q (w 0xb640228915088e 0xd8c31582991252 0x15449f80af12b6 0x1144788956808b) (w 0x187c79740459152 0x3d434740478c7a 0x19a40b68b948093 0x19443278eb480ab))) (q (q (w 0x177c2378ae6812b 0x194430c864f05be 0x91c0498860815f 0x153445140e98486) (w 0x22b407480af137e 0x3a611880e9015e 0x18e207ac65b0461 0x243411680f50cde)) (q (w 0x3a64df80e9009e 0x1342130ca6310e9 0xfe42524299870e 0x1341c484cd09a2) (w 0xb660228b5e8583 0x1b5a185c04508a9 0x1143c4431f808a 0xc9602286f88647)))) (q (q (q (w 0x1c021aec0450df9 0x1143c6435f808a 0xd8e022878e86c3 0x1b2a1c4c0450da9) (w 0x1145fd4399808a 0x1316022879a88ab 0xd22282c045147d 0x11414d4349808a)) (q (w 0x15d6022866a8537 0x1bba300c04513c5 0x1146aa466b808a 0x1a3e02286e08cdb) (w 0x3612349c0450da5 0x11416146c7808a 0x1b2e02289b68587 0x372369c0450e29))) (q (q (w 0x1140e140dd808a 0xa9602282a48387 0x26fa022c0450329 0x153445641958bde) (w 0x26fc05781950dab 0x1b5e79985c6832b 0x3b2370c195121a 0x24c042823b0ee6)) (q (w 0x1bfc2e380ab162a 0x18640ca890d0dc2 0x194419b80950ca6 0x185c16d41958c9e) (w 0x18d216dc195012a 0xb6c19b4653881e 0x240216dc6510c9e 0x18ac4df8039015e))))) (q (q (q (q (w 0x322c28c46e1832a 0x1bbe17489c90eba 0x2fc02080690999 0x6041b68e3d06b2) (w 0x1cdc3bc819b13be 0x394431985030dde 0x240c33786730512 0x16cc32d8709045e)) (q (w 0x2540b6864d0c4a 0x321c3278651066e 0x2184011801302fa 0x3a416d88fb0056) (w 0x65431589bf0072 0xf8c31b40418dc2 0x1e0c39d819b0302 0xb9c17982c5060a))) (q (q (w 0x10429a88450a0e 0x176c64388610046 0x1b84009802b11f6 0x5b4057864d0c2e) (w 0x18ac4df8039012a 0x3a416d817d032a 0x18ac4df80391146 0x1b3c18f402b832a)) (q (w 0xf6400d84890073 0xddc395877f13be 0x102c580401b85d2 0x1a60c2883e8083) (w 0x13c4b68a570ca5 0x2be3b68322812b 0x268a05fc5c30ba1 0x1dd446d85330af6)))) (q (q (q (w 0xb142b2808712b2 0x290c334873f11ee 0xcda074c9d309fe 0x163416dc61d075a) (w 0x1d7c50543598056 0x111c70980e9113a 0x1dcc0fd89a9055a 0x99436086bb051e)) (q (w 0x21bc055823b047a 0x22ac0498a630c72 0x25c448887cb0416 0x18ac79988bd134e) (w 0xffc58140e9897e 0x14e43d086370766 0x16043348b9f1042 0x1b0435d84491352))) (q (q (w 0x1f5447443e38596 0x114c0818821117a 0x84c2bb8c3d15e6 0xf8e13983e31346) (w 0xf8c44e809b0461 0x111c0b68d508ba3 0x19be2c082cb0ba2 0x28ac29c8f371179)) (q (w 0x20843ea866f12e2 0x26a42c086430cc6 0x19be13386c10d76 0x23da339cb15094d) (w 0x5b470981d30c86 0x38341f185d1113a 0x17441e289708ba3 0x26544d181b915e6)))))) (q (q (q (q (q (w 0x382c11843c5927a 0x102433b83cf058a 0xf8c4b88a63013e 0x19cc3fb889d14de) (w 0x15dc1e284a7100e 0xf164ca893d1346 0x14e445e87d51e6d 0x25c43348a2b1042)) (q (w 0x384c44e83e3089a 0x26a447b8e0d0b02 0xf1436086bb0cde 0x3a41e2c93d132a) (w 0x1edc31c817d11b6 0x1872074c4bf1e66 0xfe479443e389a6 0x19be12189008ba3))) (q (q (w 0xbca339c2891119 0x17e235dc40b07ee 0x323a2fcc5ff0d3a 0x1a9465b8baf0cae) (w 0x323a370c6ab1282 0x22b2377c59d0b16 0x91401a46f98486 0x6543c246fb809e)) (q (w 0x1bf63738798832b 0xc4c75c85230c39 0x20c03f827d0cb2 0x1a8c13e865904be) (w 0x1be44b643139702 0x1bfe2fb89708a47 0x1aa2189c3131202 0x1bfc32c8313054e)))) (q (q (q (w 0x19bc45643139202 0x11fc74e84968dff 0x17b402789710dc2 0x334c3198901111a) (w 0x190c37786ff12da 0x21aa2f6c31311ce 0x24b452d86ef868e 0x254377470188c6)) (q (w 0x334c31a888d0e02 0x209451786f912da 0x190c2f6896b0cc6 0x240418988e704d6) (w 0x198e6bb896e8bdb 0x32421f1c3e309d9 0x25b2331c8ad0cc6 0x1c062f686630c66))) (q (q (w 0x1a9469b84e50a35 0x13c480471592e2 0x10a42d087150ea7 0xa1c328867f0856) (w 0x1c042d28591191e 0x17b433185ed12de 0x16961438a368b43 0x2b522f6c377144d)) (q (w 0x1f544b3874d031e 0x208451a88b51392 0xddc334896b1036 0x24b44468a27089a) (w 0x25452d8cd312c6 0x22b4120886b160a 0x169431a896f04d6 0x239c480804f12e2))))) (q (q (w 0x1bfc4b685a10626 0x16863158752831f 0x16944b78a1706e5 0x63c2b285a112e2) (w 0x51451884628cc7 0x18ac120886b012a 0x21aa231c21712de 0x8ec06687018482)) (q (w 0x150c4968463051e 0x22b431986350462 0x9ac3318285111a 0x25bc1b9817d1202) (w 0x25ac2d089710b4a 0x63c2b2831311ce 0x19b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1855523183349235720),(7,16711630906),(8,309516143387879344213357723693),(9,16711024704),(10,2435177405305369935876),(11,1612353544697692167),(13,321026691471165795757430551742639771259846994690179078),(18,812168457568843949980946464772),(19,17114292381),(21,16980599013),(26,116556755902488),(28,19948973277235043740205060),(30,9445732883617782431840),(31,8117346603139205333137),(32,1153058409174081632),(34,8032775075258835191486012535095356),(35,572025880273715260),(36,4686022500405138538590),(37,311994743918519630106273644550),(39,8523808833),(40,77380587629366377950388350),(42,14020192097490835308581),(43,9482747978302399094932),(44,11678236816),(47,16711360576),(48,14020088492707092594733),(50,8523522113),(51,1139548161390289069),(52,144296839352552605758951502419591453343750),(53,118757524684948),(57,9445732885817342435424),(58,77380144857966264442298513),(71,19948530528352378747404292),(74,7822108603972978376769),(78,47152719087884862596014105),(83,152834129723415),(84,37782510914148618087931929),(87,1463728159052103746),(90,72846414752968926645887181),(91,140202162479257),(95,77380144844453266335596646),(97,4612194980717128228937),(98,9150616453602135777341),(100,1153061708514156646),(101,13134545706773861965860),(102,9445854494002129510484),(103,119307817427097),(110,3501389870579092290673567386909221339546042372),(115,104466222637159),(116,76775977055511936049856577),(117,9445872513898533003451),(121,4686017986908295716937),(122,1343591),(123,15237474531176885141577),(124,38387859416308402191056955),(125,13503584177088541573183),(126,5760474216501333891119185895047188),(127,14020088505352482824221),(129,14020088508101261893661),(130,139104060407995),(131,13577312605488040771629),(132,9335174023512827011136),(134,8117522257818525302908),(135,2292152471272627305893066048929821),(136,1585320401322631191),(137,945892580172179116144766713887),(138,15237582615369187237914),(139,77380144857966262831390878),(141,4686035998007800537148),(144,2393564519895237873843224539537430),(146,9298190421031528144920),(147,11476983911),(149,7464563110583809123090600611545136),(153,103916398706716),(154,13577312605488040910893),(155,139103926198368),(158,108203214796074094030086185),(160,14295720093),(161,1062181872851422762905601449992),(166,136903694819430),(167,125359560679527),(169,88521357598816),(171,88521223381088),(172,88520954880096),(173,1157562008801550489),(174,88521156264033),(175,9224444023324234522794),(176,945881095376780154737839562781),(177,12618523297206093144134),(178,279804977834492407918379696157),(181,15237474508084322050083),(184,9297866144818074746921),(189,881503981134250965965486792740),(195,1324083581899038754),(196,11745419366),(197,1153061708111528111),(198,250093509828343688874929979412),(199,1153038064450109524),(201,13208400243661657137222),(202,9445872512800632119516),(203,309521885785499995703800602660),(204,12581251468755078930464),(207,16644243520),(212,125905692500121),(213,15790975939177983213604),(216,8412616112100734443564),(218,60819442221794565827503517661886005286),(219,128655344099495),(222,15238087030073130238022),(223,13134644785966536564804),(225,2292174755704602402217194485432326),(232,38388006967746290453422121),(233,309521886228262385869476298788),(235,1540199),(238,14093884494345543311407),(240,136349642924073),(249,109955995148313),(251,105016045437099),(252,16040427691),(257,1148557009912299708),(259,32644797613785567904186404),(260,831920189951852135087438422032),(262,742796666782169733297973993489),(266,14056950456756967358486),(268,49570570839707961329860668),(269,567644824232700796430320122344783795740676),(270,132503030833310),(271,126035128867287810118746148),(273,16107577516),(274,38387305919409498479984711),(281,13134644792563807830084),(287,309521885859327508242703425577),(292,1116976828280832028),(295,1153061708514549855),(298,9408961006405405950054),(299,77380661357792576413204582),(301,855786189553614872),(304,131954012717080),(310,130306423800013),(317,15385147562956551462953),(321,77078282319927483605622948),(325,15975632544290010636324),(331,103907741466652),(332,77380144776890474221011040),(333,500916747894234213338466006974054342574086),(334,124809067012292),(336,9298240007368016109740),(337,14020088508101597437981),(338,119697676230340994650308653),(343,309519165702428374188352053273),(345,1157565308677783592),(346,9445818464106740031689),(347,9150323734470032105530),(348,107598419790827508229087277),(352,5192925798573748384256781867688032),(353,881443836668892269340048539652),(360,17114292377),(361,12618036868861838139465),(362,11953940561512800755716),(363,11953940565911115702276),(364,3800475185030400884740),(365,137454658797772),(367,1053968221517553861),(370,125359158362309),(373,8053981248),(374,9408979020804519182438),(375,37783433377473435439431728),(376,118210990497894),(377,14362935495),(378,13423403111),(379,14362927207),(383,140754200338585),(389,119697676230353639034028061),(390,16980074649),(391,128106460422247),(392,70428046519326764671738004),(393,1153038065390166100),(394,7379400247656378327068),(397,130307430572135),(398,4685981958111746170921),(399,1783450743219552262),(401,1783483732595408962),(402,1765436344710070278),(404,77380587633865029775368294),(405,4612231018861069557805),(408,11611119769),(409,12618036868861838114889),(411,15705260236),(414,9408960999807598002329),(415,71335257464938191491080356),(416,107599010176715359255232548),(417,1531270608053706772),(419,116553870221337),(420,14610393299268996825094),(421,9445881521093827756134),(424,9445818464106941358256),(426,8560320698774942449828),(428,1139541013222408396),(429,29319919473868721944264712),(430,1805968741356404742),(431,1841997538375368710),(432,1837526928123854914),(433,1769972933713297474),(434,309521886523486867637536563285),(435,12987016787981905403921),(436,99136086636484344456749124),(437,37783433332437438158970921),(439,12987070831176427577376),(447,12396644407632368042000),(448,12396716465226405969936),(449,299617156987997586809267003424),(450,1153061704890155162),(451,132505178579040),(452,1806001730732261442),(453,118211795427476),(454,132505178546272),(455,114912455172192),(456,1148557009912447166),(457,132505178087520),(458,1080978823225868385),(459,941364485729419361),(460,1751958535203815490),(464,1824007332880351315),(468,15053110669932885622814),(472,13134536690778379681813),(475,136352193511448),(476,7221379655909810011544118534676500),(478,1139532216323973222),(479,1153060609002799277),(480,945881095376874730880709836831),(481,103916398542876),(482,5213208216942481159246416586481709),(483,70730277996751719241498825),(493,12544348967910376710169),(497,13135207795844012875812),(499,15532721522146049540164),(501,1148554808607162521),(502,9187437930890198024340),(503,119311441764448),(507,136903762042976),(508,119311441272928),(512,136903762026592),(513,119311307055200),(517,136903761928288),(518,119310501748832),(519,136903761535072),(521,9150562459341049888865),(522,8006850814871858249825),(523,10738671752),(530,17114505373),(531,124826092304153396034289690),(536,267425577441638605167442239513),(546,140754200223945),(554,27404360062709431466254141568975897514718521327620),(556,121510733455456),(557,139103053766752),(558,121510732996704),(560,125355868815397),(562,139103053717600),(563,121510330343520),(564,139103053652064),(565,121509793472608),(566,139103053258848),(569,139104932765849),(570,1058473471150235812),(571,279804977465557526442846486548),(572,8154442781860312612961),(573,9298154428527721807969),(574,2292152471272627305893065981820957),(582,13577366650331427348521),(583,1711436585126076507),(584,14020097521898996146236),(585,1148557009375559900),(586,12913288357382577635358),(587,140202699612256),(588,140202699579488),(589,1612353545167495235),(590,140202699120736),(591,1148548761561784510),(592,1004422578033639521),(593,1531292598890307652),(594,1144036915530088606),(595,1157564759124344929),(597,38388006967749042118295600),(600,106390158099034980726857760),(603,122610379333728),(604,122610379268192),(605,122610378874976),(606,121510599204960),(607,136904567333017),(608,141302076940384),(609,121510061940832),(610,4605269960899894192796785007406351595700535300),(611,9445732885817342951520),(612,8191345279406278180960),(613,9445732885817342558304),(614,9445732885816805687392),(615,1157564758855909473),(616,9445723876418527690848),(623,15369789542),(625,15772442726),(626,128658163130471),(632,1603406818917769252),(637,742796668516231240117492490276),(638,968384431541919880),(639,14020088499304699232315),(642,262470491963644309505084358662),(644,1148557009912373350),(645,1121522214451314790),(646,5213210693125566119334245354160286),(647,1711436585461309485),(648,15906545869),(653,131407277744230),(654,128108339716198),(655,131407277252710),(656,128106460668006),(657,136353669611585),(658,124807925784678),(659,131404995551334),(660,1071984269831225446),(661,1071984269830963302),(662,1044959371652808806),(663,9445881488110492541100),(664,1071980969417031782),(665,132506789388390),(666,136904835899494),(667,128108474212454),(668,136905372803174),(669,132506789159014),(670,136904835670118),(672,17114292390),(675,1080992018976014439),(676,1117020815994978407),(677,128657491853352),(678,116556756066369),(679,1603342497420714052),(682,128452869835063674763231274),(684,1135012122008191096),(687,131403183644839),(688,14496768148),(691,139098421690392),(698,20771662138204163540961468759979401222),(706,1531292598890307604),(711,10201587777),(722,1153061709319864493),(725,19608202276108986149908894951907295273),(728,1139527813914116120),(733,851246304163364892),(734,136343804248089),(735,13503584177088541573166),(736,13503584176538450182190),(737,132507192090726),(739,1245305),(740,140203907735654),(741,132507191599206),(743,140203773485158),(744,14429659232),(745,140203772993638),(746,1080995317913337959),(747,1144046262788374702),(748,13023973340269211557975),(751,16980598988),(752,37178453904783913989587012),(753,14020552411300689174588),(758,37783101313559911037673501),(759,8523358249),(760,77380661420846272952910033),(761,12101501001654193037329),(763,116556756058177),(764,77077913394053207259865264),(768,487303957775041808860310048788066070560774),(778,138550948757565),(796,140754200338534),(800,1031441426146426982),(805,851263896349409304),(809,140754199715936),(813,1220711),(814,131945757810733),(821,188180789725234124029280960516),(822,172884213875433254147312925806834588450822),(823,116556353404969),(824,15369461933),(825,1139527266641543196),(826,29319919527918515347783700),(828,1052319159539228630753718378544),(832,76170775933593878190686236),(833,12618104422306761334854),(836,1148547663123529830),(837,38388006913700346145906724),(839,15053020599040051159106),(840,1153061709118423184),(841,15089873537195483340806),(842,1139543212782600410),(843,1477220814650114065),(857,141304359002208),(859,141304358969440),(860,141304358903904),(861,136903761911904),(862,141304224751712),(863,141304224686176),(864,141303956250720),(865,1139539363417989184),(866,38388006967746290587639849),(867,2576128490155725788161253572739078),(868,1751936541212590084),(869,32039854976030798694629380),(870,1769950939722072068),(871,1787965338231554052),(872,12629004745081068440525784533113552900),(873,484618585220788520933316180782970992377860),(874,116556755902504),(875,991335),(876,1842008533760000004),(877,94566523797548),(878,139105066270805),(879,13023932792477858709526),(880,633902378027517755657576357972),(881,1153058408234557542),(882,138546787131417),(883,16980598910),(884,1135009365041324077),(885,3318025),(886,15237582629114559127653),(887,116558433779777),(888,76473782584188212280557632),(889,1062975419631042662),(890,3350797),(891,103370979897314603919138838),(892,116556353404993),(893,14228119617),(894,1153060608197107838),(895,14228070484),(896,954846689523933225),(897,1769964137351905363),(898,3481929),(899,3252501),(900,1761383),(901,68723839311896),(902,1139547055435218988),(904,1139528917520195737),(905,1148550411500175462),(907,120960776315090),(908,3219739),(910,3350811),(911,85766269272089),(912,136904567357542),(913,3547421),(914,3481959),(915,38388007003783336561180717),(916,3481969),(917,3514697),(918,1139547055435218972),(920,3252519),(922,3350823),(925,3547433),(926,3219755),(927,15385147558010426982420),(928,3350827),(930,309515537707317774504882896908),(931,9445881521099397914726),(932,3547437),(933,139098488897564),(934,13208332683068834390054),(935,3383611),(936,1139543212245418086),(940,3350847),(941,12618144956902162473030),(942,15237506057473788289046),(944,136903627710566),(946,3547457),(947,3006801),(949,3219781),(950,3252549),(952,13134617770966043172905),(953,900824939506114708),(954,1062977070777794662),(958,3449161),(959,3514711),(960,3219805),(962,9445872513900143747292),(963,1531332181376016466),(965,1139548707924156542),(968,15237582624166085443646),(970,3285329),(971,1121517267924459716),(975,13909408032113662918716),(976,3449173),(978,1535796199658586172),(980,17046683673),(982,1544788004811014176),(984,9408965499555109011558),(986,1080994217999425708),(989,37783396506503284814880809),(990,140203505000661),(991,1085496716101468262),(997,1144030863786180673),(998,56824125757407282324054101),(999,77380661380307277290274918),(1001,12987016787981905764384),(1002,3449189),(1003,90716420538408),(1006,292188005484523999757662289990),(1007,1121524407165583400),(1009,139104932995174),(1011,9335137998565373460582),(1012,85838345315541998721253396),(1013,140204444623049),(1016,139652338999399),(1017,14093884496544902397999),(1021,12987016787981905428497),(1022,837764099160416317),(1025,15237560108916392214578),(1026,963856090151051292),(1027,111225344823623436009480237),(1030,1139536613296414822),(1031,13134590743870720811049),(1035,108211478892378172974243878),(1036,13577312604387119833129),(1038,12752109671),(1039,963864886244073516),(1044,12581242475850884751428),(1045,13134568225872583958569),(1046,963853891127795736),(1047,117655730970688),(1048,17113989223),(1049,140198001377382),(1050,139103993217126),(1055,2150175607069896720337866078683142),(1058,628948804444712786571789123686),(1060,140204444622950),(1061,633901773896662856316933963878),(1062,32154452271064085514196671098464081357266514739206),(1063,137454323163238),(1076,1085496718383431782),(1081,14429626471),(1096,1080980470344876081),(1098,1080995318114664551),(1109,136902687793254),(1112,37783433354947741056475161),(1114,140754200436838),(1123,140754200223840),(1124,9445881521099398430822),(1129,137454323122278),(1136,633902378470293667068904194268),(1137,12138489076939800231958),(1140,107598567364772951415431209),(1142,23019331702),(1145,12483231802),(1146,9445881516151193395296),(1164,1062975420436652134),(1173,10805756048),(1175,131407277441126),(1176,120411020501088),(1184,17114325136),(1186,12819243169),(1187,1139536613565079654),(1188,77380587593334282597826662),(1200,140754200207456),(1237,12986944727088997072925),(1238,139646433435713),(1239,12544321954009664102473),(1240,303125),(1241,4612235524110300315740),(1242,1711436585125773371),(1244,594275903767804233058056151084),(1245,3416405),(1248,3481957),(1249,15302230164),(1250,1360021),(1252,3383655),(1255,1360025),(1256,140754200207513),(1257,3416445),(1259,3514709),(1260,9187455939787927240776),(1263,12101528030949210136584),(1266,140204578652364),(1267,136354743484481),(1268,120960776315028),(1269,120960776315033),(1271,1126004373065261205),(1272,137454121869525),(1273,292188005484501479009538326576),(1275,4685968447312595968073),(1277,16779067605),(1281,12616769557),(1284,3383679),(1287,12986944728738130567197),(1289,1556633),(1292,1745060),(1293,1745084),(1295,38387896287284599861264432),(1296,1661896990164615260),(1299,4612172460518827106333),(1301,136904768659609),(1302,963886876476629076),(1303,3514721),(1306,140754200436965),(1310,140203706269883),(1312,61146779985817524696903957444972232710),(1314,140754200223957),(1317,1343641),(1322,977391630326628438),(1323,9482581286284998475860),(1324,117108324352148),(1325,977391630326628436),(1326,136904567357641),(1327,9445872513899338105005),(1329,1540249),(1330,14295449750),(1331,136904567234713),(1332,34156213151728085561057297),(1333,136904768561305),(1334,9335178538109248176301),(1335,3416421),(1336,3023205),(1337,9445872506202085826686),(1338,309521886043610277204814233612),(1339,16980074644),(1341,1153061709318824029),(1344,13134568225872584286281),(1346,309521886228262389718572482633),(1348,1711436584052031547),(1349,118761551593620),(1352,27918278774),(1353,1531274456680013844),(1354,1153061709319864540),(1357,2089119),(1358,139103926198485),(1364,1711437685778645052),(1365,83571004416024),(1366,11806776430441095626784),(1367,1153058409979510985),(1368,17114292374),(1376,279804977834492407918379769892),(1379,9482747966750614061140),(1383,12618104422856248696854),(1384,13577312604388260847633),(1385,1531276106215890964),(1386,1603340847884836900),(1388,186922681524244),(1393,9408979020804519690448),(1397,3383639),(1399,114861087508179586625536036),(1400,15385147566807593746468),(1402,14429765785),(1406,12987016787982039982112),(1408,1153058409174204617),(1410,140754200223897),(1411,14429962393),(1413,12544240881519320178708),(1416,1153061709117382719),(1418,16979828889),(1419,13134568224771998818340),(1422,139646432976921),(1423,1228863),(1424,136904835670165),(1426,12986944727638082101280),(1427,1143997876692066345),(1430,1556519),(1433,140754200109209),(1434,1540253),(1437,14295728285),(1438,16980287645),(1439,14295728281),(1440,139647976980564),(1441,8377170021392622178190477824417893),(1443,14020088513050473963580),(1444,12986944727638283100185),(1447,37783101313557162728325168),(1450,4612068869479650795545),(1451,309521886043754412736338427924),(1454,12544348973407935283220),(1461,1855533629716447300),(1465,13423091849),(1467,1711436584387567645),(1468,1616842849465811012),(1472,140754603065531),(1474,3088753),(1478,12618104424505784590406),(1484,13577312604388260913200),(1485,1080989263283986477),(1486,12618104419007823659030),(1489,4228177943),(1492,1855605648533454880),(1493,9298154428528259072029),(1498,1657456062095818800),(1501,1157556508693053598),(1502,881516070392514679996881862677),(1505,25233924199),(1509,1153061707172241598),(1514,12101519022649973981192),(1518,9335106469518751998149),(1520,1121515610670022720),(1521,99136086609449551411879961),(1530,128657491853376),(1531,1139541012483776576),(1532,9445872497403911209004),(1535,1157564209166270528),(1536,2576128492272046993798200480104454),(1539,107606942186582415551791124),(1541,13208400238163696074790),(1549,16779067607),(1551,11678310503),(1552,1139514621116645404),(1553,1148550412170936464),(1557,139100904849436),(1559,408364763334237644928849831261654726410261),(1562,136904567349449),(1565,1212477),(1566,279807093454676733519435530269),(1578,1153060609606779037),(1583,8707854107422026203217),(1584,138542827675707),(1586,136347495243801),(1588,1531277205727518740),(1589,1603343596932341796),(1591,12986944727639021322271),(1592,9187541524128665870537),(1593,139100905013276),(1594,12986944728738533384224),(1598,66498742336049359281422377),(1599,1139514619774337048),(1600,1540133),(1602,1603340847750127651),(1603,94565583691817),(1604,1153061709118554207),(1610,14462814868371346866222),(1618,186923151433795),(1622,1080967821934297116),(1625,4685981958111075426377),(1627,1153061708514549982),(1629,1603340848153272388),(1630,1711436583582261277),(1631,1603340297994346537),(1633,1715922041267961924),(1634,4612068861783069401113),(1636,16779067611),(1640,106390084321065884673318929),(1641,1417373),(1642,1589839396126556220),(1646,37783433377461889225039913),(1648,562999986905186364),(1650,309521886043794948981476851772),(1653,13134644785966536302633),(1657,37783433323428589301243945),(1658,7261736540485657030424716431319110),(1659,12483272765),(1660,37783433377478385120804912),(1661,38388006967750141965467696),(1663,8032096675049588280127517135863814),(1667,128654404575399),(1668,1153061709118038183),(1669,10536615980),(1674,7859258841836089974932),(1676,8412688192243150422164),(1678,140204713124056),(1679,1139547609755222205),(1681,139104396091610),(1682,1711436583984922653),(1684,240189082819596848264240037894),(1685,1212453),(1691,140204712935634),(1692,137454121836757),(1694,137454121885915),(1695,849262534061933689622128803881),(1696,37783433305408145155653652),(1697,1343509),(1700,32644723813301223768604740),(1707,2576145827663652890332513010057222),(1708,140754200207561),(1711,15237506057473788264470),(1713,12617752729),(1717,292187098531859823111512309828),(1720,309519165960682791220285775897),(1721,1144016571611725974),(1722,1253437),(1723,16979959961),(1724,5460799255151855288412),(1725,71335183677961896250147016),(1731,9445881522747860492493),(1732,115465033918153988346789950),(1733,1711436585126092892),(1736,309519165960660277070439751721),(1739,140204444623080),(1741,34156139261161302376448008),(1748,14462814860124271362078),(1749,38388006967746293205008420),(1751,1711436585058664493),(1752,1121517267924459668),(1753,136904768676053),(1754,17114063001),(1756,11953940565911115702281),(1760,13208400238163494576175),(1762,118211795796121),(1763,12987016787982040137801),(1766,15385147566806989971476),(1769,119311374540937),(1771,12544348967910376710164),(1773,128106528039079),(1783,13134644792563942072356),(1791,9482747944760381505580),(1792,1157562001888608320),(1793,1139539913710534820),(1795,5756068766866727477272),(1796,14020097521898190544941),(1798,9371635109465061597245),(1799,37783433251362199170162713),(1801,12550643865),(1802,116558769324076),(1804,9445872513898667016349),(1809,14056981987452118515732),(1812,37783433377474536360345636),(1813,140200283291799),(1814,1153061709117513823),(1816,2924887),(1818,279804977834523939713377796104),(1822,1360031),(1823,37783433260371047692345364),(1824,12986944727637813633041),(1825,14899929286),(1827,129207918723269),(1832,4685981958111478079561),(1835,9445872513899741094076),(1836,12544240880419607224340),(1840,12101573072442572193860),(1841,8449581680390569533588),(1844,1117021365079736440),(1848,14020088505352818630716),(1849,309521885785499995703800725549),(1850,28253823094),(1851,309521885785355860172880551948),(1852,12544348973407935168532),(1853,107606942218116409842016276),(1855,34155881083312061513310249),(1856,108203214782563297027153967),(1858,12101501001654193168401),(1859,9482743415871583944800),(1860,1157562001888378944),(1862,1711436585864364092),(1863,1153060609606656188),(1864,1148557009912176828),(1865,136903761911961),(1866,13134644792563807584292),(1870,4612235510914549817373),(1872,9298276037813899034733),(1875,15385255662544969498709),(1876,107599010140682712871411717),(1878,136904768659655),(1881,23958855798),(1883,139104127590618),(1885,1139539363418030293),(1886,140203505000658),(1892,111225344864155832655814697),(1893,905319193217540233),(1898,9150670558377631498360),(1902,37783101241492970278354989),(1904,9445881514501053145239),(1921,4686035998007800373277),(1923,11806605293655255547936),(1924,15385039471619370197028),(1929,15827815375333176713248),(1930,7822320269307241201745),(1934,8006589573652508475420),(1938,31133566511757491043901476),(1940,14497276057),(1942,14462814868921438257198),(1943,4612235524110300184636),(1944,118761685459092),(1945,1253479),(1946,16980074660),(1947,13134644787066249257001),(1948,118757994471572),(1950,1031443076219478164),(1953,16980410521),(1955,34155881083312061513179161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc40d81bd0dc1 0x28b474e82e916ee 0x25c4582809512c6 0x190c3158901009e) (w 0x259c26a870112de 0x151429c853f125a 0x22b46698633111a 0x18ac02789710b4a)) (q (w 0xc4c473818f0aca 0x33629180cd1202 0x24020c7c17d0de5 0x1bfc4b640cd819a) (w 0xc4e19a8478837b 0x14ba1b9c0df0d95 0x13c4b880cd054e 0x296c78a8a2688c7))) (q (q (w 0xd1c4358635012a 0xa0413f896f111a 0x232c4b5857708c6 0x2c4204ac96d019a) (w 0xa3415d8afd0dce 0x19cc231c0ef028a 0x239c13389710426 0x3222133c0cd1196)) (q (w 0x10dc2d384ad0aae 0x99c101867d1d1e 0x28bc287896f0dce 0x1fdc3ff876513a6) (w 0x24b440383771002 0x232c31a840f14b6 0x13c4b8896b019a 0x1bfc04a88e712da)))) (q (q (q (w 0x102c31a409592ce 0x25604a86ee84cf 0x14be2e086cf0fdd 0x109a04ac0951201) (w 0x3741b984430d1a 0x241e08d570cd6 0x1844307805d03ba 0x32140bd84f319f6)) (q (w 0x33cc73b8771197e 0x15dc0ba820f19ba 0x28243a7826f0c7a 0xdce051883081bb) (w 0x13921e0c6ef1201 0x58c69b86f7049e 0x13ea127c23d0146 0x144c0c2804b0ade))) (q (q (w 0x1ebc3a487250e9a 0x48402d824f0f66 0x8e4051828f1282 0x1fac0ba85db047a) (w 0xba426a8635081e 0x342460f4121916a 0x239c44687fd0242 0x211c373830d162a)) (q (w 0x232c456820b12ce 0x2c145168963019a 0xf043f5892d116a 0x254480804f12e2) (w 0x150447341218c56 0x33cc10386430302 0x4844b782750b02 0x33446588ad02ea))))) (q (q (q (q (w 0x22d426a8b0512c6 0xf043f5892d12ce 0x254480804f12e2 0x121c07940958c56) (w 0x3ce234867a819b 0x62a090c26f1369 0x1d1c250418583e2 0x2540de418b9192)) (q (w 0x6f624b88c8812b 0x17d2103c53f1b2d 0x25b2127c507069a 0xc3604a86ff146a) (w 0x22b438082ff0129 0x22b4337890112da 0x1e445d1851885ff 0xf062d989c91abe))) (q (q (w 0x19ea1f2c3f707c9 0xd8c796442788ca 0x13ee0b986ca8887 0xeec1ce808d0762) (w 0xec64dd8a6f0766 0x1b64220845106c1 0x183c26c800b0766 0x13ac73d84f31976)) (q (w 0x15bc27d400b8596 0x1541a043bb8b06 0x3fe22480fe80ab 0x7a42a785dd0095) (w 0x2a0434b8303023a 0xb4c5ce874d0a26 0x2bac4e48a6f0e56 0xb2c404880b1026)))) (q (q (q (w 0x19a21a0c2e909aa 0xf1443d44d98b02 0x139c14388db163a 0x2c9a27dcbff05f2) (w 0x2ffc27d854f94c6 0x12b227dc9a9117a 0xa0446e406380c6 0x18e03184ae8b43)) (q (w 0x22b2099c13311b9 0x169e450887d0282 0x21620b8c1711105 0x506435885f0282) (w 0x22522eec38d09a1 0x81418f461183fe 0xd436e46638422 0x162337c001075e))) (q (q (w 0x1cfa0a9c15902a6 0x1134334467388a6 0x259c446896f0ae6 0x276449c469792d6) (w 0x38c406546d994aa 0x6da065c2e9173a 0x6de3568a3d0caa 0x1b865e18b85100d)) (q (w 0x103c377c6b70c69 0x1bde0ac80d68de7 0x936126860d04a5 0x1b2a306ccc309fd) (w 0x342408a2f164a 0x18346a08e9d104a 0x11241cd814509fe 0x2b4c1b18da88dff)))))) (q (q (q (q (q (w 0x1cd41b043438686 0x29c409a4715830e 0x24aa39fc57715aa 0xd44d64747809a) (w 0x344069802d080e 0x13405c80930e8e 0x3a2016cdb5015a 0x307c45540d194ce)) (q (w 0x3a4049877281d3 0x38f4056823b00a6 0x36d4016804f134e 0x27c2048560805b) (w 0x3a679988aa815b 0x268c74a89b10771 0x15d43d087d50d82 0x23cc65e86431042))) (q (q (w 0x298c44e827d08a6 0x13ec46d8e0d0662 0x18ac4938857078a 0x3444ca893d0596) (w 0x268c56088da878b 0x307c156853904fa 0x5b411d823d03f6 0x30c61589a889f7)) (q (w 0x32a0b2cac102ca 0x5944d185390fe2 0x24c11784fb0146 0x103c4bf8a4b02da) (w 0xf143198635160a 0x2b44b880e9127a 0x22f401680d1132a 0x32e049806a815b)))) (q (q (q (w 0x3b2c37b40d18156 0x59611a81fb00b2 0x15821e2c3f91e61 0x30ac44d44fb813e) (w 0x251c20984688def 0x3adc54a8257066e 0xcdc4a3841284af 0x3adc12b86890d66)) (q (w 0x7dc1d383ad0a12 0x8ec035861d1836 0xa1c79980ab09be 0xa0fbc64d045e) (w 0x1872001c2e90782 0x38ac55842578636 0x1d243ea80dc875b 0x124440d88271042))) (q (q (w 0x1b6c46d40dd84de 0x1a223a3c6b50d13 0x16bc41f46898d6e 0x1d1c46b47538fba) (w 0x235c36d8dfe8e8f 0x298c22685ba8eab 0xddc1778b4f0c86 0x14f446888c50ae6)) (q (w 0x321c35b84090e42 0x35d444f874711aa 0x235c3aa86db11b6 0x19a422683c285df) (w 0x1f54321882111e6 0x8c40b68ad51c52 0x235404f857314c6 0x236c6ba86b70e8e))))) (q (q (q (q (w 0xbbc46b87550db6 0xbbc25f88d085df 0x235c51588d710ba 0x217446b89d110ba) (w 0xf0e31a88d685df 0x1d34792819117a9 0x1c14319853905d2 0xecc3ce87a31392)) (q (w 0xe6c51a88d10362 0x104422388cd118a 0x23541e1840f07fe 0x236442e889f11ae) (w 0xf0a0c8c2ef1196 0x232c06188c50822 0x21740c888d905de 0x18cc46b419191ae))) (q (q (w 0xffe799885c8787 0x64446883c30a6a 0x217446b865311ae 0x235c329885c8323) (w 0x28d469f88d08787 0xba440f89b90eb6 0x1a3a25fc8c5119a 0x230425684b30d26)) (q (w 0x4f40c982c7107e 0x1c943e18e611d0a 0x20f43d78aeb0e0a 0x16ee1bb82e91186) (w 0x225423e8c210cf9 0x321c0ff828f117e 0x1a943548ab11182 0xb4c5ce847f0146)))) (q (q (q (w 0x11f617488d50b76 0x35ac28984a916f1 0xb4c23f86a50b5a 0x23440d884d51a7e) (w 0x236c36e847d146a 0x231440f82e9097e 0x23341cd86350822 0x308433f447d960a)) (q (w 0x1b741e184370892 0x12a60c882ef1196 0x230425fc1450fa5 0x1e843e38b1510fe) (w 0xe6c46284a90766 0x14e446a8b05119a 0x18d420881b10c66 0x6441e1847d0c72))) (q (q (w 0x232c42e88d7113e 0x2c1a0c8c6db05de 0x4c44138765155a 0x22fc67b84fd09fe) (w 0x14f41f580b7061e 0x388a0d8c4110c6e 0x1c2c6bc8669010e 0x23341cd8573088e)) (q (w 0x18dc29e84d50362 0x85c533841111a2 0x1e8c3c341b190ba 0xffc29a86790eea) (w 0xe6c3858b4f0aca 0xddc468833d119a 0x111c0d888c50186 0x227c10b82ef1196))))))) (q (q (q (q (q (q (w 0x197c3a384a711aa 0x217446b81910eaa 0x235c0c886891182 0xd8c0528da88323) (w 0xba434183d70666 0x18fc2d78cf88363 0x11240448e3485df 0x644120889e861f)) (q (w 0x14d43ba41919182 0xfae202814c8787 0x23021ffc4051e79 0x64644f81910486) (w 0x26418d84f90799 0x187423286b3084e 0x145c0f4818688fb 0x48c02c44a98a26))) (q (q (w 0x13e601588d28247 0x202a27ec02b0cfd 0x1b4a28bc62d1e12 0x12820dfc60f037e) (w 0x4be35286a7025e 0x1fea2ddc09f079d 0x1ae447a46798296 0x10cc09484a08d07)) (q (w 0x10ce2268b488253 0xf1a344c64f1cad 0x3acc1f143c7880a 0x34c5b980d487c7) (w 0x1d603a839681ab 0xe5e1ce84410765 0x26ec1658ca50761 0xd8a1d8c5830ade)))) (q (q (q (w 0x16fc02587ed090a 0x302c28981e91802 0xeea220c4d5002e 0x5e40e381010846) (w 0x5c22082fb09de 0x160c2b784d50c42 0x47c346804a838f 0x13bc0f481c10576)) (q (w 0xafc15e849b1816 0x9cc25a84af038e 0x1c8c3b286e1028a 0x5c4058a6f102a) (w 0x15bc26a88091392 0x18b44098a2f1c82 0x5d445241c78c42 0x29bc26a82bd09de))) (q (q (w 0xafe310862d1016 0x12a401286eb0e65 0x96e79a825a804b 0x10f40e34423848a) (w 0xafc00b86cc838f 0x20244e4817902e6 0x202c53784d509de 0x6d215fc6210c5a)) (q (w 0x6d614a8291030e 0x108a0f3c1e7030d 0xafc39787ed036a 0xa3c01282e91176) (w 0x1d9437082bb048a 0x2724409872b102a 0x5e40ba816d1012 0x13bc0e281c102e6))))) (q (q (q (q (w 0x29bc275856f0b02 0x1354310862d1016 0x5e60f58e80804b 0x171c0dac74b1175) (w 0x1c4445641c1828a 0x22ec457885b10fa 0x7ae21c83b2838b 0x5d42c081c10049)) (q (w 0x202c53784ef09d6 0x9626a86210c5a 0x15bc56a81730029 0x144c0f480148383) (w 0x20244e4862105d2 0x3622148c6210c5a 0x1a4c2df84570962 0xe241b087ed0f72))) (q (q (w 0xb3c00a42bf86c6 0xafc2b78ad502e6 0x144c5c6874d03d2 0xaf416582c905d2) (w 0x13544e48017004a 0x2bac5048813145e 0x202c53786e11012 0xafc65f86210c5a)) (q (w 0x202c5378a090dc2 0xaf400b8813145e 0x2e3401282c90596 0xba428981e915d6) (w 0x20244e4874d09aa 0x12a200ac6210c5a 0x2b5402281730e62 0x5479b858104ea)))) (q (q (q (w 0x29bc57582e9171a 0x20244e4880b13a6 0xaf426a86210c5a 0x178c2214015804a) (w 0x16047048275091e 0xea2022c1b909ce 0x52c19241e986be 0xbec254414b8276)) (q (w 0x12ca15fc11f0966 0x39041bc84198832 0x1fbc1a485be86f3 0x200c0b48c0a8693) (w 0x12cc20e841b05f6 0x135424282bf095e 0x204c51788091392 0x12a215fc6210c5a))) (q (q (w 0xbec4018c0b02d2 0x1a1c25784b30836 0x1cc415f804b0d1a 0x20244e480170692) (w 0x28bc1bc832709aa 0x12e310862d1026 0x21e44358b3d10b1 0xb2c0dac245036a)) (q (w 0x9415e82c9008a 0x1884316880b13a6 0x12b215fc2430dc2 0x61a1a4c421083a) (w 0x106c256441d82d2 0x1a4c1d4441b883e 0x115c25a84ad0276 0xd241b1863f0c8a)))))) (q (q (q (q (q (w 0x106c381413b8f02 0x90c28a841d1006 0xafc28982fb0276 0xaf416582c9002a) (w 0x20244e48017004a 0x18b44098a2f09aa 0x106c1d043498c42 0x18843168813145e)) (q (w 0xea620c84b48743 0xe8440181690d99 0x28bc09d83490e66 0xb2c15e80171026) (w 0x145400a82cf0592 0x135415f851305f6 0x18b401288091392 0x5cc0c3413b8c42))) (q (q (w 0x160413a8aef02d3 0x15bc0b48ad48693 0xd2422b87b90712 0x1cbc0a584b50752) (w 0x145417d82430276 0x274c53782bf0a26 0x5c4098a2f1016 0x188431688091392)) (q (w 0xb2416582bd09aa 0x9d40da413b804a 0x169a0a5c2bb0486 0x202c4e985810242) (w 0x188431680250596 0x5e40a58149038a 0x81426a88091392 0x9416580150276)))) (q (q (q (w 0x188431688150eca 0xbec28940158486 0x1b1c08f80fb0966 0x59c0e480330a0a) (w 0xd8c39787ed03ce 0x1b8456a856f038e 0x28bc4058a6f0e92 0xb2415e80171026)) (q (w 0xaec0bc8243004a 0x9cc0a288150eca 0x18b440489c9002a 0x22ea07dc62109aa) (w 0x914149829104b6 0x154c289413b851e 0xde40e682fd06c2 0x4ec18f80330286))) (q (q (w 0x61c39887350616 0x3ec0b684e902e6 0x28bc40589d30e92 0xb2415e80171026) (w 0x5e41218025059e 0x51440a87650576 0x20244e4801504e6 0xce31084d50c5a)) (q (w 0x50c08f868d03d1 0xbec17e804b0966 0xcc605874d0a2a 0x28bc37082bb02f2) (w 0x20244e480171026 0x1d94121802509aa 0x514310862d102a 0xac4019c01504e6))))) (q (q (q (q (w 0x3ee6e288ae8097 0xd407d85b110f1 0x1fb42df81611b12 0xbd460581c106c6) (w 0x2724575874f05f2 0xb3c53788091412 0x5402582450486 0xb240198205008a)) (q (w 0x202c4e98025057a 0x47e37086210c5a 0x3ee15b80fb1159 0x154c56a825302da) (w 0x110c315856f0aa2 0xbec259848b0232 0xbd4022811f05d2 0x20243a786e105f2))) (q (q (w 0x28bc40589d314de 0xb2416582bd1026 0x9cc0a28243004a 0x540258033040a) (w 0x2b52022c6210c5a 0x61c0b9809101fa 0xd8c191872f0e0e 0x6ec12680fa8123)) (q (w 0x2442b78ad502da 0x12d4259844d0232 0x144c28a82e905f6 0xbe417a862b008a) (w 0x20244e4874f09aa 0x28bc4058a6f0e46 0xb2416582bd1026 0x5141218025059e)))) (q (q (q (w 0x914019820504e6 0x18b440a80150096 0x10f463740458c42 0x18b44098a2f008a) (w 0x11600a81450c42 0x12a42b7817315a9 0x12cc21e82fb0a0a 0x28bc4058a6f095e)) (q (w 0x1cc416482bd1026 0x20244e48017063e 0x12e26a86210c5a 0x1d3428a85b90929) (w 0x15bc56a8173030e 0x1cc41af87c10a0a 0x13543108017063e 0xea417d8440802f))) (q (q (w 0x1140258017064e 0x90c01982050422 0xaf41648015028a 0x27245378a2f004a) (w 0x18b4404880b1026 0x22b200ac6210dc2 0x5e457885b1b8a 0x109a012c5810241)) (q (w 0x29428240338bbe 0xba419983d9073e 0xaf405782d6808b 0x6cc0fa852a8097) (w 0x1fcc426409183f2 0x1ad455740af80c6 0x3f637a836081f7 0xb2c1d988291509)))))))) (q (q (q (q (q (q (q (w 0x136c03441198736 0x137c29a852880d3 0x4ee2b98b98823f 0x64c6e0883f0089) (w 0x2bf2022c62905d2 0x33d416941438dbe 0x18a41748aeb1392 0x12b47168ec88297)) (q (w 0x59e1bb87c30fea 0x1fd40b38a7b1731 0x335425641678c9a 0x183c1f3882082d3) (w 0x18f42b98a850cc2 0x111c33041738596 0x61e015884a82f3 0xc920dac3f70c61))) (q (q (w 0xf20ddc7f300c6 0x1ec445e41c182a6 0xdb403b82410166 0x19944128a2f096a) (w 0x13c37281490c86 0x90445940b38c56 0xfac01780b28293 0x2e41d3861d09ca)) (q (w 0x23ec71483ea8167 0x243c48382af0c86 0x57405988830026 0x17c43040b38172) (w 0x21d47898824838b 0x1ad40a28665038f 0x21ec42c88650c86 0xfac68c840910f2)))) (q (q (q (w 0x714027861d09ca 0x10bc2148a650166 0x18ac21b8335085a 0x2ce1d38a1b04ca) (w 0x21ec33286b5038d 0x21940278643028a 0x18ac0e2887910b2 0x22ec157887c838f)) (q (w 0xacc45e41c98482 0x13c0e48241039b 0x7260a481f30c56 0x243c48382af11f5) (w 0x71c0e488830026 0xd4c1e583ed0812 0x3c1d380b308f6 0xa140ea81d90452))) (q (q (w 0x10dc50d826504fa 0x2ce50c817d02da 0x13c45e89d1164d 0x15ec6c841e78c56) (w 0x7ce0158a5e83d3 0x7d6436800112c5 0xbe431586d9080a 0x816000887083f3)) (q (w 0x642059c0b30321 0x13c483418f831e 0x13c0094211932a 0x4cc11742539346) (w 0x6545ee818684b7 0x36e418141878ea2 0x89409e4291860e 0x122c30084db1802))))) (q (q (q (q (w 0xddc1be8375090e 0x60c0cd42258b66 0xac623784928307 0x9ea0e0c38d0381) (w 0x165c0c842b384f2 0x14640348512856f 0xddc2b98b4e80d3 0xa1c0c842bd842e)) (q (w 0xb3e2f7887a857f 0x27ea16bc3bf0321 0x2aac43042fb89be 0xc0e0be819085fb) (w 0x93a185c5a50321 0xbf443b424f8b2a 0x16aa193c5450647 0x20b4174847f0596))) (q (q (w 0x14e465b887110b6 0x219417e88770a7e 0x21ac341886d064e 0xc9e35f8465026e) (w 0x125c19b85991529 0xc9c47086bf064e 0x2a521a4c6bf0c9a 0x1afc19383490b12)) (q (w 0xd2635f8a94864f 0x125c32686bf0be1 0xde62cc8589066e 0x21ac540814b0fa1) (w 0x6d4200886510da 0x131c2e388770816 0x13542b2832706f2 0x162419b84971192)))) (q (q (q (w 0x1e1443883490b32 0x32da0dac6bf0c9a 0x6d409b8ae30972 0x21820dac6bf064e) (w 0xd2643d83278b1e 0x1af446341b5836a 0x31541328c2e86f3 0x275c1d984370406)) (q (w 0x11dc3ed87d90e92 0xe6c42d817511d2 0xb2c2bb837910da 0x1af4373887b10e2) (w 0x21d443082130b1e 0x167c1ac41b5836a 0x20475e435989ea 0x20c41ac867b026e))) (q (q (w 0x163c373887b0c66 0x6d435e863910c2 0x21942058d1c836b 0x21842c7887b036a) (w 0x6d44b0886a836b 0x164409b41b58d7a 0x1af42d282870406 0x644430858f10f6)) (q (w 0x1cc34841b5836a 0xde60da832286b3 0x41a1bec5771031 0x203c15f4107841e) (w 0xf521cfc7f714de 0xdd4575883f06e6 0x1f442da85af15a2 0x203c083857706fa)))))) (q (q (q (q (q (w 0x1f2c1cf82870322 0xbf41bc883710c6 0x21ac1cd882d10b6 0x10140eb886110da) (w 0x21d4273854707f6 0xbf443b86350c66 0xcdc27a8d3c86e7 0x13f43448e8f0cfa)) (q (w 0xbf443b86330056 0x1ef454e867a873f 0xac04c82310a02 0xea60fe8c1e8743) (w 0xcca1dfc5411702 0x16b423f89f30c1e 0xf5617483910d52 0xbf443b83a10c65))) (q (q (w 0xf9e0878c7e8743 0xfb610b837904ca 0x1aa41f083a9046d 0x219401583ed051e) (w 0x1054435885b073e 0xde431985430742 0x8de17e88770c6a 0x8dc1c8828f07cd)) (q (w 0x85c16783a110d6 0x21941cf826510c2 0x18cc1b988710a86 0x21d417e887706f2) (w 0x28d443b423790b6 0x270a167c23705fa 0xb3c03383738cb6 0xbf443b858f0dce)))) (q (q (q (w 0xd22033c861046e 0x15942d242378d5e 0x85c73f8c3d0322 0x1d945178462859f) (w 0x15945cc88010ffe 0x80c33d8269050e 0x21ac07583bd10be 0x1b9c43d8379059e)) (q (w 0x18d442d82170b1e 0x14f4432853510e2 0x21dc11b80670c66 0x3ae430856705fa) (w 0x19c07587e310e9 0x19e17e8877046e 0x2fda075c1530531 0xa1c2d2867f08b6))) (q (q (w 0x35c03c80d8846f 0x1b3c10d80e081af 0x1dac38c800d01e2 0x371c03184af063e) (w 0x44c0dd8c6903d6 0x282408a89bb145e 0x16dc404880b1026 0xc8430f80490c5a)) (q (w 0x1261ce84830c8e 0x3862031c1f30321 0x7fc2ea40e18ca2 0xb2c3cf862c81e3) (w 0x22dc121890a822b 0x29bc5de8e788377 0x39e20f5c4471376 0x1e7c0f582651406))))) (q (q (q (q (w 0x7ce40589bb088e 0x1565378ea700a9 0x86e0dd8253133d 0x1bcc43a80011215) (w 0x6ec4cf821b12d6 0x98600082608437 0x8340e581e31a51 0x1d245178a0f0576)) (q (w 0x209c41289790eca 0xa3407f824b016e 0x6e432e8b9b02ea 0x21d44d088b710a2) (w 0x242c44b81450002 0x3a449b40b7931e 0x9f447986430aea 0x21444c780b70322))) (q (q (w 0x21d438588b71242 0x267c4d082610002 0x5f46a140b79216 0x92c321828d1c7e) (w 0x3fc16888f281ff 0x2dc533833d12f2 0x443a870b112e 0x268410d890b04c2)) (q (w 0x2de4b581bb133e 0x18e408f869d0475 0xcf479980ab05e6 0x22ac49b417d94ce) (w 0x5f44c7857506d6 0x384c65688f30c86 0x1c2c13080b701de 0x2144485800110ea)))) (q (q (q (w 0x86c4b588b71242 0x94c0dd899f1342 0x64205bc1bb133e 0x7540c8417d850a) (w 0x7660ec819083ab 0x642130c27d0321 0x166c0c841db83b6 0xa162ce819084fb)) (q (w 0xa32143c58b0321 0x168c0c8428d8372 0x6ce0dc81b2859f 0x5fa110c1b90441) (w 0x16440c8417f8372 0xc860dc85a8863f 0x642021c1b90085 0x6e4643421d843a))) (q (q (w 0xe460dc8d068693 0x642111c1b90445 0x29b40c843318662 0xe7e3388190873b) (w 0x157a1d0cd770321 0x11d40c843a98372 0xe160dc838487c3 0x18521f3c1b908c1)) (q (w 0xfc0c843ed8372 0x6a60d48190807f 0x642150c1b90541 0x6e44484419901a) (w 0x107637e81908837 0x118a08bc1170321 0x6e43da441f8372 0x2460dc80908843))))))) (q (q (q (q (q (q (w 0x6420dcc1b906e5 0x18443524191846e 0x10842148bcb0c72 0x80c748867d08f2) (w 0xdce0bf8a4a846f 0x2402001c6250005 0x74c54584218f96 0x18f4315814d11f6)) (q (w 0x2402211c9111b56 0xb1421184011c1e 0x1f542768e950c1e 0x244431e84911042) (w 0x94c35e890f0ae6 0x17c0e286c10c56 0xfac68c44239106 0x190c7148401074e))) (q (q (w 0x13c05689a90f96 0x9940be82110846 0x8c4117816d0606 0x1b0431582530d7a) (w 0x18ac04c84208847 0x1bb43b088fa885f 0x1c821dcc63d0772 0xfdc1dc821110e6)) (q (w 0x1e843ea83db1206 0x32f4229881b1042 0x243c6858883085e 0x1af4488805f038a) (w 0x21c360862b04a6 0x2b43e543b98846 0x18ac1dc804f075e 0x108c1dc804f1682)))) (q (q (q (w 0x9842a743b98c56 0xee4479804f117a 0x301c47d44238c56 0xfa45a187d505e2) (w 0xfdc4eb881b1042 0x1f448181ab0cc2 0x220c458845300f2 0x21c04b816d0ae6)) (q (w 0xe7c117822d0422 0x71413086c104a6 0x18f431583b911e6 0x1af4211890f1222) (w 0x24041308a1a8357 0xee447984230356 0xc7c37841ab8c56 0xafc5fc81370c9e))) (q (q (w 0x18d420787ca84a7 0x2444178c62b12c2 0xb2c0c643b98356 0xfa62b988b0831b) (w 0x2a14479839f0421 0x220c31e845316aa 0x7141298097121e 0xbc4315839b0026)) (q (w 0x240c0d582ff0772 0x150c1fb840111f6 0xc0c11886330c6a 0x6ac178862b0422) (w 0x240c1f482fe8773 0x342c1fb84011106 0x94c487863d0c6a 0xbc44888013038a))))) (q (q (q (q (w 0x241a0d5c3b90356 0x15cc05b4205840a 0x182426a8b5704aa 0xe6c0c6845309a6) (w 0x21b4432885904ee 0x40c8418d90c2 0xbfc34286dd036a 0x1adc31a840f12c2)) (q (w 0x275c1ed41918356 0x2c5c59a87d91106 0x240c47d890f0ae6 0x6320dac0010026) (w 0x21e459a822f010e 0xc0c1028191036a 0x1aec207822d02da 0x18d417f83f70816))) (q (q (w 0x6360d586b712c2 0x18e405b81190409 0xbfc0008879116a 0xb2c0a58b6a8323) (w 0x21c20a5c39b09aa 0x21940c8814b01fe 0x18d41fb840b10da 0x99443c885908a6)) (q (w 0x3fe35b82ff0002 0xb2c1d980f70f39 0xc0c10c414b8736 0xe6c0c8814b10e2) (w 0xfdc205886d10ca 0x216431d84530dde 0x99400080ff10f2 0x984479817d057e)))) (q (q (q (w 0xbfc329862b031a 0x240a07fc1ab0d6e 0x190c13283f71c7e 0x98447982bf121e) (w 0x5f444180890c56 0x6ac35b82ff031a 0x1adc31a80ff038a 0x6ac35b89610356)) (q (w 0xb7c14189f081ff 0x137c285853507c2 0x1a64294414b8606 0x3b84298418d8c5e) (w 0x644350892e8323 0x3b452c818d0c66 0x109430e86570942 0x2a6c1f583f305e6))) (q (q (w 0xe5419684a081db 0xd2c28d80770d4a 0x64630b88490c66 0xd3425080770f61) (w 0x2cc1e682e3065a 0x2a6c07686170322 0xfcc204815d005e 0x8a40ea81d91a32)) (q (w 0x286c1d38261057e 0x10941f5814b1432 0x391c27240ed81fe 0xf3420282310606) (w 0x2cc04c861b0792 0x52e07680ff0d5e 0xcbc19a847b0621 0x8c4319830309ca)))))) (q (q (q (q (q (w 0x3b407f8a1b02fa 0x64604c814b0c36 0x644185841d0635 0x3b4315804f0296) (w 0x117c18f83368297 0x1abc18582031d22 0x195c4f84191857e 0xe8c2ab812e8357)) (q (w 0x14444f2861d066e 0x4be0a581ab01fe 0x6d608b80771845 0x6d41a7834d0799) (w 0x151c0178a9b066e 0x18d40ea81d9080a 0x6ac07682310c66 0x52c30e8655025e))) (q (q (w 0x274450d817d02ba 0xd4c1e5402f81fe 0x6d66d883f308f6 0xba0ecc303067d) (w 0x187432a81d90132 0xe9c097814b0356 0x4be32c89fa805f 0x71e07f81c9038d)) (q (w 0x1c7a0e4ce0710f1 0x72437280ff089a 0x318407f82df038e 0x71c32d83cc838f) (w 0x3b430e8655078e 0x64407f802f0166 0x52c0d5812f11e6 0x2cea076c3a70c56)))) (q (q (q (w 0x27aa076c0ed02fa 0xbc05980ed0812 0x8ba017c0ff0322 0x2c9a076c099057e) (w 0x13c01788bd0812 0xe9c05987170c56 0xbc07680ff03ce 0x5b46f783ea805f)) (q (w 0x2d1c41087d51432 0x190c13283ff120e 0x243c315826111e6 0xbc50d8013057e) (w 0xc0c11840b38132 0x23ec157890701db 0x71444180990166 0xafc0be890f0026))) (q (q (w 0x3fc0178a1b04ca 0x243c0548882805f 0x2ce13282bf02fa 0x3fc0e28901045e) (w 0x85c087412f805e 0x22ac424893b016e 0x216a0a5c00110f2 0xe6c457419194c6)) (q (w 0xb2c0e6860d160a 0x18ac02788a70186 0x22ec074826b088e 0x98447982bf01fe) (w 0x18ac09780010322 0x3a6097800110b6 0x32143b086ff10d9 0x2dc2b98def18d6))))) (q (q (q (q (w 0x15d43ea88650fd6 0x13fc32188591042 0x9940be864b02da 0x19c117823110f2) (w 0x3fc3e5883710c6 0x646000862b005e 0x22ac3f58e29016d 0x2ac36c80d48357)) (q (w 0x244c42188870dfe 0xaf42b98c6b190a 0x6ac7998849016e 0x13fc32188210faa) (w 0x18ac02780ad088e 0x8c40b6822f04ca 0x2ac58f814a81ab 0x23cc06a86f71e66))) (q (q (w 0xcc41328261057e 0xbc07f80ad045e 0x3a40c8862b009e 0x6ac49640d5825e) (w 0x113447982bd0c86 0x8c4446826102da 0x2dc07f8e15045e 0x30ec4b886af0d6a)) (q (w 0x18ac02782ff158e 0x22b40178701005e 0x356097802f01aa 0x3b4074c20512cd) (w 0x2da0a5c0d5005e 0x22ac42489330fa6 0x5144128a2f1e66 0x5f4479889309fe)))) (q (q (q (w 0x111c315821104c2 0x30ec017896701fe 0x4bc06a80ed1326 0x52c53182bf0296) (w 0x276000809c81ab 0x2b2097c2610459 0x2902056c62b009e 0x24c06a414b8ae6)) (q (w 0x196415389ee8323 0x2cc04e88f30357 0x714480890f1a16 0x35401780ff0c56) (w 0x7260008346838f 0x52c43841cd805e 0x37c4328c350ec2 0xaec3f484bf0526))) (q (q (w 0x1d943918729145e 0x209c411882510da 0x20dc32184ff1a82 0x216c10b844710c6) (w 0x192c0d540df828a 0x1c2c42c80df11e6 0x7344358879012e 0x1abc35a80b7038e)) (q (w 0x21c01780ff0c56 0x71206fc19101aa 0xbc31580df0f96 0x664549414b8322) (w 0x307c3b089030333 0x23ec11d823d03f6 0x4fc1088f4700f2 0x8b444183030892))))))))) (q (q (q (q (q (q (q (q (w 0x10840098d0b0166 0x37c3e5814b1222 0xbc07f862b0322 0x216206fc0d5010e) (w 0xbfc00080d50126 0x21920a5c02f01be 0x1f1425f81911642 0x52c13b86330ce6)) (q (w 0x35404b8087088e 0xbc06f82ff0002 0x19c43c414b81fe 0xbc06f82ff0002) (w 0x52e06a80930296 0x3c94479816d025d 0x21942ba860b0c86 0x28d43f588b510e2))) (q (q (w 0xbc17f80ff0c56 0x37c42d8863106e 0x11243e5887904ee 0x18ac43a80ff10b2) (w 0x35404b814b0322 0xbc06f82ff0002 0xafc373839c825f 0x52c0c88875025e)) (q (w 0xbfc315804f0002 0xc3a097c02f01be 0x18cc29e88fb0046 0x1a940ff85d51146) (w 0x176c44189111796 0x19f418f8063120e 0x25c74784790852 0xbfc0598bf901aa)))) (q (q (q (w 0x3fc00981c5005e 0x1b8a0a5c0df025e 0x23ec0cc890304ae 0x11e4215814b1e8e) (w 0x11240438e8f0cfa 0x35404b8883027e 0x2cc031890717f2 0x4bc07f8013038a)) (q (w 0x52e01780df05fe 0x66447d84451205 0x241c0a586e71e8e 0x4c059808700c6) (w 0x25c441813f0892 0xbc06f82ff01aa 0x52e07f812f038a 0x64600987cd05fd))) (q (q (w 0x18f40c8839f120d 0x25c04e88f30166 0xbc06f82ff01aa 0x3fc0a5890f038a) (w 0x2442017c12f0c56 0x4bc0a5802f038e 0x27613088dc805f 0xbfa059c40b01f5)) (q (w 0x219406ac00112c2 0x1ad432985db0026 0x109c4988d2281bf 0xde400082ff0802) (w 0x194c2ed80130c9a 0x35443c40fb8d6a 0x1ad432985db0026 0xe6c07b40d581f6))))) (q (q (q (q (w 0x4540886d0fa2 0x3a41fb830d0b02 0x28d445a863512c2 0xbc32980df01aa) (w 0x3562ed80130d6a 0x37e43280011259 0xeca059c0b301a9 0x21ac223839b0f4a)) (q (w 0x44b740d590f2 0xac419b40f790f2 0xba07dc68514e6 0x1a1402888b50372) (w 0x19c00082ff0d6a 0x1462ed80130d6a 0x32635a83bf0191 0xbc212828d03ad))) (q (q (w 0x32402886b5116a 0x3fe13a802e8193 0xbc51a801101d1 0x212405987eb01be) (w 0x14406480f701fe 0xbfc35a85db0026 0xba008c6b50192 0x46008820706e6)) (q (w 0x442ed80ad0025 0x2ce137802e80a3 0x21ec315804f1639 0x44028862b009e) (w 0x1460bf82308023 0x462ed80110025 0x5d42c08279043d 0x194475d82d68193)))) (q (q (q (w 0x9f415f867d0c9e 0x4be05c819e81ff 0x3fc04a866f0022 0x9f415f867d00c6) (w 0x52c1d088608297 0x18c07f80950cde 0x18e13e82bf0cfa 0x25613a82131db9)) (q (w 0x3c7207fc27504f5 0x225c31586530186 0x220a061c6350022 0x64642c814b8482) (w 0x18cc29e88870186 0x52c43e40c390fa 0x6ae00088828297 0x9ec35b87f71731))) (q (q (w 0x220c0278275113a 0x52c42c88ab110e 0x15ec107862b0186 0x21f40088897005e) (w 0x220416888588187 0x227444181210482 0x37bc3ea8821063a 0x15ec43e81750186)) (q (w 0x30e0088897005e 0x221c22383770129 0x56c5338883111a 0x224c0178011112e) (w 0x56e43e81910186 0x22740dcc04f1105 0x18ac0ad86b7038f 0x56c178888282b7)))))) (q (q (q (q (q (w 0x28c10a850e839b 0xba41df8831001e 0x221c44788050736 0x25842a183f7111a) (w 0x225c0e686330c6a 0x30c449802f0022 0x21c12d41cd82b6 0x111c6e68121012a)) (q (w 0x274c0a588591e3a 0x221c5cc83770fee 0x73431986350a86 0x15ec107862b02b6) (w 0x21f40618893005e 0x211204ac011112e 0x1adc20584010d76 0x197c25341218022))) (q (q (w 0x1c8431c81210022 0x52e0618893012a 0x208c44387291731 0x111c42c86691156) (w 0x15ec43e820f0002 0x1c840908011112e 0x25431c888304ea 0x56e01780c31126)) (q (w 0xe9c756818d0c39 0x18e40a5815b111a 0x25426f85350e42 0x71a04ac0c31126) (w 0x25444d862b0d5e 0x52e31581b88187 0x30c43e89d10321 0x22340d5885882b7)))) (q (q (q (w 0x31ca0d5c15b031b 0x6ac32982371582 0x4444b802f02ea 0x221c31c889310fa) (w 0x227406186330a7a 0x56c446814b0dba 0x19ea0a5c0951136 0x22542ea83390626)) (q (w 0x16b40ff8a6900d2 0xb4c1ea847f0d4a 0x2c144478805062a 0x457589c910b2) (w 0x221441c821702ce 0x193443e814b0186 0xddc17c80951136 0x220c1d78011112e))) (q (q (w 0x1a478e819080d3 0x226c68e887d0c56 0x10140c64069812a 0x347403488870822) (w 0x632034c0951136 0x34740348961081e 0x71c06180951136 0x90c43e40698c56)) (q (w 0x30e2408c74812b 0x362a0a5cb0705e5 0x274c5378ceb0b02 0x59e2238f2e82b7) (w 0x1a444c80951105 0x25630f81dc80d3 0x13620c6c6b3084d 0xe9c68a419184ea))))) (q (q (q (q (w 0x2a220d5c2dd013e 0x2b402f41b984e2 0x269c3d4887b015b 0x5dc0df41c78486) (w 0x26ec22381eb0766 0x71c488417794de 0x49c11c41bf917a 0x71e1bb81e8824f)) (q (w 0x15ec5cc41cd888e 0x119c03441d9841e 0x79e2bc8e7083bb 0x272439482250bd1) (w 0x16cc312881b1046 0x18f42bd8179143e 0x55c0344179841e 0x65e223819682af))) (q (q (w 0x171a0dec1bd037d 0x64413041eb81a2 0x1a6c30e41ff9142 0x80445b836d0bfa) (w 0x28bc15d84bf096a 0x32f441388250eca 0x22841348d371176 0x149c29281bf147a)) (q (w 0xbd46ed828f00ca 0x22b40a28449114e 0xff458383dd07be 0x171c1fa83f915ea) (w 0x82415d420183d6 0x1c3c147879506ba 0x28c053833b0476 0x1d945178b9d096a)))) (q (q (q (w 0x209c412848915d6 0x32f43068e9d1036 0x11241cd81450c86 0x2bac5d440a784ee) (w 0x28c2938b9d147a 0x80e1738ab10a82 0x188c05188ed1739 0xe0c45b4205915a)) (q (w 0x149c14786a50d62 0xb9c102823d0476 0x22b403281bf0c46 0xf4a102c5c70742) (w 0x1e2c102847f0f5a 0x228413480a71176 0x6fc419805b0406 0x22b4032839b0892))) (q (q (w 0xbe42068407028a 0x22bc17b82f30c46 0x91441d82e70402 0x142053c1eb0b8e) (w 0x6e445d83a103ee 0x208404982d11142 0x6fc31185c71cea 0x806457844900ca)) (q (w 0x8bc168828d0fad 0x139c04981f70462 0x22ec1dd83a08407 0x23422884530586) (w 0x2c2c00583b3072e 0xe6c41d88a50596 0x81410188b2840b 0x18b440589bb14de))))))) (q (q (q (q (q (q (w 0x171c100840d114e 0x22bc31180ef03d6 0xf8a100c065037e 0x1ac42b2818b074a) (w 0x201c1de88b70926 0x100c32683a1002a 0x11340dc81fe802b 0x6fc14a80f88317)) (q (w 0x22ec53b80151142 0x20444e987290316 0x22bc311862d1016 0x100c20388a7167e) (w 0x27c118816d03d6 0x5610088ad0b8e 0x7dc0df80cd11a5 0x2ac40df40f98056))) (q (q (w 0x22ec1468f030317 0x1f5c05583a701f2 0x8c445380151166 0x27c59f84070806) (w 0x171c4578201115a 0x80a00ac0ef03d6 0x5c03281bf01de 0x171c00a824507a2)) (q (w 0x34ac28b40f9814e 0xae415d41b98892 0x22ec3b289c10742 0x18346a487a70f46) (w 0x6e43018605135e 0x3e445982cb0126 0x6fc55888a104d2 0x1124453828f00ca)))) (q (q (q (w 0x2c1c0588017028a 0x541e883f907fa 0x7ac2e38245014e 0x273c0c48d72802b) (w 0x100c0df88a7019a 0x2ac7098425080e 0x29e19588b6802f 0x33c20b8dd30e26)) (q (w 0x5c36a81bf1e66 0x7ac01688af0c46 0xa5c0d48b151176 0x542e380691ac6) (w 0x1f3c30380a6802f 0x1bc03682510d36 0x105c06d874f1836 0x6fc40d883309be))) (q (q (w 0x3ccc067828f010a 0xeac45686d509fe 0x5c1fa83f9160e 0x358c05582970c86) (w 0x26c0f581a90d02 0x540348b151176 0x9ac30640178b8e 0x2ac431688a10c0a)) (q (w 0x229c16581bf03e6 0x2c44568035088e 0x9141fa83f907fa 0x1a458a88bb03d6) (w 0x5c45985c7002a 0x20cc012803e806b 0x202c1a0843713a6 0x188c04d862d022a))))) (q (q (q (q (w 0x1032012c26b037e 0x190c01288a702ce 0x2c5445d883b04d6 0x22bc31180171166) (w 0x7ac03280cf006a 0x962e3801500d2 0x6fc01282d11141 0xcc2012c5c700ca)) (q (w 0x109413581bf0e4e 0x188c01288ad0b4e 0x5c4598035115e 0x540348b151176) (w 0xec400540158b8e 0x216c3578b328017 0x228c2a68001037e 0x111c3344017915a))) (q (q (w 0x1a9c3948bb4804b 0x43c3e9828f0f92 0x194c0a2844906ee 0x19740df885b0d5e) (w 0x1a4453866f0002 0xa2400b88a30a9a 0x22dc01783af04ca 0x2e6200bc8b90022)) (q (w 0x22dc017857b0cba 0x228c01ac8b90022 0x111c33488230e52 0x22ec01788b70af6) (w 0x99445c8011002e 0x37bc0b68a4a807f 0x29ac45585431166 0x229c451800110b6)))) (q (q (q (w 0x19a441087d5007e 0x22ec2bd8265088e 0xbc00888b7002e 0x1bcc42d40179172) (w 0x22e40278001037e 0x19637980ac807f 0x5e00b803f1145 0x5c042c0151145)) (q (w 0xe8c1f88e62802f 0x33604c8050814f 0x6fc12584250519 0xbc451865f009e) (w 0x5c45680851172 0x98c03d81b4819f 0x16b461a814f093e 0x179c14788a70fbe))) (q (q (w 0x1d9439482bb1732 0x51415188271046 0x9945228db30d6e 0x22dc2bd865f0cba) (w 0x9fc14b802f0022 0x5c45683a30c3a 0x33c47986591172 0x214451804f037e)) (q (w 0xcd4096850c80f7 0xe441d481b7070a 0xa9c2a083ad00fe 0x109414686591562) (w 0x6fc0178017115a 0x21445c88a3009e 0x107a03dc07b0cbe 0x20043ff8765145e)))))) (q (q (q (q (q (w 0x152a03fc1bf04ca 0x22cc53987bd1b0e 0x1fc2f588070aca 0x258420288a706ee) (w 0xa243578d1d00d2 0x6fc03d88bb0502 0x22dc451804f0cba 0x21445c8011005e)) (q (w 0x228a00bc017115a 0x19f435781bf009e 0x15dc45d88b30056 0x22dc31585650af6) (w 0x5c50d407b8022 0x33e59a806880ff 0x16340b68ac11165 0x10442a5822b114e))) (q (q (w 0x347433e80e10136 0x19bc3578e91046e 0x4445b802f002e 0x18ac02781bf007e) (w 0x22b4451800110b6 0x32046f740db80fe 0x22ac53585431166 0x1f543948035114e)) (q (w 0x111c33488211046 0x216c06d88bb04ea 0x18ac4518001007e 0xbc03d8011116e) (w 0xd603f88ad002e 0x243201fc0a100d1 0x5c4451407b809e 0x76448540a1921a)))) (q (q (q (w 0x82c1a4890a81b7 0x23ec06d890e81c3 0x3e60fa890281b7 0x4562c484b90925) (w 0x6ca0a7c5890925 0x17ec0c281171702 0x1afc2e28589022a 0xb9418c4167893a)) (q (w 0x158c17b84e10a92 0x53c25b816705da 0x17ec0c2805900da 0x4424e811515c6) (w 0x6342e286830d7e 0x23ea08ac64d0b12 0x45435240df81be 0x45632686bf0b8a))) (q (q (w 0x53e22d846917e9 0x193417f83a508f9 0x232408a8599066e 0xbfa0b3c64d0d7e) (w 0x45435f816701f6 0x56409b84cc81f7 0x45407d800106f2 0x67a07dc9410d7e)) (q (w 0x53c26681590022 0x1afc08a894101f6 0x3ee32686bf0d52 0x1afc07d83930d21) (w 0x12dc24940fb8c9a 0x3ec24b869501f6 0x116c1ac40fb822a 0x193435f8337092e))))) (q (q (q (q (w 0x166407dc0fb022a 0x3ec2348492822b 0x15bc27640fb822a 0x14ec4a4411589ae) (w 0x259a0a7c6bf071a 0x1ea0b3c9070a9a 0x3ec0df80110dae 0x4dc0a78d7a82e3)) (q (w 0x137c299846908ca 0x1afc00881950b26 0x29bc005418582e2 0x35c2e3400b9376) (w 0x2c3bd83090032 0x17ec1b684c3097a 0x18c14081b303da 0x210447c85c30fce))) (q (q (w 0x5c40a788fb0596 0x3ec0df801100f6 0x19f42368069086e 0x15340b386bf0c9e) (w 0x6fc35f818505fe 0x1afc327867b01f6 0x1ec05c85c68017 0x3ec0df801101af)) (q (w 0x54c1608220829f 0x14c429d814a82cf 0x172c0f881ef0bea 0x18c1c3817102ce) (w 0x53c1bc867b0c2e 0x2c19b81370d7e 0x4b411e414b81f6 0x54c26682c100b2)))) (q (q (q (w 0x17fc2fd851f0b96 0xe1c0a783790296 0x1afc0058337026e 0x3aa005c0fb02e2) (w 0x17ec2e585c70806 0xe1c008807b08ca 0x6fc691800b0066 0x3ae0b886bf01f6)) (q (w 0x14c026822105ad 0x134426683ef094a 0x2c2328033070e 0x3ac07d8d230d7e) (w 0x8ec0c481228017 0x25140b880338472 0x2e075800b00e2 0x116c031819506e5))) (q (q (w 0xde400886bf0016 0x4407d81bf01ae 0x176c03d8e868017 0x3dc487404d8022) (w 0x1c60c4852a80c7 0xecc1da808d05a9 0x174072810081af 0x283c25a84890702)) (q (w 0x1e9c3d087230f8e 0xd8c38e879301ae 0xa94030876d06c2 0xe6c69282a31b5e) (w 0x1860a28279088e 0x15c40d28d2b0395 0x1db41cc86c90cc6 0x122419d82d50ed2)))))))) (q (q (q (q (q (w 0x12d44d58087011a 0x28bc1d983b5141e 0x208441287490f42 0xe6c0a28061104e) (w 0x18613c824b088e 0x362046c0ed1321 0x1a2014c02902b2 0x103401440d78216)) (q (w 0x3a1c2e481168053 0x114c67285731d42 0x24e44b6806f0596 0x5640148403082e) (w 0x994124808d09ce 0x190c486802d03b6 0x1c344d2826111e6 0x8bc03d81bf1066))) (q (q (w 0x3ccc11880ab00d6 0x18741d3841280df 0x148428e869b1c86 0x17242fc85fb0a76) (w 0x12d410b836d133e 0x11fc3b28a2f0576 0x3a742268827104a 0xa3c037814516ee)) (q (w 0x6fc321806b0476 0x243447980ab139e 0x9840ea81db00f6 0x924117823104ca) (w 0x1c344d288b91e66 0x1d42fa406f8126 0x9bc739893880eb 0x122046c4470c86)))) (q (q (q (w 0x12640df40498872 0x3ae35c81be81cb 0x25b2076c2a7037d 0x24b207bc6f9005e) (w 0x1fdc435813b1156 0x259c20d80ff0482 0x1adc07b801112d6 0x25b42fb81bf05fe)) (q (w 0x1fda07dc8ad0df2 0x9d42bb880715e2 0x3ee07d896e8203 0x6fc07d86af05fd) (w 0x3ee37c896d0bee 0x208447980270d2d 0x20ac1b587d50c86 0x259c008896b0aee))) (q (q (w 0x6fc35b86af01f6 0x17dc17f8ac704ea 0x22b407b86f912da 0x21ac533892c804f) (w 0x9c3fb824103b2 0x3de456801112d6 0x22b40138a670e01 0x47c5dd823a81f7)) (q (w 0xb41798f330156 0x21ac17f8e13067a 0xa8c03480fb0482 0x6fc45680f713a6) (w 0x444b580270bee 0x9c56382fe804f 0xbfa013c02f0bee 0x17dc315802714ae))))) (q (q (q (w 0xa2403440278a46 0x3ee13f806881ef 0x6fa05ac32f0169 0x4443a410b8d66) (w 0x125c0df411f90ee 0x4b620185ba8247 0x18b20a5c58d02bd 0x56647d814f8682)) (q (w 0x240c42082eb120e 0x59e013890082bf 0x1ba00ac2430029 0x16243f3406f805e) (w 0x6160088ed482e3 0x52a0c6c3fb03f1 0x1424056414b8c9e 0x2fe29980be815b))) (q (w 0x7020c3c011030d 0x40544195881a 0x67e2b482ee8153 0xd0a0d2c6270781) (w 0x1a995b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,38387564200843729930059784),(5,16980516960),(7,16711630906),(8,2040049),(9,16711024704),(10,991297),(11,1548328),(13,321026691471165795757430551742639771259846994690179078),(18,14020088505352818696252),(19,14227767361),(20,905307647674294368),(21,16980599013),(22,10671562817),(23,2039852),(25,104464410345574),(26,2039848),(28,19948973277235043740205060),(30,9445732883617782431840),(31,14295408668),(32,1153058409174081632),(33,112160656171053),(34,267918644973835445682101410525890890516797705836167174),(35,572025880273715260),(36,314473344153930992212609875974),(37,32040223973972566092587012),(38,141303418388576),(39,8523808833),(40,15302033453),(42,1032556845329101552400173072469),(43,9482747978302399094932),(44,11678236816),(47,16711360576),(48,2085289833863391289435583135076447450933993478),(49,138552693424252),(50,16711360608),(51,16979787800),(52,1277980),(53,118757524684948),(55,10268639276),(56,1071984269831037030),(57,9445732885817342435424),(58,633898146676459638310974324833),(61,16644038776),(63,1744936),(66,991272),(70,5030532795504687953700624353681453),(71,19948530528352378747404292),(72,8560307165983075516461),(74,14093884495994810753071),(78,103908144267308),(80,1135043452049293340),(83,1031442526463664276),(84,4612122914324513792025),(86,1139547610291576934),(87,2341916595716194252622125408433896275243696752938277126150),(89,136897586765883),(90,8892375604550803562701),(91,138554572963952),(95,9445818462457472614502),(97,12986944727088997507104),(98,9150616453602135777341),(100,126035128835757661770555421),(101,14496768150),(102,15302565933),(103,1540124),(104,1769625),(106,5111692152640044027044091629371416),(107,8117414157133011845148),(109,911200040096013532600430075945),(110,2576175538829464432596203228962822),(111,116561655562312),(112,131944684036137),(114,122609975935072),(115,104466222637159),(116,125358553890916),(117,141303418437728),(118,12819325054),(120,1080995317913477223),(121,9445872513899808006240),(122,1343591),(123,16980090908),(124,117661972496470),(125,12685107228),(126,1211526579919355970),(127,15385147562956887007273),(128,309519165702428374188687728676),(129,14020088508101261893661),(130,139104060407995),(131,13577312605488040747049),(132,9335174023512827011136),(133,141304223744096),(134,8117522257818525302908),(135,2292152471272627305893066048929821),(136,1585320401322631191),(137,945892580172179116144766713887),(138,1603340297994346532),(139,77380144857966262831267884),(140,37783101282031965806698569),(141,4686035998007800537148),(143,83570937692184),(144,9482747976102569623648),(145,122610244370528),(146,9298190421031528144920),(147,12752085095),(148,122609909063777),(149,7464563110583809123090600611545136),(150,990909029164458080),(151,16643522585),(153,103908144267292),(154,13577312605488040910893),(155,139103926198368),(157,111225787599526601201098800),(158,108203214796074094030086185),(160,684593326741225496),(161,2393604136999695111361822189682710),(164,125351036985369),(165,1139541563380900010),(166,136903694819430),(167,2555883227216729698266020896645126),(169,95668317397088),(171,88520954478620),(172,33233255777850113552293442527905185798),(173,15385147562958698946601),(174,88521156264033),(175,4624919288420335091141999254478912),(176,945881095376780154737839562781),(177,12618523297206093144134),(178,65289410710586955327021152),(179,1736788),(180,37783433305411993916276796),(181,15237474508084322050083),(184,1139543212647858278),(185,38388006967745193089605705),(187,8458074320261523908317771033026566),(188,21104030014091578238553141871695437830),(189,881503981134250965965486792740),(190,12684861484),(191,15302172717),(193,89464310896957067614248968),(194,1085497817693896824),(195,77380587593333732640620646),(196,11745419366),(197,12550586494),(198,1121515617716453441),(199,1062975419630534700),(200,14020088501504192290861),(201,13208400243661657137222),(202,77380144785889425058111584),(203,309521885785522513701937455140),(204,38386973855493776128344084),(207,4612194984016065560624),(210,15237582624166085582918),(212,6896331258171544282509864727724052),(213,125908377215129),(216,31241002605526448852814686713990772068520819179545),(221,16107118704),(222,77380476912861037133086816),(223,2080894),(225,2292174755704602402217194485432326),(226,16710631448),(227,309519165554831903600538918953),(228,14227611673),(230,309519165554800378403147325481),(232,38388006967746290453422121),(233,309521886228262385869476298788),(235,1540199),(236,111225787599524400567001129),(238,121510329843740),(240,136349642924073),(243,14020088508101597700156),(244,37783101241492970278330409),(250,963886878691082305),(262,742796666782169733297973993489),(269,131955623329888),(270,132503030710316),(273,16107577389),(281,13134644792563807830084),(287,309521885859327508242703425577),(294,11584834534455803985946),(295,77380144857964065217855693),(301,81368155897884),(307,140754200109152),(310,130306423800013),(317,15385147562956551462953),(322,132507057627180),(323,132507057872940),(325,15975632544290010636324),(326,1135011022429716525),(328,812186592452325406393152118854),(332,77380144776890474221011040),(333,500916747894234213338466006974054342574086),(334,124809067012292),(336,9298240007368016109613),(337,14020088508101597437981),(345,15385147562955544797213),(346,9445818464106740031689),(347,132507057823788),(359,130307497500716),(364,3800475185030400884740),(365,137454658797772),(367,1053968221517553861),(377,14362935495),(378,13423403111),(379,14362927207),(381,137454323146854),(382,10201538584),(385,15369281580),(398,4685981958111746170921),(400,9298240007368015970349),(401,16644243480),(402,1765436344710070278),(403,10201587736),(404,77380587633865029775368294),(405,4612231018861069557805),(409,12618036868861838114889),(411,15705260236),(424,9445818464106941358256),(426,8560320698774942449828),(429,29319919473868721944264712),(431,1841997538375368710),(432,1837526928123854914),(433,1769972933713297474),(434,309521886523486867637536563285),(435,12987016787981905403921),(436,99136086636484344456749124),(437,37783433332437438158970921),(439,12987070831176427577376),(441,15302074413),(444,139098422247448),(446,13577312600538829135913),(447,12396644407632368042000),(451,132505178579040),(452,1806001730732261442),(453,118211795427476),(454,132505178546272),(455,114912455172192),(457,132505178087520),(464,16979796012),(475,136352193511448),(481,1121526064956866662),(482,118207768854624),(498,9187478466036227424352),(499,125348620902437),(501,136903493492838),(502,138550947848237),(507,136903762042976),(511,1121522215592468628),(512,136903762026592),(513,119311307055200),(517,136903761928288),(518,119310501748832),(521,9150562459341049888865),(522,8006850814871858249825),(523,10738671752),(524,1139536613295833132),(536,267425577441638605167442239513),(537,12987070831176628543513),(546,140754200223945),(554,27404360062709431466254141568975897514718521327620),(556,121510733455456),(558,121510732996704),(565,121509793472608),(566,139103053258848),(569,139104932765849),(571,279804977465557526442846486548),(572,8154442781860312612961),(573,9298154428527721807969),(582,13577366650331427348521),(583,1711436585126076507),(590,140202699120736),(593,1531292598890307652),(594,1144036915530088606),(597,38388006967749042118295600),(603,122610379333728),(604,122610379268192),(605,122610378874976),(608,141302076940384),(610,4605269960899894192796785007406351595700535300),(611,9445732885817342951520),(612,8191345279406278180960),(613,9445732885817342558304),(615,1157564758855909473),(616,9445723876418527690848),(623,15369789542),(625,15772442726),(632,1603406818917769252),(636,139103590563942),(637,14497259673),(642,262470491963644309505084358662),(645,1121522214451314790),(647,1711436585461309485),(655,131407277252710),(660,1071984269831225446),(662,1044959371652808806),(663,2555858464789129480679957601501188),(664,1071980969417031782),(665,132506789388390),(666,136904835899494),(667,128108474212454),(670,136904835670118),(675,1080992018976014439),(682,128452869835063674763231274),(684,1135012122008191096),(688,14496768148),(698,20771662138204163540961468759979401222),(706,1531292598890307604),(720,139100905013306),(734,136343804248089),(736,13503584176538450182190),(737,132507192090726),(739,1245305),(740,140203907735654),(743,140203773485158),(744,14429659232),(745,140203772993638),(747,1144046262788374702),(748,13023973340269211557975),(750,77380144776890473952575584),(752,37178453904783913989587012),(758,37783101313559911037673501),(761,12101501001654193037329),(796,140754200338534),(800,1031441426146426982),(813,1220711),(821,188180789725234124029280960516),(822,172884213875433254147312925806834588450822),(826,29319919527918515347783700),(828,12987016787981905698833),(837,38388006913700346145906724),(859,141304358969440),(862,141304224751712),(865,1139539363417989184),(866,38388006967746290587639849),(869,32039854976030798694629380),(871,1787965338231554052),(872,12629004745081068440525784533113552900),(883,16980598910),(884,1135009365041324077),(893,14228119617),(900,1761383),(901,68723839311896),(906,262470491963644309505755635746),(910,3350811),(912,136904567357542),(916,3481969),(917,3514697),(918,1139547055435218972),(925,3547433),(926,3219755),(927,34156213151735781605613604),(928,3350827),(930,309515537707317774504882896908),(932,3547437),(935,3383611),(937,723422461793713631632501063672397155931145749327559917574),(940,3350847),(942,15237506057473788289046),(944,136903627710566),(946,3547457),(947,3006801),(953,900824939506114708),(958,3449161),(959,3514711),(971,1121517267924459716),(976,3449173),(989,37783396506503284814880809),(991,1085496716101468262),(1001,12987016787981905764384),(1002,3449189),(1031,13134590743870720811049),(1035,108211478892378172974243878),(1038,12752109671),(1045,13134568225872583958569),(1046,963853891127795736),(1047,117655730970688),(1050,139103993217126),(1055,2150175607069896720337866078683142),(1063,137454323163238),(1076,1085496718383431782),(1109,136902687793254),(1123,140754200223840),(1129,137454323122278),(1137,12138489076939800231958),(1140,107598567364772951415431209),(1145,12483231802),(1164,1062975420436652134),(1187,1139536613565079654),(1200,140754200207456),(1241,4612235524110300315740),(1245,3416405),(1250,1360021),(1252,3383655),(1255,1360025),(1257,3416445),(1259,3514709),(1263,12101528030949210136584),(1267,136354743484481),(1268,120960776315028),(1272,137454121869525),(1275,4685968447312595968073),(1284,3383679),(1287,12986944728738130567197),(1289,1556633),(1293,1745084),(1296,1661896990164615260),(1299,4612172460518827106333),(1303,3514721),(1314,140754200223957),(1317,1343641),(1326,136904567357641),(1329,1540249),(1330,14295449750),(1338,309521886043610277204814233612),(1344,13134568225872584286281),(1352,27918278774),(1364,1711437685778645052),(1383,12618104422856248696854),(1384,13577312604388260847633),(1397,3383639),(1406,12987016787982039982112),(1408,1153058409174204617),(1411,14429962393),(1430,1556519),(1439,14295728281),(1454,12544348973407935283220),(1478,12618104424505784590406),(1484,13577312604388260913200),(1493,9298154428528259072029),(1520,1121515610670022720),(1521,99136086609449551411879961),(1530,128657491853376),(1535,1157564209166270528),(1549,16779067607),(1551,11678310503),(1562,136904567349449),(1583,8707854107422026203217),(1586,136347495243801),(1592,9187541524128665870537),(1593,139100905013276),(1598,66498742336049359281422377),(1602,1603340847750127651),(1610,14462814868371346866222),(1625,4685981958111075426377),(1630,1711436583582261277),(1631,1603340297994346537),(1634,4612068861783069401113),(1636,16779067611),(1640,106390084321065884673318929),(1646,37783433377461889225039913),(1648,562999986905186364),(1659,12483272765),(1663,8032096675049588280127517135863814),(1679,1139547609755222205),(1692,137454121836757),(1696,37783433305408145155653652),(1708,140754200207561),(1720,309519165960682791220285775897),(1741,34156139261161302376448008),(1752,1121517267924459668),(1771,12544348967910376710164),(1792,1157562001888608320),(1793,1139539913710534820),(1832,4685981958111478079561),(1836,12544240880419607224340),(1844,1117021365079736440),(1849,309521885785499995703800725549),(1855,34155881083312061513310249),(1860,1157562001888378944),(1862,1711436585864364092),(1865,136903761911961),(1876,107599010140682712871411717),(1878,136904768659655),(1883,139104127590618),(1893,905319193217540233),(1923,11806605293655255547936),(1940,14497276057),(1943,4612235524110300184636),(1944,118761685459092),(1945,1253479),(1947,13134644787066249257001),(1948,118757994471572),(1953,16980410521),(1955,34155881083312061513179161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1520d8c6290361 0x19640df405593a6 0x6d632a81be8367 0x6fa0dbc657037d) (w 0x1ac40df41b98d5e 0x75634c81be8383 0x6fa0edc69b037d 0x1a8c0df41eb8d42)) (q (w 0x7be34e81be83db 0x6fa0f8c5c9037d 0x17340df41f38b8a 0x7e634f81be83ef) (w 0x6fa0ffc5d3037d 0xaa40df42018556 0x8162e781be8407 0x6fa103c6b7037d))) (q (q (w 0x1aac0df4209893a 0x85635381be8423 0x6fa10bc6a9037d 0x1ab40df42198d4a) (w 0x87e34284a4837f 0xab2110c6850bad 0x1a1426742258d0a 0x9162388068846f)) (q (w 0x1a204dc09b00d1 0x5540344097812e 0x5460a8806882ab 0x1a2124c45d00d1) (w 0x11b4034424b88d6 0x1a60be806884a7 0x572021c0ef0085 0x3bc23d415d81de)))) (q (q (q (w 0x956077847882fb 0x45a077c0ef0519 0x64c0d84257850e 0x6c61748aeb1392) (w 0x2aa474480f50c71 0x47405e81a881eb 0xba419983d70326 0xfdc481882f0736)) (q (w 0x23ec45181d10c6a 0x206c4e48aeb0026 0x71401788210f42 0x74445140418082) (w 0xbc00980411d12 0x18e409086368083 0xa3c07340bd8a6a 0x12ac362826507da))) (q (q (w 0x39e451890f0af6 0x1af44fb87091205 0x16cc47d863501ce 0xbc00880e10026) (w 0x1c2420a40e79146 0x1b2a08ec05f075e 0x4dc701816d0306 0x243c01586bd0cf6)) (q (w 0x179c2b2857b0ad6 0xb3439b87f5120e 0x69416282cb058e 0x23e44208cb30006) (w 0x4407080130b66 0xba40e28023005e 0x23ec08e83f71206 0x18ca001c0e71146))))) (q (q (q (q (w 0x4407085470256 0x15dc54087d50ff2 0x23ec009802f120e 0x80c60f40e79146) (w 0x1874040823b047a 0x3a24118863309ee 0x140c0188c5e823b 0x18cc0e783070a02)) (q (w 0xba40d887430ef2 0x23e4481882f0736 0x4407080e70026 0x23ec0e28023005e) (w 0x5b419c80031d12 0x4de07283e48257 0x199c09b84370255 0xfb45fa804101ea))) (q (q (w 0x18ec0d981b5036e 0x39c00182f50c32 0xbc009890f0af6 0x3d632d811c8083) (w 0x10600180e70082 0xc020802b01e9 0x2ffc06d404181ce 0x2f8c3be86350ff2)) (q (w 0x71401780130022 0x105445188fb05d2 0x85a073c05f1206 0x39a078c21901e2) (w 0xe00183af0e12 0xe00180411145 0xc2058e890c69 0x39e52e89068083)))) (q (q (q (w 0x102c0178013063a 0x10645180410006 0xa040ae8d1f18f9 0x228c0bc890f01ee) (w 0xebc47c884107f6 0x4c001802f00be 0x12ba07ac1d70082 0x112409f86490bb2)) (q (w 0x46c48780f70b42 0x99407a8903090e 0x10400985b303ae 0xe6c33a40f5838a) (w 0x224020813f0892 0x95433d4089838a 0x3c419783350aae 0x3dc044847f0432))) (q (q (w 0xebc00886e717fe 0x1552044c0f50082 0x131416c81a70b5e 0xcec66e88a281e3) (w 0x1e8422383b30c86 0xe6c2bd80251042 0x2ec567411b9206 0x46c07880c30902)) (q (w 0x190c5ae83b30116 0x4cc57587a1145e 0x206c4108823104a 0x15ec22380250152) (w 0x4c4208089121e 0x10400182f9005e 0xe6c4178265038a 0x111400140899206)))))) (q (q (q (q (q (w 0x1f5441580e68177 0x243c2bd80251042 0xfec45180bb17fe 0xbc00982650112) (w 0xe07a80410006 0x75a020c2790151 0x1af448740038006 0x4c1658f47198a)) (q (w 0x10427c890e8113 0x18e404b812100fa 0xc0e2802f0e42 0xbc116817f045e) (w 0x11dc2188be080fb 0x18cc1f3853d11f6 0x15dc00181c50c6a 0x21c009802f120e))) (q (q (w 0x114c0b940bb812e 0x3d1c2d08e89121e 0x1f40e280130112 0x4fc0cc8e008113) (w 0x102c48180a90892 0x22447d8761029a 0x71404380970176 0x241c03e82650006)) (q (w 0x2f2044c02f00a2 0x432054c0890006 0x243c14086330cee 0x574020853500be) (w 0x714017805f075e 0x2a4001808900fa 0x72c1a286d08083 0xb14285816d14ea)))) (q (q (q (w 0xe6c6a083b30116 0x38406d87611206 0x4447c88411146 0x4cc32180890006) (w 0x208c39488270e92 0x334422388210f42 0x15ec0128825145e 0x31cc4878265005e)) (q (w 0x4c0e2807d0082 0x39417940038152 0x138c10282190a62 0x1874041825e8083) (w 0xf3c2608b0080bf 0x59c16e84050132 0x264053407d8006 0x101403e831705ee))) (q (q (w 0x150c001816705ba 0x101416e829c80fb 0x5f2041c00302ce 0xf3c1e5842b06ae) (w 0x1f40418c710132 0x59c202810905ba 0x1af44b0407d8006 0x6bc39e8c948107)) (q (w 0xc6ac81668113 0x13dc118408b97fe 0x29e0b189c50c3a 0x205c2d6847f0431) (w 0x272405381810a32 0x20bc4ef877915d6 0x2184011863905d2 0x240c00983770c66))))) (q (q (q (q (w 0x3340018167148a 0x22c47d802f0106 0x2ffc37388a308e6 0x3da045c00302ce) (w 0x28bc50d8afd027e 0xddc243837d0ffe 0xc0b380130106 0x20e0e2802f0116)) (q (w 0x291448140a79146 0x241c0018167014e 0x29c6ac88fa814f 0x228a053c00302ce) (w 0x22c009802f063a 0x59c47d83eb120e 0x20d436140a98006 0x8c6cd82c50f2e))) (q (q (w 0x441d188a301c2 0xbc2bb800302ce 0x2a40098377120e 0x2ee0e280a70d7a) (w 0x240c0548083120d 0x18da041c8a30176 0x394448183f30a8e 0x1af405482f90106)) (q (w 0x59c0098011014e 0xbea041c08b0006 0x100447d89031ca2 0x424015840507e6) (w 0xc0b380130106 0x1f0c57e40838116 0x20fc2828aeb0272 0x8cc24782c9008a)))) (q (q (q (w 0x11626a85730276 0x20fc282843b02d1 0x22e32180b303ce 0x29e148883f11c5) (w 0x16b412f8129037d 0x15e40f385e504ca 0x23740d980ed014e 0x1f640c980450116)) (q (w 0x23e43f288250ffe 0x20c487840910c2 0x3944174882f06ee 0x240c009840511f6) (w 0xc0b3840107e6 0x116420835f0ede 0x50a045cbe31145 0x2182053c1390912))) (q (q (w 0x4c20084090116 0x240c20288fb05d2 0x2a6001816707e6 0x1fe428c81df0bd1) (w 0x16d43bc877d1392 0x10041bb80a90167 0x23ec1748013105e 0x59c1f98903080a)) (q (w 0x3b40df40a98006 0x33dc23f80bb8366 0x274c22581e7095a 0x2f63be87c70ef6) (w 0x944113850f0359 0x237467b8643049a 0x38c14f847f0176 0x1c743a0875906b6))))))) (q (q (q (q (q (q (w 0x14141b0801f028e 0x394447c8841017a 0x274c3a780a9014a 0x64c5758b8d0ef6) (w 0x240c17487791392 0x1f1c21983f3105e 0x2184041890f0efa 0x101447d83770812)) (q (w 0x4c00181670802 0x15e40e18714803f 0x179428c85e909ba 0x64c00f85ad0a26) (w 0x2bac4e487f9171a 0x23e442087790efa 0x10041bb8083121e 0x23ec1748013105e))) (q (q (w 0xfcc48180a5080a 0xc0b3840910c2 0x28bc1b7401f8152 0x277c06080c7008a) (w 0x243c20488610be6 0x4c20083770106 0x240c20288fb05d2 0x2a6001816707e6)) (q (w 0x7c05e85ad0eb9 0xddc041890f0ef2 0x4c20288fb1ca2 0x59c20083f31206) (w 0x30405340bd8006 0x218405e89df0152 0x4c20083770812 0x101447d82e9105e)))) (q (q (q (w 0xc0b383f31206 0x29605280a68153 0xf6426e85730ea5 0x1dbc3bf801b0522) (w 0x21042f9835f008a 0xba4052837711f2 0x2184041890f105e 0x23ec1f989030812)) (q (w 0xc0b38401080a 0x94200dc0a90026 0x237467b80e3053e 0xe2405d871b0eae) (w 0x10cc309860b08fe 0xf645c681930b5a 0x27243ae87c707ae 0x1de43be874f15d6))) (q (q (w 0x39441bb88f90036 0x243c41782e9014a 0x240c20488610106 0x100420288fb07e6) (w 0x2a4009800302ce 0x30400f89de8037 0x102443083f31206 0x100420288fb06ee)) (q (w 0x7e009800302ce 0x7c00d80b30115 0xfcc481882f05d2 0x23ec1bb840910c2) (w 0xc0b38401080a 0x155c150401b8026 0xb3c00883c3079a 0x6dc16f8bf50786))))) (q (q (q (q (w 0xe9c30e855d0442 0x14b40fe80830022 0x101417984df0a52 0x14d4001816707e6) (w 0xc0b380990036 0x7e01f825a8037 0x1fdc4e982b30a1e 0x4c008802f01b6)) (q (w 0xc0b38401080a 0x20c487801b120e 0x143c151801e8037 0x6e00d88a2803f) (w 0x19b412c8d391205 0x37414784d311ba 0x60474482390d16 0x1ce43fb819b1732))) (q (q (w 0x286c011826504f6 0x18d447d890707ce 0x23e442083eb0e42 0x71400d800302ce) (w 0x20c48780130af6 0x8e017801101c2 0x59c1ff807d007d 0x12ac74440458006)) (q (w 0x6c13c8d710c6a 0x20c487857b038a 0x4c017801101c2 0x18d203ec02311f6) (w 0x1f401f863700ae 0x11400d800302ce 0x7c74440458046 0xc743ea88210c6a)))) (q (q (q (w 0x8c02289071e6e 0x243c00181670026 0x228c017801b0106 0x2fd40fd87be8007) (w 0xe4c1c382f300b2 0xc0974013871a 0xca42e180748037 0xac0c385930a66)) (q (w 0x2440b8401f8016 0x6d419b402389c6 0x441914045836e 0x171c63288b880af) (w 0x15e008805700eb 0x1f610a80ed01dd 0x2eac2ad8557167e 0x1bc03d83571cd2))) (q (q (w 0x10b479981bc8107 0x8d411f80408117 0x16406986430052 0x3b410184b711e6) (w 0x55c04d82150432 0x20c2ad85571322 0x9d40458e69030a 0x243403d802d00de)) (q (w 0x444d2804d1172 0x15c1ab84370016 0x188c0ad8a908053 0x161c1438903120e) (w 0x92404d8bf5078a 0x2c4878357086e 0x155c03e8a1a8083 0x22c5fa8bab0ab6)))))) (q (q (q (q (q (w 0x11c1ab800b01d6 0x2c487843704f2 0xa400a88a30082 0x154548404180ae) (w 0x188407581bc80ab 0x11640b380550c3e 0xa1c4838bf5085a 0x2c4878041056e)) (q (w 0x541ab8565086e 0x18f44d940298052 0x1140de83368083 0x39410c405781d6) (w 0x20e101821480fb 0x17ec214821f03d9 0x27a201ec029007a 0x13a045c03f03ba))) (q (q (w 0x2c1c4be40a5802a 0x14a403e82f2814f 0x15f42b5836280fb 0x2541b3829b064a) (w 0x2824517872902c2 0x202440988110e9e 0x44c05740958c5a 0x20245048813145e)) (q (w 0x2be04d822e8153 0x2ce04d803f01d1 0x22ca05ec0ed1425 0xbc4f340c18486) (w 0x3361018032818f 0x273c20b81891d95 0x376206856081b7 0x31a071c17f0455)))) (q (q (q (w 0x18d2028c0b300a2 0x21c2059c401040e 0x100c27d40e58292 0x1940a28f0681cf) (w 0x263c109805104e6 0x3044c880c70022 0x104449940e981ca 0x9c31a84490fa6)) (q (w 0xa8c4c984730372 0x28bc0728065028a 0x3a43af876313a6 0x263c0278051018e) (w 0x241c06089910022 0xf601e84d0804f 0x23ea028c2090329 0xa6417140c181ba))) (q (q (w 0x37603480ae818f 0x22e0b384030115 0x19fa072c0031219 0x1b9c085825301ee) (w 0x3c603289a501d3 0x394000802f10ed 0x45c1428bf481eb 0x842084c1f704ae)) (q (w 0xde443c410d8406 0x3a6074890e8227 0x1bc08dc02f03c1 0x3742e3411d81ca) (w 0x3ce2095c11d01bb 0x55c08c8939081a 0x3f401d412f933e 0x74c3a280070c7e))))) (q (q (q (q (w 0xee165847706f6 0x640fc8b2d0335 0x103406c84d10992 0x10fc227803b1272) (w 0x82c0ba812f086e 0x1ce4491815704ea 0x3fc3fb837d06da 0x25ec072808b133e)) (q (w 0x66032809b078a 0x16406c806d0079 0x86404184b70972 0x39a40da81f3042a) (w 0x1340ab82490496 0x8402e83088107 0x1c22788f308aa 0x39641d984a301f6))) (q (q (w 0x1d2439589d701ae 0x1d143ed87d90062 0x5d449c82cb09e6 0xe6c49180270b02) (w 0x8620685dc800f 0x59c20180c70259 0x1340418021000e 0xb41e2897b0032)) (q (w 0x9c0ab809b00ca 0x4ac07282750416 0x3384227803a800f 0x1fdc165811906fa) (w 0xfdc07f886503ea 0x258431a886b0816 0x78408f8863040e 0x9c0ba8275000e)))) (q (q (q (w 0x394095820b0482 0x1c0788112800f 0x38a003c0e50482 0x4ac01387bb04ca) (w 0x26c1e289030c46 0x3a400380150b8e 0x22e2003c007002a 0x228c00a8019806a)) (q (w 0x14c0284007800e 0x188c2b980548063 0x7dc40e81f08077 0x12ec10e8117007a) (w 0x45a01ec2090972 0x8440db82010026 0x45a009c1f10432 0xe34018819503ee))) (q (q (w 0x210401e801302b2 0x240c01d890b0c46 0xc6072816708a6 0x12dc47d814f0025) (w 0x21040148031081a 0xec48586230b8e 0x3940b384531206 0x2b3c05180ca8027)) (q (w 0xb2c1d9879d15d6 0x394481839b0c46 0x4240a9402988fe 0xa447d838d0042) (w 0x332010c2090246 0x1cc1c6815302be 0x9c01084c70996 0x242c07289030c46)))))))) (q (q (q (q (q (q (q (w 0x202c31680e48043 0x23ec16583b31376 0x171c0098021081a 0x240c01d839b0c46) (w 0x394003816708a6 0x59411e4013804e 0x2b3c47d80a30476 0x188c23f82090052)) (q (w 0x39ca010c0e51206 0xa62c082cb0bc2 0xc60ca81f70219 0x23ec018840d0041) (w 0x9e406487ab0052 0xe6c01d890b0026 0x3942e380271206 0x4e003816708a6))) (q (q (w 0x4c010cf43121d 0x39c07285c70ba2 0xea009c0e50b8e 0x39c0b3402988a6) (w 0x3ac487890b0052 0x174448180130216 0x1c01380e50b8e 0xa61b9806e8027)) (q (w 0x7941bf87670b81 0x5ec65f88e9101e 0x1d243ea820d0396 0x4d40c888271042) (w 0x114c06481e90fee 0x15dc139820b02ea 0x4c12180288063 0x44c018811a8053)))) (q (q (q (w 0x5408f40318002 0x59c00080290062 0x1e0098007004e 0x1c01480b303c1) (w 0x4e01a80078026 0x22e2014c017167d 0x1e0038013010a 0x4e017806f10ed)) (q (w 0x972018c1b51cd1 0x1aa01dc1b301f6 0x240c04380b107fa 0x181431188fb16ba) (w 0x208479785750f42 0x21043218cbd04e2 0xf6072845311f2 0x218401e80bd11b9))) (q (q (w 0xc05088a3121e 0xf60b38007004e 0x216c00bc01714c5 0x7c408380b6809b) (w 0x2c1c09440518b5a 0x6cc07680bb04c6 0x3aa4297810680a7 0x22ac05b884300ab)) (q (w 0x20ac41187290022 0x20843ea8c8509e2 0x1d240e581a1034e 0x82c2238191104e) (w 0x190c0cb82750b02 0x1760138175000e 0x20ac411872900a9 0x69c41087d5190a))))) (q (q (q (q (w 0x209c3a481cb0342 0x160410584470322 0x23202ac17504ea 0x14c479805d01b6) (w 0x1d240e5819d005a 0x5d413a820b104e 0x20843ea882b00a2 0x64441187290b02)) (q (w 0x1960138007088e 0x321408a81e50111 0x47c41b810700aa 0x72c41584f100ca) (w 0x208c3a487d50e52 0x9d40c888271042 0x59c00384470b02 0x5408e81750416))) (q (q (w 0x14a032c027007a 0x1da037c559024e 0x18a039c0591d96 0x5408e806506e6) (w 0xf400a8019007a 0xa4c429803880cb 0x23cc01b805d190a 0x13c40e7805302aa)) (q (w 0x1d240e581e3033a 0x1d9415d81750b02 0x9d4098820b104e 0x20843ea8f3700a2) (w 0x111c0c888230e52 0xde02d8027000e 0x20dc01d805511e5 0xcc01b815d023e)))) (q (q (q (w 0x13c479b828f033a 0x1d243ea82bb0396 0x64441388210eca 0x1c223858104ea) (w 0x82c032813102ce 0xf400a801302ea 0x30c0534033804e 0xaec1498505051e)) (q (w 0x2b4437488f306ea 0x28bc3fc806f06fa 0x16b42d785b50eca 0x1cfc3ed87d90faa) (w 0x39fc49d88ab101e 0x269400880b70aee 0xcc0318855124a 0x54009820b02ea))) (q (q (w 0x9c0b38007007a 0xce02680650262 0x1eec79786430139 0xe2c13289030c46) (w 0x2184226809f1436 0x28407288a3121e 0xcc00380270006 0xe641082a2806f)) (q (w 0x5401dc3730025 0xe40a0403d806e 0xdac41586430faa 0x1604080886507d6) (w 0x4c43b811f02ea 0x9c01e8015075e 0x1e01b8033000e 0x54003803b10f1)))))) (q (q (q (q (q (w 0xa442d4007806e 0x392003c033000e 0x6c00340298b8e 0x16f200dc0070482) (w 0x1c00d88a3006a 0xdcc43083a1000f 0x54009401b90c2 0xff4794401b8036)) (q (w 0x1c1b980668067 0x90407240078036 0x1c05c85c7000e 0x1c0428019000f) (w 0x5540a88058800f 0x4442448ace8037 0xde1658176806b 0x392018c1b70061))) (q (q (w 0xee0038039809e 0xf601d83730b8d 0x228a026cf311205 0x171a027c0070df6) (w 0x100c2e3405189f6 0x146003803900a2 0xc9c37d82471145 0x302029c051000e)) (q (w 0x375c1d980870596 0xe6c316880b1376 0x9c30f85d11206 0xf41d0890f08a6) (w 0x59c00386fb00a6 0xf406e405380a2 0x1bec072805300ab 0x13a028c00700a2)))) (q (q (q (w 0xff4026404f875e 0x23ec24380931206 0x15b42bf80370152 0xd9431680411016) (w 0x23e442080e50c3e 0x18f41d786fb004e 0x13c0288447000e 0x9c2e380f4804f)) (q (w 0x1bec0724027807a 0x8201bc3af000e 0x9c00383af0df6 0xda010c03705fa) (w 0x1bec4518021048e 0x243a010c007075e 0xe2013c007014a 0xc1201bc00700aa))) (q (q (w 0x1134023401d803a 0xe84117802704ca 0x14401e8007013e 0x59a003c5c7006e) (w 0x1e01d80070042 0x6ac003402189ce 0xde2a18006804f 0x1a01dc593000d)) (q (w 0x140c003403d8a0e 0x1362cf80068083 0x1a027c501000d 0xb7c0034051986a) (w 0x1561aa800680a7 0x1a02dc84f000d 0x314003405d824a 0x1be15a800680cb))))) (q (q (q (q (w 0x1a03bc535000d 0x190400340838a66 0x22629b8006810b 0x1a045c4df000d) (w 0x2b4003408d928e 0x28e0c78006813b 0x1a052c0bf000d 0xac00340a7849e)) (q (w 0x12e010804a8057 0x1a054c919000d 0x13e400340ad87fe 0x2e675b80068163) (w 0x1a05dc639000d 0x106400340bd8606 0x3060908006817f 0x1a010c02100c1))) (q (q (w 0x2d400340618296 0x30e4698006816b 0x1fa003c01f000d 0x1574110401f848e) (w 0x22c29685290312 0x10d40558a6480ff 0xe400f8326818b 0xbcc4348336803f)) (q (w 0x27c013838b018a 0x2d41d3801f0186 0xc82013c08b0106 0xe9c061826d0ab6) (w 0x2160548085017a 0x1041e68437008d 0xbcc1d380c300fe 0x2cfc1c5823104ca)))) (q (q (q (w 0x9c042801f013e 0x6d4029401f8072 0x22e2013c0c3079a 0x171c486804183c2) (w 0x22c0db89f080a7 0x3bc1228044810b 0xe9c06180270366 0x27c59f8231017a)) (q (w 0x7e00f808500a6 0x7c48780151349 0x14a403f81d4803f 0x18cc1d38ead0c3a) (w 0x22c00f801100ee 0x1e0e08006803f 0x7c01583a70185 0x9e076805e803f))) (q (q (w 0x14e0ec857b1441 0x22c0d980fb004d 0x20c0e3899e804f 0x17e00f896d088e) (w 0x1f203fc42b04a9 0x1f604581f101d6 0x7c407580a70089 0x72022c07d0116)) (q (w 0x23c2c2401d859a 0x29402b407d8d96 0x3ac022838d00de 0x3ca022c1f10106) (w 0x2e2026c02b009a 0x28a02bc02b1992 0x1c2037c5650af6 0x1dca038c08b03fe))))))) (q (q (q (q (q (q (w 0x8ec0698225081a 0x55c4e780ab0312 0x8bc07d86fb0142 0x20e00f85c70136) (w 0xcaa042c0150141 0x1a409989030c46 0x1141e2821b002a 0x26c1178083010a)) (q (w 0x243a034c01f0b8e 0x8b200ac069002a 0x11c1328279017a 0x11e00f816708a6) (w 0x7c02386fb121d 0x298c0c580ee808f 0x2f452540698156 0x542e3804700d2))) (q (q (w 0x187c0248094802b 0x2bc2e340478892 0xb6a024c01501ee 0x22c01d81050046) (w 0x23405f80890056 0x11c2d0867e8047 0x1bec47c8841046e 0xee0dd81670056)) (q (w 0x8ec19b81ef00c1 0x22c04880ab1992 0x23405f80890056 0x15c33d40478502) (w 0xec531804700c3 0x171c00b802301c2 0x30c00f808b00fe 0x5404680bf0056)))) (q (q (q (w 0x15c01e40178092 0x171c20680d08047 0x306c2094017802e 0x5c2e3808b0ac2) (w 0x24c00f80150056 0x1dcc112403b8b8e 0x273c05581890476 0xf65318a4b0452)) (q (w 0x19ec28f84b70431 0x8a402789cf0ac2 0x292c085802b14c6 0x134011c2e10046) (w 0x298c140803d0216 0x5400b803b0b8e 0x36a00ac01f0116 0x8407740178036))) (q (q (w 0x298c016897b002e 0x443b80130066 0x22403d890d00e2 0x25b4491885305f2) (w 0x5e00a89a5003e 0x7ac0ed8351133d 0x190c02d80530062 0x105c479841300da)) (q (w 0x6c013823b00d6 0x8a402c80690156 0x298c016807100aa 0x19443b801300be) (w 0x24e403d890d0002 0x22e40458447002e 0x7c00a896d134a 0x105c1458826802f))))) (q (q (q (q (w 0x23cc0b6850f139e 0x26c0ab80fb0462 0x267c009820f134a 0x22e400b807b008a) (w 0x2434000887714c6 0x1a400a801f12da 0x243400088770026 0x7c00a896d00f6)) (q (w 0x11c03f8060802f 0x2c4015808b011a 0x21dc531872d00f6 0x7c4b6890d0002) (w 0xeda00dc017002a 0x7c4b6890d0002 0x43c4cf4027802a 0x1ec00d8939000e))) (q (q (w 0x1cb413988b90416 0x2434000801310ee 0x5400f896d002e 0x1ca003c027051e) (w 0x8c0a98059071e 0x42c111804d0086 0x9c10180070016 0x21dc009872d005a)) (q (w 0x5c03d890d0002 0x7c045801512da 0x240d1808e800f 0x3c0e781cb16ba) (w 0x3ec0b687490f42 0x33c11888271042 0x25c4318837004a 0x1c2c037839b01aa)))) (q (q (q (w 0x59c03180f90002 0x30445580510006 0x83c03b86370c66 0x7c05b862b0032) (w 0x26003802f0022 0x18c06f805d0399 0x30400880b7005e 0x6403b86370c66)) (q (w 0xc00080090c56 0x2600f8167000e 0x7bc06180810475 0x24749852903aa) (w 0x22c31b86330072 0x2600380770c56 0x1e401080ef045d 0xa3c31b823b031a))) (q (q (w 0x9cc03b81450576 0x20dc43182f90426 0x209c3b280030002 0x59c229802f0206) (w 0x2dc45580630012 0x2e0038011003e 0x18ac01c82070175 0x15ec2f6400f800e)) (q (w 0x2c034806301be 0xbc01c80b7001e 0x18ac00f80090006 0x19a004c0070022) (w 0xc000c1670002 0x7c0038009013a 0xa003c1d70007 0x171c01c40099e66)))))) (q (q (q (q (q (w 0xa401780408017 0x90400c400f8b8e 0x2b2008c5c70052 0x1402540138132) (w 0xba44ef83690326 0x10dc21d8db110da 0x1df40f386691d1a 0x1fe401f89c913a6)) (q (w 0x2e6451387f50fee 0x84c1d782750af6 0x21941bb8029001e 0x4408f88770026) (w 0x19c43c80030b8e 0x283c33540058022 0xd40e783b5001a 0x5b41cd80d5107e))) (q (q (w 0x14411880f9105a 0x67c2f383750b6a 0x20dc431885b091a 0x2bac32f821310ee) (w 0x1e8441387491036 0x19e441187291042 0x15ec0128825145e 0x59c223800f04ea)) (q (w 0xa400281c9023e 0x18da006c0030b8e 0x21c5ae839b031a 0x1e8443b8037001a) (w 0x9d42bd80251042 0xa40e4811f001e 0x3600281670b8e 0x1ca40068b9901bd)))) (q (q (q (w 0x9d42bd80251046 0x72408f821302ce 0xa400785c7000a 0xa40028000801b) (w 0x400680628003 0x2cc03a4001800a 0x21da002c0010016 0x171c00580050166)) (q (w 0x81c46340058002 0x140e488770016 0x3600085c70052 0x1df43d0801d00f9) (w 0x206c410837102d6 0x217c321850f19ba 0x20dc431800701f6 0x9d4109819f10b6))) (q (q (w 0x59c089811f001e 0x37c00680f905d2 0x21dc005820704ce 0x42e380290392) (w 0x60a003c003000a 0x33fc18086cf02de 0xf4c09e801d0766 0x272439d877d0f42)) (q (w 0x20841b8837b15d6 0x40c0f4881b104e 0x216c41b886308a6 0x3c13a8213033e) (w 0xe6c4168113023e 0x3407c82e902ce 0x2c103826701be 0x171c01481c910ee))))) (w 0x1c00180050002 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h44 h52 h58 h64 h73 h84 h90 h91 h96 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3832,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1182,Z2261,(R u57 Z2919 57)⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z3964,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u90 Z1533 90),Z2383,(R Z3209 u122 122)⟩,⟨⟨Z676,(R Z4070 u96 96),Z676,Z676⟩,Z1831,Z2580,Z3390⟩,⟨⟨Z917,Z4147,Z917,Z917⟩,Z2034,Z2771,Z3658⟩⟩,⟨⟨⟨Z160,Z3876,Z160,Z160⟩,(R (R Z1229 u84 84) u96 96),(R u37 Z2290 37),(R u57 Z3001 57)⟩,⟨⟨(R u90 Z485 90),(R Z3983 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1579 u27 27),Z2430,Z3252⟩,⟨⟨Z728,Z4095,Z728,Z728⟩,(R u37 Z1875 37),Z2630,Z3454⟩,⟨⟨Z1025,Z4163,Z1025,Z1025⟩,(R Z2086 u9 9),Z2797,Z3710⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z3909 u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u28 Z1411 28),Z2336,(R u57 Z3111 57)⟩,⟨⟨(R u28 Z554 28),(R Z4002 u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u37 (R u1 Z1677 1) 37),Z2475,Z3307⟩,⟨⟨Z772,Z4115,Z772,Z772⟩,(R u37 Z1909 37),Z2685,Z3525⟩,⟨Z1089,Z2154,Z2832,Z3757⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z3945 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1498 u89 89),Z2362,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z4053,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,(R (R Z1760 u66 66) u97 97),(R u121 Z2519 121),Z3335⟩,⟨⟨(R Z810 u96 96),Z4131,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2745 101),Z3616⟩,⟨(R u7 Z1139 7),Z2203,Z2869,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1191,Z2265,(R u57 Z2923 57)⟩,⟨⟨Z453,Z3969,Z453,Z453⟩,(R u90 Z1545 90),Z2389,Z3229⟩,⟨⟨Z700,(R Z4074 u96 96),Z700,Z700⟩,(R (R Z1844 u44 44) u52 52),(R Z2589 u122 122),Z3417⟩,⟨⟨(R u91 Z961 91),Z4151,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2052,Z2781,Z3665⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,(R u90 Z1331 90),(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨⟨(R (R Z519 u9 9) u27 27),(R Z3988 u84 84),(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,(R u91 Z1597 91),Z2437,(R Z3260 u123 123)⟩,⟨⟨(R u71 Z746 71),Z4103,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2641 u123 123),Z3477⟩,⟨⟨Z1038,Z4167,Z1038,Z1038⟩,(R u121 Z2102 121),Z2803,Z3716⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3923,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 (R (R Z1418 u26 26) u27 27) 28),Z2342,(R u57 Z3118 57)⟩,⟨⟨(R Z568 u44 44),Z4007,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1724,Z2483,Z3317⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,(R u37 Z1915 37),(R Z2697 u84 84),Z3534⟩,⟨Z1097,(R Z2166 u122 122),Z2837,Z3761⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3950,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1503,Z2369,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u73 Z631 73),Z4057,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1773,Z2560,Z3351⟩,⟨⟨(R u1 Z825 1),Z4135,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 (R u71 Z1999 71) 101),Z2755,Z3632⟩,⟨(R u7 Z1148 7),(R Z2220 u123 123),(R (R Z2884 u52 52) u64 64),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,Z2269,(R u57 Z2927 57)⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z3973,(R (R Z464 u9 9) u26 26),(R (R Z464 u9 9) u26 26)⟩,Z1555,Z2401,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z710 7),(R Z4078 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1858,Z2594,Z3430⟩,⟨⟨Z973,Z4155,Z973,Z973⟩,Z2056,Z2788,Z3689⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2316 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u91 Z529 91),(R Z3992 u84 84),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u28 Z1611 28),(R Z2459 u64 64),Z3292⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,(R u101 Z1895 101),(R Z2646 u123 123),Z3501⟩,⟨Z1051,Z2126,Z2808,Z3722⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3931,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1470,Z2347,(R u121 Z3137 121)⟩,⟨⟨(R Z593 u92 92),Z4011,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1729,Z2487,Z3322⟩,⟨⟨Z785,Z4123,Z785,Z785⟩,(R u101 Z1934 101),(R u37 Z2714 37),Z3591⟩,⟨Z1109,Z2170,Z2847,Z3775⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1510,Z2373,Z3193⟩,⟨⟨Z653,Z4061,Z653,Z653⟩,Z1799,(R Z2566 u58 58),Z3373⟩,⟨⟨Z868,Z4139,Z868,Z868⟩,Z2023,Z2762,Z3644⟩,⟨(R u71 Z1163 71),Z2251,Z2888,Z3823⟩⟩⟩,⟨⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1201,(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z3977,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1563,Z2414,Z3239⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1866,(R Z2619 u52 52),Z3443⟩,⟨⟨(R u28 Z981 28),Z4159,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2064,Z2793,Z3699⟩⟩,⟨⟨⟨Z267,Z3897,Z267,Z267⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2330,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z546,(R Z3996 u84 84),Z546,Z546⟩,(R u28 Z1623 28),Z2463,Z3298⟩,⟨⟨Z765,Z4111,Z765,Z765⟩,Z1905,Z2678,Z3509⟩,⟨Z1076,(R Z2142 u58 58),Z2817,Z3746⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3939,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1477,Z2356,(R u121 Z3144 121)⟩,⟨⟨(R Z598 u92 92),Z4015,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1749,(R u57 Z2497 57),Z3327⟩,⟨⟨Z802,Z4127,Z802,Z802⟩,Z1957,(R u101 Z2732 101),Z3612⟩,⟨Z1119,(R Z2195 u44 44),Z2858,Z3782⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z3958,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1520,Z2377,Z3204⟩,⟨⟨Z668,(R Z4065 u96 96),Z668,Z668⟩,Z1818,Z2573,Z3384⟩,⟨⟨Z883,Z4143,Z883,Z883⟩,Z2029,Z2767,Z3652⟩,⟨(R u71 Z1171 71),Z2256,Z2908,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1183,Z2262,(R u57 Z2920 57)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z3965 u96 96),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1535,Z2385,(R Z3210 u122 122)⟩,⟨⟨Z678,(R Z4071 u96 96),Z678,Z678⟩,(R (R Z1839 u44 44) u52 52),Z2583,Z3394⟩,⟨⟨Z921,Z4148,Z921,Z921⟩,Z2036,Z2772,Z3660⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R (R Z1230 u84 84) u96 96),(R u37 Z2291 37),(R u57 Z3002 57)⟩,⟨⟨Z493,(R (R Z3984 u84 84) u96 96),Z493,Z493⟩,(R u91 Z1590 91),Z2432,Z3257⟩,⟨⟨(R u71 Z736 71),Z4097,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 Z1879 37),Z2633,Z3458⟩,⟨⟨Z1028,Z4164,Z1028,Z1028⟩,(R u121 Z2093 121),Z2798,Z3712⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3915,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u28 Z1412 28),Z2339,(R u57 Z3112 57)⟩,⟨⟨(R u28 Z558 28),Z4003,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u37 (R u1 Z1678 1) 37),Z2476,(R Z3313 u96 96)⟩,⟨⟨Z773,Z4116,Z773,Z773⟩,(R u37 Z1910 37),Z2687,Z3527⟩,⟨Z1092,Z2156,Z2833,Z3758⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1499 u89 89),Z2365,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4054,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,(R (R Z1761 u66 66) u97 97),(R u121 Z2525 121),Z3337⟩,⟨⟨(R u1 Z814 1),Z4132,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u7 Z1974 7) 37),Z2748,Z3618⟩,⟨(R u7 Z1143 7),Z2205,Z2875,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,Z2266,(R u57 Z2924 57)⟩,⟨⟨Z455,Z3970,Z455,Z455⟩,Z1546,Z2392,Z3230⟩,⟨⟨Z704,(R Z4075 u96 96),Z704,Z704⟩,Z1846,(R Z2591 u122 122),Z3424⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z4152,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2053,Z2783,Z3666⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3881,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2307 101),Z3052⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R Z3989 u84 84),(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,(R u91 Z1598 91),Z2450,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1889 101),(R Z2642 u123 123),Z3481⟩,⟨Z1041,(R u121 (R u73 Z2106 73) 121),Z2804,Z3718⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1447,Z2343,(R u57 Z3123 57)⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,Z1726,Z2484,Z3318⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1931,(R u37 Z2703 37),Z3583⟩,⟨Z1098,(R Z2167 u122 122),Z2839,Z3762⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3951,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1504,Z2370,Z3186⟩,⟨⟨(R u73 Z644 73),Z4058,(R u73 Z644 73),(R u73 Z644 73)⟩,Z1787,(R (R Z2562 u52 52) u58 58),Z3357⟩,⟨⟨Z833,Z4136,Z833,Z833⟩,(R u101 (R u71 Z2000 71) 101),Z2757,Z3633⟩,⟨(R u7 Z1149 7),(R Z2221 u123 123),(R (R Z2885 u52 52) u64 64),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1197,Z2270,(R u57 Z2928 57)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z3974,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1556,Z2406,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4079,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1859,(R Z2615 u52 52),Z3433⟩,⟨⟨(R u28 Z975 28),Z4156,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2057,Z2790,Z3690⟩⟩,⟨⟨⟨Z261,Z3885,Z261,Z261⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2317 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R Z3993 u84 84),(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,(R u28 Z1612 28),(R (R Z2460 u44 44) u64 64),Z3293⟩,⟨⟨Z759,Z4108,Z759,Z759⟩,(R u101 Z1896 101),Z2674,Z3505⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2138 u44 44) u58 58),Z2811,Z3724⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3933,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1471,Z2348,(R u121 Z3138 121)⟩,⟨⟨(R Z595 u92 92),Z4012,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1732,Z2488,Z3323⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,(R u101 Z1936 101),(R u37 Z2716 37),Z3596⟩,⟨Z1111,(R Z2191 u44 44),Z2850,Z3776⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3955,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1514,Z2374,Z3194⟩,⟨⟨Z663,Z4062,Z663,Z663⟩,(R (R Z1813 u67 67) u97 97),(R (R Z2567 u52 52) u58 58),Z3375⟩,⟨⟨Z871,Z4140,Z871,Z871⟩,Z2024,Z2764,Z3645⟩,⟨(R u71 Z1165 71),Z2252,Z2891,Z3824⟩⟩⟩,⟨⟨⟨⟨Z156,Z3873,Z156,Z156⟩,Z1202,(R u37 Z2281 37),(R u121 Z2942 121)⟩,⟨⟨(R u90 Z478 90),Z3978,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1568,Z2415,Z3241⟩,⟨⟨(R u7 Z722 7),Z4089,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1869,Z2621,Z3446⟩,⟨⟨(R Z993 u52 52),Z4160,(R Z993 u52 52),(R Z993 u52 52)⟩,(R u57 Z2067 57),Z2794,Z3704⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3899 u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2332,Z3105⟩,⟨⟨Z547,(R Z3997 u84 84),Z547,Z547⟩,(R Z1630 u64 64),Z2465,Z3301⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,(R u37 Z1906 37),Z2679,Z3515⟩,⟨Z1077,(R (R Z2143 u44 44) u58 58),Z2824,Z3752⟩⟩,⟨⟨⟨Z334,(R Z3940 u84 84),Z334,Z334⟩,(R Z1494 u89 89),Z2358,(R u121 Z3149 121)⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,Z1750,(R u57 Z2499 57),Z3328⟩,⟨⟨(R Z805 u96 96),Z4128,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1958,(R u101 Z2734 101),Z3613⟩,⟨Z1120,Z2197,Z2859,Z3783⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z3959,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R Z1521 u26 26),Z2379,(R Z3205 u122 122)⟩,⟨⟨Z670,(R Z4067 u96 96),Z670,Z670⟩,Z1819,Z2574,Z3385⟩,⟨⟨(R Z885 u26 26),Z4144,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2030,Z2768,Z3653⟩,⟨(R u71 Z1172 71),Z2257,Z2909,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1184,Z2263,(R u57 Z2921 57)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z3966,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R u90 Z1543 90),Z2386,Z3211⟩,⟨⟨Z694,(R Z4072 u96 96),Z694,Z694⟩,(R (R Z1842 u44 44) u52 52),Z2586,Z3397⟩,⟨⟨Z924,Z4149,Z924,Z924⟩,Z2049,Z2773,Z3661⟩⟩,⟨⟨⟨Z162,Z3878,Z162,Z162⟩,(R (R Z1234 u84 84) u96 96),(R u37 Z2294 37),(R u57 Z3010 57)⟩,⟨⟨Z500,(R Z3985 u84 84),Z500,Z500⟩,(R u91 Z1591 91),Z2434,(R Z3258 u123 123)⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 Z1880 37),Z2636,Z3463⟩,⟨⟨Z1030,Z4165,Z1030,Z1030⟩,(R u121 Z2096 121),Z2799,Z3713⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3918,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1413 28),Z2340,(R u57 Z3116 57)⟩,⟨⟨(R u28 Z560 28),Z4005,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1712,Z2480,(R Z3314 u96 96)⟩,⟨⟨Z774,Z4117,Z774,Z774⟩,(R u37 Z1912 37),Z2690,Z3530⟩,⟨Z1094,Z2158,Z2834,Z3759⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3948,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1500,Z2367,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4055,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2537 u81 81) u97 97),Z3339⟩,⟨⟨(R u1 Z821 1),Z4133,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 (R u71 Z1988 71) 101),Z2753,Z3619⟩,⟨(R u7 Z1145 7),(R Z2217 u123 123),(R (R Z2880 u52 52) u64 64),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,Z2267,(R u57 Z2925 57)⟩,⟨⟨Z458,Z3971,Z458,Z458⟩,(R Z1550 u96 96),Z2394,Z3231⟩,⟨⟨Z705,(R Z4076 u96 96),Z705,Z705⟩,Z1853,(R Z2592 u122 122),Z3425⟩,⟨⟨Z971,Z4153,Z971,Z971⟩,Z2054,Z2784,Z3670⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3882,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u91 Z525 91),(R Z3990 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1603 u96 96),(R (R Z2456 u44 44) u64 64),(R Z3263 u123 123)⟩,⟨⟨(R u71 Z749 71),Z4105,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1891 101),(R Z2644 u123 123),Z3495⟩,⟨(R Z1046 u5 5),(R u121 (R u73 Z2109 73) 121),Z2806,Z3719⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1468,Z2345,(R u121 Z3132 121)⟩,⟨⟨Z576,Z4009,Z576,Z576⟩,Z1727,Z2485,Z3319⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,(R u101 Z1932 101),(R u37 Z2710 37),Z3587⟩,⟨Z1100,(R Z2168 u122 122),Z2841,Z3763⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1508,Z2371,Z3187⟩,⟨⟨(R Z649 u69 69),Z4059,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1788,(R (R Z2563 u52 52) u58 58),Z3359⟩,⟨⟨Z864,Z4137,Z864,Z864⟩,Z2011,Z2758,Z3635⟩,⟨(R u71 Z1158 71),(R Z2222 u123 123),Z2886,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1199,Z2271,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u73 Z470 73),Z3975,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1557,Z2408,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4082,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1864,(R Z2616 u52 52),Z3434⟩,⟨⟨Z976,Z4157,Z976,Z976⟩,Z2058,Z2791,Z3692⟩⟩,⟨⟨⟨Z262,Z3886,Z262,Z262⟩,(R u91 Z1384 91),(R u101 Z2322 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u91 (R u73 Z535 73) 91),(R Z3994 u84 84),(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,(R u28 Z1617 28),(R (R Z2461 u44 44) u64 64),Z3295⟩,⟨⟨Z761,Z4109,Z761,Z761⟩,(R u101 Z1901 101),Z2675,Z3506⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2140 u44 44) u58 58),Z2813,Z3733⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3935,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1472,Z2349,(R u121 Z3142 121)⟩,⟨⟨(R Z596 u92 92),Z4013,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1735,(R u57 Z2490 57),Z3324⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,(R u101 Z1937 101),Z2722,Z3604⟩,⟨Z1113,(R Z2193 u44 44),Z2855,Z3778⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3956,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1515,Z2375,Z3199⟩,⟨⟨Z664,Z4063,Z664,Z664⟩,(R (R Z1814 u67 67) u97 97),Z2568,Z3380⟩,⟨⟨Z877,Z4141,Z877,Z877⟩,Z2025,Z2765,Z3647⟩,⟨(R u71 Z1167 71),Z2253,Z2906,Z3826⟩⟩⟩,⟨⟨⟨⟨Z157,Z3874,Z157,Z157⟩,Z1212,(R u37 Z2284 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z479,Z3979,Z479,Z479⟩,Z1569,Z2418,Z3246⟩,⟨⟨(R u7 Z723 7),Z4091,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1870,Z2624,Z3449⟩,⟨⟨Z1023,Z4161,Z1023,Z1023⟩,(R u57 Z2070 57),Z2795,Z3707⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2333,(R u57 Z3106 57)⟩,⟨⟨(R u28 Z549 28),(R Z3998 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3302⟩,⟨⟨Z770,Z4113,Z770,Z770⟩,(R u37 Z1907 37),Z2681,Z3519⟩,⟨Z1080,Z2144,Z2829,Z3754⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3941,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1495 u89 89),Z2359,(R u121 Z3150 121)⟩,⟨⟨Z602,(R Z4050 u96 96),Z602,Z602⟩,Z1752,(R u57 Z2503 57),Z3331⟩,⟨⟨(R Z807 u96 96),Z4129,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2740 101),Z3614⟩,⟨Z1129,Z2198,Z2862,Z3784⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),(R Z3960 u84 84),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u90 Z1531 90),Z2380,(R Z3206 u122 122)⟩,⟨⟨Z673,(R Z4068 u96 96),Z673,Z673⟩,Z1822,Z2577,Z3386⟩,⟨⟨(R u90 Z908 90),Z4145,(R u90 Z908 90),(R u90 Z908 90)⟩,Z2031,Z2769,Z3654⟩,⟨(R u71 Z1174 71),Z2258,Z2910,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1189,Z2264,(R u57 Z2922 57)⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,(R u90 Z1544 90),Z2388,Z3226⟩,⟨⟨Z697,(R Z4073 u96 96),Z697,Z697⟩,(R (R Z1843 u44 44) u52 52),(R Z2588 u122 122),Z3415⟩,⟨⟨(R Z938 u27 27),Z4150,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2051,Z2780,Z3663⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,(R u57 Z1253 57),Z2299,(R u57 Z3011 57)⟩,⟨⟨(R (R Z514 u9 9) u27 27),(R Z3987 u84 84),(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,(R u91 Z1592 91),Z2435,(R Z3259 u123 123)⟩,⟨⟨(R u71 Z745 71),Z4101,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 Z1885 37),Z2639,Z3469⟩,⟨⟨Z1032,Z4166,Z1032,Z1032⟩,(R u121 (R u73 Z2100 73) 121),Z2802,Z3715⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3921,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1414 28),Z2341,(R u57 Z3117 57)⟩,⟨⟨(R u28 Z563 28),Z4006,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1723,Z2482,(R Z3315 u96 96)⟩,⟨⟨Z776,Z4118,Z776,Z776⟩,(R u37 Z1913 37),(R Z2696 u84 84),Z3531⟩,⟨Z1095,(R Z2164 u122 122),Z2836,Z3760⟩⟩,⟨⟨⟨Z360,Z3949,Z360,Z360⟩,Z1502,Z2368,(R Z3183 u58 58)⟩,⟨⟨(R u73 Z626 73),Z4056,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1765,Z2541,Z3341⟩,⟨⟨(R u1 Z823 1),Z4134,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u71 Z1997 71) 101),Z2754,Z3620⟩,⟨(R u7 Z1146 7),(R Z2219 u123 123),(R (R Z2881 u52 52) u64 64),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,Z2268,(R u57 Z2926 57)⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z3972,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,Z1553,Z2395,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4077 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1854,(R Z2593 u122 122),Z3427⟩,⟨⟨(R u28 Z972 28),Z4154,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2055,Z2786,Z3677⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z3883,(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),Z3095⟩,⟨⟨Z526,(R Z3991 u84 84),Z526,Z526⟩,(R u28 Z1607 28),(R (R Z2458 u44 44) u64 64),Z3291⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1892 101),(R Z2645 u123 123),Z3500⟩,⟨(R Z1049 u5 5),Z2117,Z2807,Z3721⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3929,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1469,Z2346,(R u121 Z3136 121)⟩,⟨⟨Z579,Z4010,Z579,Z579⟩,Z1728,Z2486,Z3321⟩,⟨⟨Z780,Z4122,Z780,Z780⟩,(R u101 Z1933 101),(R u37 Z2712 37),Z3589⟩,⟨Z1102,(R Z2169 u122 122),Z2843,Z3764⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1509,Z2372,Z3188⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,Z1791,(R (R Z2565 u52 52) u58 58),Z3372⟩,⟨⟨Z865,Z4138,Z865,Z865⟩,Z2022,Z2760,Z3641⟩,⟨(R u71 Z1161 71),Z2250,Z2887,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1200,Z2276,(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z3976,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1562,Z2411,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4085,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1865,(R Z2618 u52 52),Z3439⟩,⟨⟨(R u28 Z978 28),Z4158,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2059,Z2792,Z3696⟩⟩,⟨⟨⟨Z264,Z3895,Z264,Z264⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2329,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u91 Z538 91),(R Z3995 u84 84),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u28 Z1618 28),Z2462,Z3296⟩,⟨⟨Z762,Z4110,Z762,Z762⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2676,Z3508⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2141 u44 44) u58 58),Z2815,Z3743⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3937,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1475,Z2354,(R u121 Z3143 121)⟩,⟨⟨(R Z597 u92 92),Z4014,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1737,(R u57 Z2493 57),Z3325⟩,⟨⟨Z797,Z4126,Z797,Z797⟩,(R u101 Z1939 101),(R u101 Z2729 101),Z3610⟩,⟨Z1117,(R Z2194 u44 44),Z2856,Z3780⟩⟩,⟨⟨⟨Z386,Z3957,Z386,Z386⟩,Z1516,Z2376,Z3200⟩,⟨⟨Z665,Z4064,Z665,Z665⟩,(R (R Z1817 u67 67) u97 97),Z2571,Z3382⟩,⟨⟨Z880,Z4142,Z880,Z880⟩,Z2028,Z2766,Z3651⟩,⟨(R u71 Z1169 71),Z2255,Z2907,Z3827⟩⟩⟩,⟨⟨⟨⟨Z159,Z3875,Z159,Z159⟩,Z1224,(R u37 Z2287 37),(R u57 Z3000 57)⟩,⟨⟨(R u90 Z482 90),(R Z3980 u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1578 u27 27),Z2420,Z3247⟩,⟨⟨(R u7 Z725 7),Z4093,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 Z1873 37),Z2627,Z3452⟩,⟨⟨Z1024,Z4162,Z1024,Z1024⟩,(R u57 Z2076 57),Z2796,Z3708⟩⟩,⟨⟨⟨Z287,Z3907,Z287,Z287⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2335,(R u57 Z3110 57)⟩,⟨⟨(R u28 Z552 28),Z4001,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2473,Z3304⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,(R u37 Z1908 37),Z2684,Z3521⟩,⟨Z1088,Z2145,Z2830,Z3756⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3944,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1496 u89 89),Z2361,Z3158⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1755,(R u121 Z2516 121),Z3333⟩,⟨⟨(R Z808 u96 96),Z4130,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101),Z3615⟩,⟨(R u7 Z1135 7),Z2201,Z2863,Z3786⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z3961,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u90 Z1532 90),Z2382,(R Z3207 u122 122)⟩,⟨⟨Z675,(R Z4069 u96 96),Z675,Z675⟩,Z1825,Z2579,Z3388⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z4146,(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,Z2033,Z2770,Z3656⟩,⟨(R u71 Z1175 71),Z2259,Z2911,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
