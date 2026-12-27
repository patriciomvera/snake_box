import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2196008 : Store4 := (node (node (node (node (node (lf 286725) (lf 4362477609) (lf 1007715) (lf 286725)) (node (lf 1220629) (lf 69823350956063) (lf 3178785) (lf 1220629)) (node (lf 2213753419977885646860) (lf 8560262142083443769480) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 303109) (lf 53332689952801) (lf 303109) (lf 303109))) (node (node (lf 13221798021) (lf 1499191) (lf 7986667575) (lf 13221798021)) (node (lf 47830836387863) (lf 140200551866551) (lf 3277149) (lf 47830836387863)) (node (lf 10671579287) (lf 712787) (lf 10671579287) (lf 10671579287)) (node (lf 127005338443943) (lf 57181181870116) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 855785096552431766) (lf 8658083937) (lf 110512261177481)) (node (lf 18143619768341) (lf 106115624272048) (lf 1376296) (lf 18143619768341)) (node (lf 53330676293649) (lf 118761685827734) (lf 53330676293649) (lf 53330676293649)) (node (lf 6789194545579406164104) (lf 7047274569) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 5435957257) (lf 12550750362) (lf 3178765) (lf 5435957257)) (node (lf 7969822190145161576596) (lf 179227241021511) (lf 105565599039546) (lf 7969822190145161576596)) (node (lf 123705863905425) (lf 1567305453124812828) (lf 123705863905425) (lf 123705863905425)) (node (lf 32988570353676) (lf 69826438324327) (lf 32988570353676) (lf 32988570353676)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 811059) (lf 1335443)) (node (lf 1946361877) (lf 69823216672815) (lf 3350935) (lf 1946361877)) (node (lf 87971467575436) (lf 6241787981) (lf 87971467575436) (lf 87971467575436)) (node (lf 11275640964) (lf 576514084926259232) (lf 11275640964) (lf 11275640964))) (node (node (lf 40134925950981) (lf 531458844581576742) (lf 2089087) (lf 40134925950981)) (node (lf 47832447049751) (lf 140200551833759) (lf 3211631) (lf 47832447049751)) (node (lf 18144022470681) (lf 6174687300) (lf 18144022470681) (lf 18144022470681)) (node (lf 819750800968704162) (lf 61029808365639) (lf 819750800968704162) (lf 819750800968704162))) (node (node (lf 9887797112474236461060) (lf 101717107875993) (lf 3187075) (lf 9887797112474236461060)) (node (lf 17593863946248) (lf 106115221553312) (lf 117659019165736) (lf 17593863946248)) (node (lf 106113677910173) (lf 123709622509721) (lf 106113677910173) (lf 106113677910173)) (node (lf 8560118009301034123400) (lf 57731273269289) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 10805715085) (lf 4094124061) (lf 3244303) (lf 10805715085)) (node (lf 32437539397651) (lf 15436677319) (lf 139651399532616) (lf 32437539397651)) (node (lf 6644080675) (lf 69825498701855) (lf 6644080675) (lf 6644080675)) (node (lf 7449468971) (lf 17114718439) (lf 7449468971) (lf 7449468971)))) (node (node (node (lf 1409392645) (lf 12953460905) (lf 974951) (lf 1409392645)) (node (lf 86321931657363) (lf 140200686117051) (lf 3162443) (lf 86321931657363)) (node (lf 2214846487) (lf 53331750395977) (lf 2214846487) (lf 2214846487)) (node (lf 56628003282983) (lf 123709957996704) (lf 56628003282983) (lf 56628003282983))) (node (node (lf 9740061028098951421956) (lf 105015777091751) (lf 4722938507100450308158) (lf 9740061028098951421956)) (node (lf 100615582834835) (lf 1581121) (lf 3342703) (lf 100615582834835)) (node (lf 18143888220177) (lf 1761367) (lf 18143888220177) (lf 18143888220177)) (node (lf 468400752277372964) (lf 4353900032388126785574) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 385055) (lf 105565532782744) (lf 3260675) (lf 385055)) (node (lf 88520954929289) (lf 4899512325) (lf 1572928) (lf 88520954929289)) (node (lf 123708011454623) (lf 123159866687640) (lf 123708011454623) (lf 123708011454623)) (node (lf 7181131819) (lf 15638257865) (lf 7181131819) (lf 7181131819))) (node (node (lf 11879587985) (lf 35738356244535) (lf 3195157) (lf 11879587985)) (node (lf 10671595675) (lf 44535120453641) (lf 10671595675) (lf 10671595675)) (node (lf 93469629776035) (lf 17114603743) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040468655) (lf 1958097) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 13221568645) (lf 3691405347) (lf 8523800663) (lf 13221568645)) (node (lf 1237015) (lf 140200686117039) (lf 3342667) (lf 1237015)) (node (lf 10805829787) (lf 1513262256791060496) (lf 10805829787) (lf 10805829787)) (node (lf 10847144907794660253730) (lf 811043) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 92919001325701) (lf 855785096552431766) (lf 140203773386943) (lf 92919001325701)) (node (lf 100615985488019) (lf 576496490592567344) (lf 1245208) (lf 100615985488019)) (node (lf 53330676293661) (lf 531472590289027094) (lf 53330676293661) (lf 53330676293661)) (node (lf 92919941079177) (lf 127558852591782) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 11678236816) (lf 4501284809600976371738) (lf 3178761) (lf 11678236816)) (node (lf 119309428072601) (lf 1613956) (lf 1884262) (lf 119309428072601)) (node (lf 106113677893777) (lf 6510321741) (lf 106113677893777) (lf 106113677893777)) (node (lf 3288637453) (lf 7449960547) (lf 3288637453) (lf 3288637453))) (node (node (lf 3422740499) (lf 35738356211759) (lf 3227927) (lf 3422740499)) (node (lf 12550627475) (lf 468418346611146760) (lf 12550627475) (lf 12550627475)) (node (lf 303139) (lf 17114587351) (lf 303139) (lf 303139)) (node (lf 16040583343) (lf 130857454665904) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 141839281831940) (lf 3288670225) (lf 1007699) (lf 141839281831940)) (node (lf 1677893651) (lf 69823216705591) (lf 3227943) (lf 1677893651)) (node (lf 3394345040695296950284) (lf 8560262142083443753096) (lf 3394345040695296950284) (lf 3394345040695296950284)) (node (lf 92370051022980) (lf 576514084926357584) (lf 92370051022980) (lf 92370051022980))) (node (node (lf 7231862348606289805445) (lf 34638307680279) (lf 8523833451) (lf 7231862348606289805445)) (node (lf 47832447000599) (lf 140200551866543) (lf 3211615) (lf 47832447000599)) (node (lf 12819095703) (lf 679955) (lf 12819095703) (lf 12819095703)) (node (lf 127005875314855) (lf 6577225764) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 104465886920854) (lf 8658083905) (lf 110512261243017)) (node (lf 18143619768329) (lf 106115624272032) (lf 100066832859176) (lf 18143619768329)) (node (lf 87045020344130017658339344) (lf 999917878962077846) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8560118009301034123428) (lf 7047274537) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 3288604689) (lf 104466155389082) (lf 3326221) (lf 3288604689)) (node (lf 7969822186296669536392) (lf 179227241136199) (lf 109963645616186) (lf 7969822186296669536392)) (node (lf 123708011454617) (lf 1826911) (lf 123708011454617) (lf 123708011454617)) (node (lf 3288719399) (lf 69826438291503) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 10872832132) (lf 11879702697) (lf 679987) (lf 10872832132)) (node (lf 1677893637) (lf 69823216672799) (lf 3211591) (lf 1677893637)) (node (lf 86321998758028) (lf 6241755205) (lf 86321998758028) (lf 86321998758028)) (node (lf 1368103) (lf 576514084792041504) (lf 1368103) (lf 1368103))) (node (node (lf 22541666230281) (lf 531458844581576726) (lf 69827243663423) (lf 22541666230281)) (node (lf 10256632915856673923090) (lf 7084410014100092207262) (lf 3244399) (lf 10256632915856673923090)) (node (lf 35736342749213) (lf 6174687252) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035923583082487970) (lf 61029808136231) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 86321394720901) (lf 106115288604825) (lf 3195139) (lf 86321394720901)) (node (lf 17593863929864) (lf 1613893) (lf 126455112319016) (lf 17593863929864)) (node (lf 123705863954589) (lf 119311441666201) (lf 123705863954589) (lf 123705863954589)) (node (lf 8560118009301034107016) (lf 860233) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 11879456909) (lf 4362575901) (lf 3260687) (lf 11879456909)) (node (lf 1270046982769172498) (lf 15436792007) (lf 126458199326806) (lf 1270046982769172498)) (node (lf 3615787041520735256611) (lf 1576312652513853470) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 7449468967) (lf 16040911023) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 4630618117) (lf 11879653521) (lf 974935) (lf 4630618117)) (node (lf 86321931657349) (lf 106115691372719) (lf 3195211) (lf 86321931657349)) (node (lf 4228128799) (lf 53331750395921) (lf 4228128799) (lf 4228128799)) (node (lf 56628540153895) (lf 123709555343520) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 9740205143287027277828) (lf 105015777091735) (lf 4722938507100450177086) (lf 9740205143287027277828)) (node (lf 100615985504407) (lf 35738356260897) (lf 3252619) (lf 100615985504407)) (node (lf 35736342732825) (lf 47834326425623) (lf 35736342732825) (lf 35736342732825)) (node (lf 468396903785332744) (lf 130857454854342) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 148437157003280) (lf 1531963) (lf 3285391) (lf 148437157003280)) (node (lf 119307817394327) (lf 630853) (lf 1638472) (lf 119307817394327)) (node (lf 88521223381137) (lf 119311374549144) (lf 88521223381137) (lf 88521223381137)) (node (lf 102816082649251) (lf 15638257833) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 7674638256168252833928) (lf 35738356244527) (lf 3227925) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 44535120437257) (lf 102814874558611) (lf 102814874558611)) (node (lf 1351717) (lf 15101321375) (lf 1351717) (lf 1351717)) (node (lf 11745452199) (lf 1958065) (lf 11745452199) (lf 11745452199)))) (node (node (node (lf 10000375941) (lf 3691405331) (lf 8523800631) (lf 10000375941)) (node (lf 30238247673875) (lf 140200686117023) (lf 3178833) (lf 30238247673875)) (node (lf 10805829783) (lf 15101206729) (lf 10805829783) (lf 10805829783)) (node (lf 10847144912193109418018) (lf 6913024035) (lf 10847144912193109418018) (lf 10847144912193109418018))) (node (node (lf 110512261111941) (lf 104465954168998) (lf 17114710238) (lf 110512261111941)) (node (lf 118209782145171) (lf 576496490592567328) (lf 1277980) (lf 118209782145171)) (node (lf 35736342700049) (lf 531476438915268630) (lf 35736342700049) (lf 35736342700049)) (node (lf 101716168335497) (lf 130857387475110) (lf 101716168335497) (lf 101716168335497))) (node (node (lf 1187857) (lf 105015911211163) (lf 3211529) (lf 1187857)) (node (lf 119309428007049) (lf 1630279) (lf 2080894) (lf 119309428007049)) (node (lf 123705863938193) (lf 6510321693) (lf 123705863938193) (lf 123705863938193)) (node (lf 32988570402852) (lf 7449960491) (lf 32988570402852) (lf 32988570402852))) (node (node (lf 3025491222364862709779) (lf 35738356211743) (lf 3277079) (lf 3025491222364862709779)) (node (lf 33537319477269) (lf 8560262142083443769540) (lf 33537319477269) (lf 33537319477269)) (node (lf 2751766533) (lf 14967038111) (lf 2751766533) (lf 2751766533)) (node (lf 3288719401) (lf 1007735) (lf 3288719401) (lf 3288719401))))) (node (node (node (node (lf 1204357) (lf 4362477585) (lf 1007667) (lf 1204357)) (node (lf 1946329107) (lf 69823216705583) (lf 3309863) (lf 1946329107)) (node (lf 720662262378037388) (lf 22146793548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11275640994) (lf 436900847076114464) (lf 11275640994) (lf 11275640994))) (node (node (lf 1122313) (lf 34638307581975) (lf 8523833403) (lf 1122313)) (node (lf 30238650327059) (lf 140200551866527) (lf 3277151) (lf 30238650327059)) (node (lf 14966841503) (lf 5839151123) (lf 14966841503) (lf 14966841503)) (node (lf 127005875298467) (lf 6979878948) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 756688309946753156) (lf 106115288719529) (lf 70927023611969) (lf 756688309946753156)) (node (lf 17593863946260) (lf 106115624206496) (lf 102265856147496) (lf 17593863946260)) (node (lf 87046200935750735069642768) (lf 122060220711062) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8560081976655523119240) (lf 7047274569) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 5436219409) (lf 4362575931) (lf 3162383) (lf 5436219409)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 126456320278586) (lf 7969822190145161576584)) (node (lf 123708011454609) (lf 69825498701911) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228259887) (lf 1648378493627318318) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 12953460911) (lf 549504032302579762) (lf 2483101701)) (node (lf 1946329093) (lf 106115691405487) (lf 3227975) (lf 1946329093)) (node (lf 87971467526284) (lf 5167947789) (lf 87971467526284) (lf 87971467526284)) (node (lf 30239321546787) (lf 123709958062288) (lf 30239321546787) (lf 30239321546787))) (node (node (lf 40134926016521) (lf 531454995955236886) (lf 69826438225983) (lf 40134926016521)) (node (lf 10256777031044749778962) (lf 9371810785588483047582) (lf 3285391) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 5503483924) (lf 35736342749209) (lf 35736342749209)) (node (lf 1384489) (lf 4353927054535982596166) (lf 1384489) (lf 1384489))) (node (node (lf 9664831620) (lf 105565532897432) (lf 3227907) (lf 9664831620)) (node (lf 101715094462613) (lf 5167980613) (lf 1490998) (lf 101715094462613)) (node (lf 106113677910169) (lf 123709622395033) (lf 106113677910169) (lf 106113677910169)) (node (lf 3959808043) (lf 860201) (lf 3959808043) (lf 3959808043))) (node (node (lf 14026940557) (lf 1423172670715281436) (lf 3293455) (lf 14026940557)) (node (lf 87421711769747) (lf 1646665) (lf 87421711769747) (lf 87421711769747)) (node (lf 11208532131) (lf 1576329145188270110) (lf 11208532131) (lf 11208532131)) (node (lf 7449600047) (lf 17114718383) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 12953460881) (lf 974903) (lf 2483200005)) (node (lf 83572884127876) (lf 106115691372703) (lf 3244363) (lf 83572884127876)) (node (lf 6375612447) (lf 53331750363153) (lf 6375612447) (lf 6375612447)) (node (lf 56628540137507) (lf 843875) (lf 56628540137507) (lf 56628540137507))) (node (node (lf 9740205152083120300036) (lf 101717107859607) (lf 4722938507099913306174) (lf 9740205152083120300036)) (node (lf 118208171548823) (lf 70922862469153) (lf 3187075) (lf 118208171548823)) (node (lf 53328528777241) (lf 531476438915366982) (lf 53328528777241) (lf 53328528777241)) (node (lf 468400752277372936) (lf 130857454854310) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 1302673) (lf 4501284810151336230954) (lf 3326211) (lf 1302673)) (node (lf 119307280507017) (lf 565253) (lf 1753174) (lf 119307280507017)) (node (lf 106113677893785) (lf 1826971) (lf 106113677893785) (lf 106113677893785)) (node (lf 11678343330) (lf 128108608430249) (lf 11678343330) (lf 11678343330))) (node (node (lf 1543675923) (lf 35738356244511) (lf 3277077) (lf 1543675923)) (node (lf 10537361555) (lf 468418346611163204) (lf 10537361555) (lf 10537361555)) (node (lf 2751766563) (lf 140202833862871) (lf 2751766563) (lf 2751766563)) (node (lf 12819226795) (lf 1908945) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 11074117765) (lf 3959840803) (lf 7986798679) (lf 11074117765)) (node (lf 47830433718291) (lf 105015911309487) (lf 3342673) (lf 47830433718291)) (node (lf 12819112095) (lf 14027399313) (lf 12819112095) (lf 12819112095)) (node (lf 100616656707747) (lf 6980124740) (lf 100616656707747) (lf 100616656707747))) (node (node (lf 92919001391241) (lf 104465954168982) (lf 17114710206) (lf 92919001391241)) (node (lf 819742003801809042) (lf 576496490592469024) (lf 102265050841116) (lf 819742003801809042)) (node (lf 53328528744465) (lf 999917878962077846) (lf 53328528744465) (lf 53328528744465)) (node (lf 128105521160359) (lf 1908841) (lf 128105521160359) (lf 128105521160359))) (node (node (lf 2214731785) (lf 12752216234) (lf 3227913) (lf 2214731785)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 109963377180726) (lf 6789122479188201341064)) (node (lf 123708011454621) (lf 53332555702301) (lf 123708011454621) (lf 123708011454621)) (node (lf 26391097933836) (lf 549499634860179498) (lf 26391097933836) (lf 26391097933836))) (node (node (lf 10403111059) (lf 69823350956087) (lf 3326231) (lf 10403111059)) (node (lf 51129505521685) (lf 8560226109437932765320) (lf 51129505521685) (lf 51129505521685)) (node (lf 335909) (lf 140202699579551) (lf 335909) (lf 335909)) (node (lf 4362477615) (lf 974947) (lf 4362477615) (lf 4362477615))))) (node (node (node (node (lf 1335429) (lf 35737416572945) (lf 811091) (lf 1335429)) (node (lf 15944596496389) (lf 69823216705567) (lf 3195197) (lf 15944596496389)) (node (lf 87971467575444) (lf 5436448837) (lf 87971467575444) (lf 87971467575444)) (node (lf 11074289796) (lf 576514084926357536) (lf 11074289796) (lf 11074289796))) (node (node (lf 22541666164741) (lf 279253416822489110) (lf 8255266875) (lf 22541666164741)) (node (lf 47832446984211) (lf 140200551833775) (lf 3318163) (lf 47832446984211)) (node (lf 1318945) (lf 5570600981) (lf 1318945) (lf 1318945)) (node (lf 127005875364007) (lf 1892455) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 1946296333) (lf 106115288719513) (lf 8657838145) (lf 1946296333)) (node (lf 13745371906056) (lf 869299194036617376) (lf 109962437656616) (lf 13745371906056)) (node (lf 88521357631641) (lf 123709622509769) (lf 88521357631641) (lf 88521357631641)) (node (lf 8560118005452542083208) (lf 7047274537) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 9731940489) (lf 35738222026781) (lf 3211535) (lf 9731940489)) (node (lf 1269787) (lf 14362935495) (lf 126457259802696) (lf 1269787)) (node (lf 2617548835) (lf 53332690001951) (lf 2617548835) (lf 2617548835)) (node (lf 7449485359) (lf 1648386740300103726) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 1040503) (lf 4630585349)) (node (lf 10182728842672787832836) (lf 106115691405471) (lf 3342663) (lf 10182728842672787832836)) (node (lf 1302559) (lf 1712209) (lf 1302559) (lf 1302559)) (node (lf 30239724216359) (lf 123709958062240) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 40134926082057) (lf 531458844581478422) (lf 4722938507100450308190) (lf 40134926082057)) (node (lf 10256777044239291965458) (lf 9371806279240076607646) (lf 3309935) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 6174572564) (lf 53330676293663) (lf 53330676293663)) (node (lf 26940786647049) (lf 4353927054535982596134) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 253969) (lf 101717040758936) (lf 3252619) (lf 253969)) (node (lf 119307280507029) (lf 598085) (lf 1523770) (lf 119307280507029)) (node (lf 123705863954585) (lf 123159866687688) (lf 123705863954585) (lf 123705863954585)) (node (lf 3959775267) (lf 7047028777) (lf 3959775267) (lf 3959775267))) (node (node (lf 10805715081) (lf 1564735) (lf 3326223) (lf 10805715081)) (node (lf 102815008792731) (lf 40136939708425) (lf 102815008792731) (lf 102815008792731)) (node (lf 11476983971) (lf 15101321431) (lf 11476983971) (lf 11476983971)) (node (lf 11879702695) (lf 1958121) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 8523800679) (lf 4630683653)) (node (lf 85771907383428) (lf 140200686117047) (lf 3260747) (lf 85771907383428)) (node (lf 6375596055) (lf 1513254010118275088) (lf 6375596055) (lf 6375596055)) (node (lf 56628540203047) (lf 876643) (lf 56628540203047) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 105015642742935) (lf 4722938504900890050622) (lf 84122371432581)) (node (lf 118209782161559) (lf 292768064666468384) (lf 3219847) (lf 118209782161559)) (node (lf 35736342732817) (lf 531476438915366934) (lf 35736342732817) (lf 35736342732817)) (node (lf 468400752277356552) (lf 1071984270166769830) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 1433745) (lf 4501284810151336230938) (lf 3350935) (lf 1433745)) (node (lf 119309428007061) (lf 1638597) (lf 1835104) (lf 119309428007061)) (node (lf 123705863938201) (lf 1818778) (lf 123705863938201) (lf 123705863938201)) (node (lf 4094042149) (lf 15638012073) (lf 4094042149) (lf 4094042149))) (node (node (lf 1812127763) (lf 69823350956091) (lf 3211543) (lf 1812127763)) (node (lf 12550643867) (lf 468414498119122952) (lf 12550643867) (lf 12550643867)) (node (lf 2751766563) (lf 140202833862815) (lf 2751766563) (lf 2751766563)) (node (lf 12819226791) (lf 1712305) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 3959840787) (lf 7986798647) (lf 13221601413)) (node (lf 30238650343447) (lf 105015911309471) (lf 3178845) (lf 30238650343447)) (node (lf 14966595743) (lf 15101206673) (lf 14966595743) (lf 14966595743)) (node (lf 100617059377319) (lf 6980124708) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 101167352037526) (lf 17114579134) (lf 110511187435657)) (node (lf 1253401) (lf 576496490458251296) (lf 117658213859356) (lf 1253401)) (node (lf 53330676293657) (lf 122060287959190) (lf 53330676293657) (lf 53330676293657)) (node (lf 97318121808009) (lf 860263) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 3288473609) (lf 12752216218) (lf 3326217) (lf 3288473609)) (node (lf 7969714099905612644488) (lf 179226167279687) (lf 117659958689846) (lf 7969714099905612644488)) (node (lf 106113677861009) (lf 6241755165) (lf 106113677861009) (lf 106113677861009)) (node (lf 32988167700492) (lf 1957999) (lf 32988167700492) (lf 32988167700492))) (node (node (lf 84672462880915) (lf 69823350956079) (lf 3195163) (lf 84672462880915)) (node (lf 51131384602653) (lf 8560262138234951729288) (lf 51131384602653) (lf 51131384602653)) (node (lf 2751766533) (lf 1843297) (lf 2751766533) (lf 2751766533)) (node (lf 35737416622121) (lf 974899) (lf 35737416622121) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p2196008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1706051856508160cda2dfc13f057916f616783a48b5f08042d745bb826a031213dc27b0b7304bc15d409781ca038c0a980968b6f03cc12f420b8426082a27dc44509f516d6243849486070c6c1814027804e021c06545b38142027422745b18432086c22545af82fa14f22d3c41906ca10ba2cdc419066a166c217454b873a101c1944529811204cc2a544a787b21032250c0810a19118e1cb84f4822f044408b8386843f087c226c32308190c9e1cb839c84b312541cc844c83f707fc13f82b883bb0a0c21841db8732169a023c047098104c6201842708a6126208ac1b702ce06d2024c3630865011e25c84cf03b60f3420780470116020c212817d074a0c9c1cf82d3072e1282023c04904d2103c08a817d0aa20b4c16a8046805700ac09880ca808f05f420784250a6a0e7c0238409080e0e5c23884a108ce03a414282588093103c08a817d0aa20e7c16982d5080e0e5c02484a6839b080c0d840498a5211c424c846708c607ec0e6804903b9076e0ed80890102136c25d810706aa05f421d85350b5b0fa426c4589882610da230c31b0721076e1e684db03b61344230824f0b120b242d2c29b0419076e2d28265040205f415f81b703c215440998027061a076a2d5c415099916a6145828908cd169e0bb839e8b4b00ac09d80ca84cf099c09c82ba894f0cac1b0c45306c100360d8800d03690e6e1cd83b0894b0c24183832e8943126422a849f843a129a229c32b06160cb21b0c45309420d821b5c46508d6127c252836b06421434195830b06c1168e0968275057509ce0ff8273057104562128113022a0312143c277092d04562128117050d044e0898115086516862128369050d167e19682d50895120e13b84328337120c0cd4461852e0b141f9843c850f0a1c219444984ee155a0edc1e103b601240e8844908c116760c580990485166e16d83df0765166613f828108a1165e18b84490935165621282770a3d164e16783a08b23115418ac35909310c4618a83110b0d147e20c851e8b1f114424382e08b1b107c2c5c19307860e541d84589849e0b0a2c3c3690a0514a6015813d019501ee191809b00f5011e101804703c112de191832a84b31094218825903d20f6c25ac053095e0f9224bc201092d05d60c68175036511be23782e28967106c11444ad863e0e4a246c48d04bd12a61cb840c894f0e64206448d81f2002a244c42109511156244845488fb122423e44638912118a22fc48908bd014e2538052800712b400144838966120a23cc4b308f111ce2598472890f12cc2464471896e14a2225c4b7089511b625b848688d312dc2384465896a1192029c46d00a51196232805288a311a4029400388a2000a22ac45500051486124852086cf10841b344f7878613da2b8c3d70ae114d61df853483430f4c0d04585872a0eba2c1c2e5076512a619080a3066d0bfe17282fe88d711ac029444b8896000a249c19303650c1618283e5092612dc254433d816e0cf22c0c3270651120624080528287014c0a1848188ca12d4240457f80ae0154157434385ca0d0a235c4ad08d515f6209841509bd15ee1e883e907f115e61908328864f101c19383a08a4308f411d80b30a41132e14a829300b10f3e2bc83cf078a132a2bcc4c7078e139a287c20f0a1d15de15382a900b115d620183288ae70c8419c41a183420fac1da4571842601040e4456f80860722063c09b018d1176259845c8adb0fa41d94511848a14422b5c27109e5126624c83048a2708fc11e81f70a250bfe02182fe8ad3100c1954567813e026c2274555859e15522b2c0a3084208aa2b1c2dd0761119e23380528ac30e541d6455f84020afa2aec1a30475156e2238139057d15660c582db0771155e1338556892b1254182455782660aea2aac39507390d0605b83408aa70d6c2a645518742101c196454f859e14322a6c2cf065d152e01780ca8a9302dc2a3c2490479070606881c08a8b067411d449784ca0ae2229c30508a6125a2a1c02f018d13f60a784fc8a8302dc11f453f883e064c114453d8786064c0d8418983260f240d94185830a001c0c4453b82be083c12582c680e301c402c4539824e0aea248c1a30771083610a820d00b107c603881f100b111262248491060914de05b851a8a6b0e541cf453385d60f54173443786420cda21ac2f700c20bd21fdc43707f610d2298c42504a914be1ff8405086514b6077829f04bd14ae17283448a53124c18242a585460a9402c428f853e08f2146c28d051d147e1b28432823b097c130811d0a3d149e0ab852586360d341c9452385320a6c02c416d839205b40e54521833e016228fc1f500b114760d181c68a370b941a04519859204741604517833a08fa28ac29708790a3e14780588a23067c2884513823a0162105c20b00b1144614982388a1f082402c450d86420cb2285c35b065d11fe25b847e8a13092c26843a3872a0e8a283c31b0601141614184328a07014c1828467096e124a280c35b024304e41c3407d824201f405e44ff83260eba27ec16100b111be247845780a6115c23744fb827e0aea27cc31f072113de1ca84f582fa0e7a279c4470575113e0018053089612dc233444d8006113c22644f180060c1422684b30929056e18f821307f1052e0ad814b00b113be1e981a303910d9e054836704f613b619b840b0455) (ReplayFast.packedGroup 6 0xfe25d801d09aa14b405b803f034e01640a9818281c712ec13782d681c3038c07080f300de01621dac0b701c603840378512870f09ac2af426380ca0e2201fc263007e0b5a024c40300920cfa01fc29f053a016401f862684cf13dc260426385d20d0200ec01d09b505b61eb820b02d9007600e84d6828b0aec15c806303fa051200ec01d09a1051e19a8403080e10cc30b83b0807300e4049822101ba051c02c4221807a054c06e4105828e188200ec01d013208841a5810483ef12f42754037806e034e09c84ba806f1354222836504c50076110801d006e0d2c1758043088a092411e823f033a07dc06984d506ca0e1c06e80810a02099c14f80590a1a0b2c1eb85ee870f11141b2812704c7098c1c340d381a6036406e42b3859e0cb2131c35b097508ce2228431082e0f842c34221806e13640ffc3c109a507ee049823f033a002a0f9c4e5084a120a0c2c5d3036d04be2e3840c803b134426b84db003a02dc04c8105897a135200ec01d09ad02ee0fd82b280bb01740a2401d89b6130400e818481570c841b285e507f6108c1f180ab057a0c2405d81ff05ba0c1200ec01d020a06ac24740ab825e050405541ab888e0a1a082c01d069e0bb401b8221017e0b5c13784c1088e13542f283650642108c1fd8589017604bc0a080ab07c61362055c5c708d6114c23d80aa81e70a7411c81f304b90366048847c81770af41848389040e165a00ec01d088e08f413780d90176130206cc01d047e00dc11e81f7091a03cc07b8260803b1304223801d01b206ac082823281b3036406b818301e508ce121816f04b9060e07b8106803b00dc1a58447003a060c0d5c4470465060e17480bb04de090c0d581f304c60d541a2410584de02ee06a802384d612ea00ec0d7006e0d2c06c80f305d202ec2968105053a0074005802300b1007600e8182820b090c12e81f30355007600e80f7020907e60fc83b4897b0d942c4448f8992164c26240d584020ae201bc0d5006d11f6049800a87b302dc29940d58492068c06a823e806f134401b84d6856701e415f82bb040e166203cc12b026e114201bc3a7044202fc223803705da0d2c26d84c109aa0d9419083810b120b84245848f090e11f403c83d9025e050415981fb0b1d0f66184847080f3108c2d3851f07b20a0403c840c87030d942e24307888e0d942f285bb0af20e0c21182e1060e16d2159c321025e0acc05585e508a6108c24a4233899e08cc25d4267897e164c25e423384ee099a01bc0370982061625d826b0402156a0b8c4510b3207fc15e40f3888e0a1c260403789b60e041a780b70ac600dc06b8091012617840054037816e05c405b818501ba012c01b8067020a03cc00541858466002c025818500450e061a7825b07021302143c287099d0e062238331074e07ec1e684d3099e0b3c21282770b4210cc15c82bb00c60e043144171830a05c22c0c2cf0b021532132c12f070d096e13284ce81ab17cc06a40d381a610d20b8c1a502e2172412d81068097069c2968058804700dc0258022834f069c14e82428ac7036421ac1530a2502ee05d807f06aa158a17bc2f7086a00c21bec37d087d18a623782f48c4f054c06f4625863a15ea2edc1a30bb50df61be80588c47057c0a680588c43054c02c461f816a0aaa06ac0d50c3b082c27745218aee148201fc03f00b114ce12481a3047d0ed61dd85330769186e1e983e9076d18661f485d48adb0f442b6451587da01620f8c1f10a29185e0c5826f047118561b183fa89230f54172849084630b1411882c8808b01bc0224309870e0c241c4461384e20ae2308c455091d183e1b285008c1b049c023460b85ba0cd2304c0990675181e2e684668c0b02c411f423381e616dc119807e8c07064c11344b3842e12ca300c099044d17fe10b82288bfb11c40fe820508cd17ee10d809b04590ffe2f9855300b108be1e684c0844f08bc1ff8226819b06942e480cd04750ff620483fd0451066e0cd859889670a0c25944b7810612da2fcc3cb0beb0b3c2ee45d181ee04222d2c2c90b4a0b0a16bc0f704bd008e16b8022890300cc22f848e828b12040a242ad84c2049415645c181ee0d5a03dc08300f516ee20c85f489db10842764595884217022aac41f0ba114de1a5853680f7086c03d43c1878215522c9c4450b290c0e1a68302891b05bc0d542ad83ea0ab20eac3950782164a07cc0a30b75002607c8009000a12340ea82608bef083c2f34553833e0a7411d43dd8112154a0e8c1d107b9158e05d834485a30f041ca8562859b0b3416884f08beb0d942f28403066917ce11f8123047517c60cf82a7047517be18e82fc882f105c13f83e3086107560fa81d48bdb0a641f6843c8bd7106c2d4846706d210ca2f4c0430395179e02081ca8bcb111428f45e386e210fa2f0c1a5047d006600c82d88bbf103c13e84328bbb0cb4203839c84b30e5c12c45db8496083c10484cb00b2090605982408a3b092428e45d9849202cc07241e383ce078c1d745d78346092411d45cb85b617120f8c29705860b042e581f08bab0dd421d45d380c201741c445d18a7e064c20483ae889f063c0c6844e8b9f107c05182dd0ae51736041808b089509e615c82bf04f609e40a085028b97046c11e40ab80ea02aa2e4c1a50485171e21185028b8b0c8419a45c38a5e08a203cc0790155)) (q (ReplayFast.packedGroup 6 0x1174221827d02fa080407083a103620e640cd4265881e000a131c3bf079a0f2c27385d7098d0656114822b032e06542b3423386ca165203ec34500fa0d5a103c46509360c620a3c14f0bb102be1038146814b0d3402180a50492147405782ea815b0d3412480430a921574056421985ba007421683ac833709fc0cd402d805200b20fdc03d07fd03861e3839501c205f4100838703aa06dc09b803283e7068c12141c7868e0ba2088c1110226101411541838102060a01bc41f078600da0b8c4190701007620e801c82a7107416840e781ce097a0a3c137057d04ee2d8822a825f04cc04480c48207108c015c403005503b619080a3044e156419c4013825a004a00cc2fb00320c02064c3d7041602d40cf81c2817302e4076807e816b0f5c10585e700b102be1eb8043069a071c0e581ef041613f405a80e4815b0bac052c3d70a0d0076190860a8007000c26b40138276119a001c4290562000c00e84b9015a10a415880af04de09dc26780030972097c073801309760d5413b85c1099d004e09f808906b6040c2858013014902be0be801c815b04fc22284fb03ae0af2052c13f088a025a00ec42905620072015c3610ad1007626b8445014a00ac09f801d097602241ad850b0196003c04b401d814a00ac00e812f0982134c1eb84d7088a14d426c815309aa02b40fd8582815b0b9424883b90a5613340c58600803b135c00e82cf07960e842a88399072e022c04185908057029426b80c9088a04fc044835b0a5200ac0568501018a12dc0f984d302e213541b18099090e11e429582df015e162c26c40c989ae029425d80c9025f09bc13b82d7099d032622282010b7d02b6222860e814b000c25c4097865e0e2c0658061094a0bcc18b803508be1272028c5d30191013e13d85fd04f1000e00184da805b00b4227400389ae000c268403f877e158200ec3cb0b01000e18380ad0882007400184d4803b09f41b281470b85000e220827d01e6007405f8051007e0d6402782290456000c03a8323014a0cb4165809709b20f5417f4097872a065c097400381320cc428d84d9032a000c16a81810745013e13e84050a5e08cc1b1809709b100fe198844104fa03cc0fb80bf03e6013c10d803e809f08a4027822a807f102c10c832b06520b5401f41f386d209920a3c27d06ca07cc131836707020fec0a082dd028d01960a082bd00ca0e2a056c4d1060e1104056834f05da1354131c27d06ca054c1c083fb0a5e0eac11440ad860e0d2c028c441066202fc02884d3059e0a740bc818100060c8c03a832c80a309f4115840909a60f2c167839c809f013c195840301be10c423d81eb08d5013e03a80ad08ee11ec234846b011e07ac00b829e80071154001844b08f602b4028804f022e17ac211831483ef04e4024401d803a135a0f9c36504fa11142ef84050806108c1148367066a0fec1c481eb075605fe1f2830509620c4c22b40df86420c8c056401d803a134201bc1930b090076220801d006e04e406f84c304fa012206fc0df006d0436169854a81e7050410282bc81c305fc08640ab836a0034019409785ca0d0c04c8340806f1304183827d088200dc05f8097079a134c26a81f706ca147c05580f2812f09f405f82ed04c607cc04b84ea806f1304183833104fa110401b80bf012e038426c82e50682026428d4341844e08ac0c5840508620f7c1dd40e1860e02fc198809709a60f34070431182e614d2183c01d0999051e0f581468567110c100826b05710a7e2ba843081c309f422280e0806f00dc26b429d879616f201bc4c109a2007401b81f984fa133201bc44109a200dc0fc834b04c50a1e30882e084c70bb41d3815309a907ee1ef861483f30f34269801d006e13341d380e083ef0b3c2c0854d065205dc0bf8323007f000c23a808e806f007405f803705da0d2c01f81f38156054a01fc03f09d500de00e80bf069e0cc426683cf006e13620d5c06304c5069e0be85bc81c30b3c0be84630b020e841ac840107fa038421841a586220bd20a9c4450702147c1708423060e122c1ac8470828f177c1fd84230969043616a83a081e71014211835907f608a4070c18f06090336206842b075d02ae22283650a3e16ec29784030a7e02ac19b403f817e00fc1a584df0992025e1e3827d006d00fe26e84c704fa0f3c01bc445032614fc3018555043614bc1f18369015a11dc23d85b108d6081c006401d89b6135c268801d007e0f640d182490be608ec01b803d03f2016201bc249034617cc30e401d807e092400e8097006e02dc1a0823f05b6062c0864097807e007407984d506ca092404b8043019a02642c440cd886a039204bc59306ca1114124809703e6139c0fb82cf013214b425080e0812f09241df8589019a026416e823d09c60a7c14e80590072038401e8091012d03ce12483b5012203ca086c4d9072a0efc1d840f3849202dc0fd83b4819b18240a3403f89ae00fc268404b8ba606d201fc03f0981012613582ba807f012401f8267006e1114049809109b213541b2838105b6002c06681a504de0eec1ef83fa8093111414380b7088a0074024804b0975012605b803f01021114133801d05ae09bc26c853709a60124159403f898206ac01f80df827211141c3404b8a020d8c19f403f897600fc1b28267003a136421b80990096054c06f80670219) (q (ReplayFast.packedGroup 6 0x38e20d80e281ab091406a41e186fe0d3a0eec37f06a107661c884d683af0e3c26b41cf871a135a0e3c39309ad05860b084d682cb059426b414f829e135a0a8c15109ad07061b784d682c7058c26b41bd8692135a0dbc34709ad068e1a684d683430c7c26b419b8636135a0c8c37309ad063e1b884d683130dd426b415d82ba135a060c211018105b6108816c828f0e8c0c482ef0b1904fe311819f0382144207dc14701f5047629a813e81db17b4076402b80560474083413d87ae17a2009c249002604f402182e682db092c2b7414d82da053410641878b5a10ea0c1c62301c9048e05e812302360b120b6c15b05820a4c3114147828e00f4265415f89960b1a075c29701d5056e12382c305920854265415785ba10742b94071858607bc08d807082970b7c1cd40af87ae0c740574013802613620a3c55d09b105162ed84d8827f189426c413d8c3a136209bc53309b104ce2cd84d88263068426c412f8af61362096c2e509b104ae1f584d88253068c26c411587a61362089c3d109b104461dd84d882170edc26c410387721362080c3b309b103fe1d382ea81fb0e9c17440fb89de1362017c02f0925014609e805081f30a5c21f40c184960302076c52306f903ae29d852081b70bf406d82fa81c7109428240e1813e04a406240d585920b0c14a850e8187000c019409d866e0cd404e8286803f007c16c40c185920b040af828c8177078418683a4815b10940ee40a5863a0fe2050c3650675023611d85710aed022e04480f880fb0a1412a81e9086101a619b83350152163a031c42f07f607942e3405d88260b741e283b0803b0b6c03e40138346186a001c00309b6007412d8012803b004c011801d008f0a8416b401d8026008c00e813f008d007600e8447008f011c26b401d803a0af4266805d0402130202ec013003a0af420a81d70a6a0a7426c84d307a603b4056856c808f0dc42e0402b821601a408340138006136c07084d701f6104c04680bb017e004c26c83e9087610f41b182a70056022425d805d029612b41a985cb0ad900ae1f4843b06c6104c2e2854f05b615b4269401381f6104c190808d0176007400180bf077e0e5407582a70542004c044808b099e12ec02e814b00b6011c1b18437018200ac0f182b680570e541df8413064202842d9845708ce127c258842708e20f9c16983af02ce0e8a009c08d01f6104c19083bf072a03ac15080bb017e14342a782d509a6133c02e805b002600ac09382b5008e0d8c21c843700c6030c07184c080570e54190801d018a0adc05081e308ae16cc098849e8027104c1df839501c20c8400e855701aa0ae401581e3093e087c052801281f702ec26a408d81761354190857d003a0ac405f824d099a028c04680fb09b20fa421d8363066d03ee0518565044e180c2e782170316130426984cf0ae20a92075c43f087a0d8c1ef83370b3a0eba071c115036a06442d940bb81760dd430c85d5087e038c1f681230132016409784bb029613e202ec57700b9038e1a281c7067d038609f844701a900ae213802a81ab007415d40bb89ae04fc00e84f309ad01f61bc807c815f010417e40a58b9a167a031c3d702b5011e2308353071d007600184db017e018c19880a5015e135c1a8813f088e133413782b1087e0d8c2c480470712026416d830f047a090c12881bd0376068c18084d9003a134a057c26f0bc5029603180a304de16241b1843e811b10fc03cc363091101de1bc85c080c709bc26a8379087d017621f843d06ee1452024c20b00b9011e20985c480070124221840f00060dfc0238077099e09dc21285a305720aec218806303ce01e402f860680ef011c2218449099d017e10e81cf0a61011e0248443081e000c023805f05720aec0318127025a07f41bf84bb030601e202fc0e3008f094c0238049088604cc044812f05760afc065809904de0a0413f805f03f207cc046807708ce11fc075408d811204040ec853509b101e6207810306d610ca023c04900f2110c05f808d098a09dc29c8046811b110c306855e80f31304024844301aa038c2608443026601242af405d808201ca024c26b04b6103c001837f088612ec10c826f01ee1704130836303ea10cc0a581030102041a019c0490852017401982b10976096c10c80f7055a1702019c05d011a00cc132837f081e110c15d81110289017613580330092017425c826506fe110c03c80a4815b136417284d4814b0aec093852509a501e622182cf015a01e415d408d8092133202ec26506fe0acc2668443079a103c0be820103620af40db818f02220172024c4b9006609941bf80bb0092130425d81570a4e134c1e582cf011a096c0c185dc811b0924221840f057605141e0810f0226136421281a30c3a07ec267404981761304124804909a60d341eb8043014a051c181816d0042061a024c443059e02b4024837f00f302bc0958137059e0f2c1e081fd00f211bc22e82f505ee081c04684a481770f3415984bb0a4e069c26940af859e153c07e8578815b0ae415e80fb01fe0cba019c27d099a09dc267826504de12e40cd821905da09bc05684c1045e09ac22180bb08ba02bc070817d04020b5401981b6833709bc0cd821985ae12ea0cdc26b081e09bc13184d3059e066c07084c0833709bc12485490aba135426c83950431038622180af0176) (ReplayFast.packedGroup 6 0xe54208826f08760f7c02884c107ae047411481730316054200ec187072a10ec1f683df087e12ec01b804109a203b40ac80f90b4a133402884c10a12007401f404180ea07fa01bc4bb077e0e5426a80ff0082134400183c100fe12e426982a1054a041418e84cd006e0124260404189aa03fc208852302b2085407c84cd00a2065426084d3015e010418e801f00e501fe2678321082209bc001804b0972111c1d7807f021e0aa42668217032e10341158017084e0d64079850280ff0ac4267826f0556004c24b84c080eb0ac421d83ed00ee000c25c834b067e02dc30f403f882200fa02ec26f088e07da025c0750096066c0ff404b800612e403a805d00960fb40c7843a80eb063c0c3405d838e01740ff40718336078a02ec1a300b901a61e584d280cb085c141853080c717fc267405d800612e2029c24503e2136a024c049003e02ba013c135004e0f3420a8193006e16342fd82df0916026c22585b103da05dc11681cd013d005e001844700ca045c228847308f2037c194832b002e01d40474051882a0f1c27f40438436113201ec071058100e60c585850251008e1908365026500860c881d88037046403f4013804200e40b0803d00aa02fc01984db00460cc412480130416068407f8073003e02bc2698043003602e406e401b80460924067801b02a6145c005818b0c09010e0b081c68043010c05f8033004208dc0294021808602c412485450016014402b80bf0086008c01984db01660cc4124801301fe0f0426980af004202d2029c4db0086008c0598331049202340ff801280a3010c0598059049202fc01985f109b5010e02185468073148401c4043808604a41ca82490086067401c857700c60d6c094818b00460c842bb833101fe01742698329059602ba021c249047d008e26a80b700860d2c01180fd026d00e606184da8047008c26a8051012212ea011c4d5016e092428b800b09aa02dc02980690492021c01c80d30045021e0438069017e0a9c01984da804701a402984d5088e021c137802305750246029835b00d2135406180b7068a048426d4043810e010c26a812700a609bc034802309e5010e04384d5016e09240728043007a15040cf812901320162029c08709aa02dc12481bd0a82067c09480910a2601640298099824a03f419e4091807a058407240878a921352011c02300d300342684063897603641104023849202dc28b825b0046154c14780d904420162028c2490a82067c048400d84920144031800d037e034401e815e80a30924050854101420924043850f03920f5c006805101d602a40538069013205cc26a81d5097a13a2054c0a701420924043850f02c6059426581a1038d029e050816d03c204ea050c19f0c460352043c295048101a612485110305018e0068249037200f42658238801b003406a40538086068c072400d801a04fa028c14501f5012e0b0814f00b100b610281fd08a100460ec81d703360d4a006c2090c45000600684c1000209f4268800104de09f41418011001a12e412580c1005900c6083801b021100b626281e709c100a601684ce801b0f340148365082a1104008803100020034043804a801b0d940548289051609f42d4805306420cdc19a80a7044a014400681b508960bc40b48383071210340a1835d0b8d014e145828908ca11642d483650b1e01a40508325044a02ac028c1af02f605d42254029882a0d940008441015200440188289051609f402885a9019a08b40d981b1014e00a42c785c480530d9402984af0052112c03183350806101c2d3816b07b60f92031c36506660bc41c1838902860d742e38471094e018a066c00106ca021e112858880a30d94220814b03090046018800105120a2c141827d06ca110420a80a301520cdc19d8051045a100c19285a90b1e014c2d3846d095e03342278543010e005400883e504da0f6c0ef40cd86ca028c20a833b05b60004054822d031600c422083370806169c1ef810b05120a2c0288053090a101c0cc8167077a0e7a054c40b04460cda018c32100020d9422084150b1205c4111822500620efc066403188020ea42d3402d8972130406084d0800311041198365082a13b428f83fb0a5e02a4053840308460f7c1148335031607ac16d83ab021605fc1de8383031a119402980690b8e1164242830b05f200b40188001033106361b28441082a147c1fd842309da02a4297822903d6100c19a83ab02fe0e0c0c583df05b6042c1de818d0ba60be41858304831b0d94220851f07f6100c211833505c2121c25583e480970d94220814b009505960b182c6829711041b281aa8277091410881650581027e051809f08a2159c243814a80cf01b403382fc813716c409d822901360634225415787960b3c1ce85f5074a0c9c2038399002a0214194845506be126205cc09902ad02460588091044202e402c4195878a0b741d6413d862204f20c4c05b032904861b18189088e04820b2c4cb02ca03520e7c2750b7107160db81ce82b705740ec415180820712015c0f7005505360b2815103c902560a6815a8013006c004809483cf084416041e580b2083409583f883c7068c0b181c6832b107c0ca4069884201a203ec42500f900be1e4802e827f092c09f40fb849603ea0a6c2470299028620c80a080930154024416d87ae05b2056c41b0159)))) (q (q (ReplayFast.packedGroup 5 0xb641f983f10592011417e403d802a044c080812b0206002404a84b907e60fc400c81dd007a08c41a2811f00b201bc02b82fd01120b2c285403d846e08d401e4023842201c200ac0150bf2134a00ac07509a601a400484c108820b3c08a83a5064e0e7400a8401080e008c1948359062a096424a845f0106121c17182f680eb134c1e681a680e3092c02a82c880db044c052406b89ea1302010c021008d019e0a484ba80af056425d405582aa12ea027c43b09b5012621f84da808f10f426d40418546136a01bc29b09b500ce14c84da80630de426d402d8522136a015c29709b500861f684da803b16b426d401b884e074200bc11b0035004e10980868007111c00e84cf04b6073c00184b9002e0d6401081410056004c2d584cd0c26085c138804f005a08ac042847901bd00ae260822f04e6118c281401784b6133c22381cf000612e401081390282005c00984c1045e08040be827308c602ec2814017888e16ac2668613042e09c40fe80168043000c25c84470ad6157c2668013098100762238003004212ec28083630066007426d40218042000c01984db00560a8c018402b800612e401581050ba100ae0108003006e00ac02a80ef04be00cc15284da806f000c02b803309b60a94018c25d0b6e074c005402b80b201b40358003097200cc26d8077005603dc02384d50102036413084cd0a9e05bc269812f009216bc2604021800612e4049802a80230fc41f780da8013004400480908023066c00881c10389004600880210276023a010c19b00e212e400484bb0112135426680a3018a049c03c81d8802301c4047803100420042018c03709b601c425c82ed001212ec2078363045e02242ee84d50982099c16a832103b60272010c2670081002601b84db081e01c4047815d0042066c0e381d9036e0d8c0c88355041a00c40838109058a007c004857f027601d416d806704ce044a03ac5c509a90086047815d004201c401b807f03420fdc01882c506aa03dc07880f50996004415780bd049e01d41a24071811e058c0388099037a0b9c04d80210496035c083835502b60fd41f8810109ee0f04263409b813612ea010c08f059208341fb80208137023c038804c8133023c0b1807103ae071c0d083550062024625d804d82ae134a018c10900620132047c03709b6030c268408d88361332043c3d70149021621384a880ff071c0ec81c106a501d607e813080bb0c8c042832a80a3020c063404b84de0624146404987ae04740b981508083066c089814c806f063c00e4017802e08aa00ec43f003a00dc268805d009500de0c381ff087e0a4426780f9099a085c2918215030e) (ReplayFast.packedGroup 4 0x30c2688005072a004c021844b09e2122c1f08010802700142028423084a13c4267807b0096039a003c5350009000e00380050005001e27b8003098210441df80070056091400a83df007208ea003c0090006006400384cd097204d429a8179030202241ad83dd0116017406580e108960082003c4b90982084400e84cf077e014c26683950a6a0e741e0817903020b2c16984d307ae006c0238013000d006e1ca83df07e200fc00d82db09e20bf40128050803b00b400f82c50092047c00e401989ee000c018804d00321302018c2670006092c108813c8033015412582c3003201c2010c45b094600d41b680610709000e26880030011007e0208020803b015c02c4019841e001a00ac02b008d004616f803e800f00dc0198058800b001400e8047006e0834019805900da00ac016826f009e00c41738111031616ac03184cc800b0054002812d05b600240b884d4800b00540898103020204ac01e80050032092c0d4800705b2004200cc0150226040409580050c460fcc1644005807a005408981010256040c0228211000a06ec0dc8519016900160048015022604041f8801903ba040c01e80450422023409583df05da0bf416c801f000a048c1a2836306f6016402d8073024e110421783890612108c2cb40458256044c0d4824f000e)) (q (ReplayFast.packedGroup 3 0x140088001001e13040be802f004d003e00180c309a200140d6853500061104008800d0972060409a835b0112025a003c0030186001c268400d8006030c2688005001e13340068266801f02fc00180c309a200141df8001002613040be81930b1a14f41d1814703660b7c101800f0901004e00180bf0186134400283bf081e110400881ad005210941348283042e019403e84b301c602b412b805f07b6062c1d580e902da134c16681a48023000c06184d1000a0e541df806b0006030c26880230972002400283bf0026001c0b9817903020f042698011099a035412280670191004e1ac810c8023000c0048001081e) (q (ReplayFast.packedGroup 1 0x1334133813502ae000c06184d1048a0844269800707ae05cc0e581c30bee0324012803b033a132c065800b058e020400b4001801a12e400180c309a2) (ReplayFast.packedGroup 0 0x12000c06184d1000a004400684b90002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2196008 : (runProg 5 (evenMask 217) (s2196008,get4 s2196008 0) p2196008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h26 h28 h44 h58 h60 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u122 (R u118 Z3195 118) 122) 126)
  have u110 := (R u126 (R u122 (R u118 Z3201 118) 122) 126)
  have u94 := (R u126 (R u122 (R u118 Z3202 118) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u22 := (R (R (R Z3999 u26 26) u86 86) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2196008 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u22 Z1193 22),(R u57 Z2923 57),(R u1 Z6 1)⟩,⟨Z440,Z1563,Z3469,Z440⟩,⟨(R Z673 u142 142),Z1869,(R Z673 u142 142),(R Z673 u142 142)⟩,⟨(R u50 (R u22 Z883 22) 50),Z2444,(R u50 (R u22 Z883 22) 50),(R u50 (R u22 Z883 22) 50)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,(R u57 Z3015 57),(R u65 Z71 65)⟩,⟨Z500,Z1592,Z3746,Z500⟩,⟨(R u71 Z742 71),(R u57 (R u42 Z2067 42) 57),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z950,(R (R (R u50 Z2565 50) u58 58) u178 178),Z950,Z950⟩⟩,⟨⟨Z186,(R Z1392 u123 123),(R u60 Z3270 60),Z186⟩,⟨Z547,(R (R Z1654 u94 94) u128 128),(R (R Z3981 u26 26) u90 90),Z547⟩,⟨Z778,(R (R Z2220 u105 105) u123 123),Z778,Z778⟩,⟨Z1017,(R u50 Z2650 50),Z1017,Z1017⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z3372,(R u7 Z341 7)⟩,⟨Z595,(R (R (R Z1788 u3 3) u33 33) u39 39),Z4050,Z595⟩,⟨Z802,(R (R Z2353 u45 45) u62 62),Z802,Z802⟩,⟨(R (R (R u22 Z1102 22) u54 54) u150 150),Z2817,(R (R (R u22 Z1102 22) u54 54) u150 150),(R (R (R u22 Z1102 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,(R u57 Z2927 57),(R u65 Z31 65)⟩,⟨(R u42 Z453 42),Z1571,Z3613,(R u42 Z453 42)⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 Z1907 37),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R Z2460 u44 44) u176 176),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z157,(R (R Z1363 u28 28) u155 155),Z3211,Z157⟩,⟨Z512,Z1598,Z3820,Z512⟩,⟨Z759,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z759,Z759⟩,⟨(R Z964 u67 67),Z2606,(R Z964 u67 67),(R Z964 u67 67)⟩⟩,⟨⟨(R Z269 u5 5),Z1428,Z3318,(R Z269 u5 5)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1658 u94 94) u128 128),Z3991,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z787,Z2256,Z787,Z787⟩,⟨Z1021,Z2657,Z1021,Z1021⟩⟩,⟨⟨(R u71 Z362 71),(R u22 Z1508 22),Z3385,(R u71 Z362 71)⟩,⟨Z605,(R (R (R Z1814 u67 67) u97 97) u103 103),Z4113,Z605⟩,⟨(R u1 Z821 1),Z2392,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1145 7),(R u120 Z2837 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z1226 120),(R u60 (R u57 Z3001 57) 60),(R u1 Z40 1)⟩,⟨Z467,Z1583,Z3661,Z467⟩,⟨(R u7 Z710 7),Z2022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z924,(R (R Z2485 u110 110) u128 128),Z924,Z924⟩⟩,⟨⟨(R Z162 u3 3),Z1372,(R Z3233 u191 191),(R Z162 u3 3)⟩,⟨Z522,Z1606,Z3825,Z522⟩,⟨Z769,Z2170,Z769,Z769⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2618 u179 179),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1446 u90 90) u124 124),Z3323,(R u7 Z314 7)⟩,⟨Z577,(R u50 Z1728 50),(R (R Z4019 u26 26) u90 90),Z577⟩,⟨Z794,(R (R Z2272 u106 106) u124 124),Z794,Z794⟩,⟨(R u22 Z1032 22),(R u120 Z2679 120),(R u22 Z1032 22),(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 Z368 71),Z1554,Z3413,(R u71 Z368 71)⟩,⟨(R u109 Z629 109),Z1825,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z859 u89 89) u113 113),(R u109 Z2411 109),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1165 71),(R u120 (R u118 Z2888 118) 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1250 57),(R u57 Z3011 57),(R u65 Z65 65)⟩,⟨Z493,Z1588,Z3670,Z493⟩,⟨(R u71 Z733 71),(R (R Z2035 u39 39) u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z940 u3 3),(R u57 (R u50 Z2497 50) 57),(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨Z181,(R Z1388 u89 89),Z3257,Z181⟩,⟨Z531,(R (R Z1628 u28 28) u160 160),(R (R Z3942 u26 26) u90 90),Z531⟩,⟨Z774,(R (R Z2194 u44 44) u171 171),Z774,Z774⟩,⟨Z999,(R (R Z2644 u113 113) u123 123),Z999,Z999⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1473 u157 157),Z3351,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z591,(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),(R (R Z4029 u26 26) u90 90),Z591⟩,⟨Z798,(R u42 Z2340 42),Z798,Z798⟩,⟨(R u22 Z1088 22),(R u37 Z2712 37),(R u22 Z1088 22),(R u22 Z1088 22)⟩⟩,⟨⟨(R u1 Z401 1),Z1558,Z3425,(R u1 Z401 1)⟩,⟨(R u109 Z644 109),(R (R Z1844 u44 44) u164 164),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u50 (R u22 Z871 22) 50),(R u109 Z2420 109),(R u50 (R u22 Z871 22) 50),(R u50 (R u22 Z871 22) 50)⟩,⟨(R u71 Z1175 71),(R (R u120 Z2910 120) u128 128),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u22 Z1194 22),(R u57 Z2924 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u42 Z444 42),Z1566,Z3501,(R u42 Z444 42)⟩,⟨(R Z674 u142 142),Z1870,(R Z674 u142 142),(R Z674 u142 142)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z2456 u44 44) u176 176),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩⟩,⟨⟨Z87,Z1353,(R u57 Z3116 57),Z87⟩,⟨Z503,Z1594,Z3752,Z503⟩,⟨(R u71 Z748 71),(R u57 (R u42 Z2074 42) 57),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z952,(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178),Z952,Z952⟩⟩,⟨⟨Z187,(R (R Z1393 u89 89) u123 123),(R u60 Z3271 60),Z187⟩,⟨Z551,(R (R Z1655 u94 94) u128 128),Z3982,Z551⟩,⟨Z779,(R Z2221 u123 123),Z779,Z779⟩,⟨Z1018,(R u50 Z2651 50),Z1018,Z1018⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1499 u89 89) u125 125),Z3380,(R u7 Z342 7)⟩,⟨Z596,(R (R (R Z1791 u3 3) u33 33) u39 39),Z4053,Z596⟩,⟨Z803,Z2382,Z803,Z803⟩,⟨(R u7 Z1135 7),Z2824,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u120 Z1215 120),(R u57 Z2928 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u42 Z455 42),Z1572,Z3644,(R u42 Z455 42)⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 Z1910 37),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z917,(R (R Z2461 u44 44) u176 176),Z917,Z917⟩⟩,⟨⟨Z158,(R (R Z1364 u28 28) u155 155),Z3226,Z158⟩,⟨(R Z514 u3 3),Z1600,Z3821,(R Z514 u3 3)⟩,⟨Z761,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z761,Z761⟩,⟨(R Z966 u67 67),Z2613,(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨Z284,Z1437,Z3319,Z284⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1712,Z3994,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z788,Z2258,Z788,Z788⟩,⟨Z1022,(R u60 (R u50 Z2661 50) 60),Z1022,Z1022⟩⟩,⟨⟨(R u71 Z363 71),(R u22 Z1514 22),Z3386,(R u71 Z363 71)⟩,⟨(R (R Z625 u5 5) u45 45),(R (R (R Z1817 u67 67) u97 97) u103 103),Z4142,(R (R Z625 u5 5) u45 45)⟩,⟨(R Z833 u145 145),(R (R Z2404 u39 39) u45 45),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R u7 Z1148 7),(R u120 Z2839 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z1227 120),(R u60 (R u57 Z3002 57) 60),(R u1 Z42 1)⟩,⟨Z477,Z1584,Z3663,Z477⟩,⟨(R u7 Z713 7),Z2026,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z926,(R (R Z2487 u110 110) u128 128),Z926,Z926⟩⟩,⟨⟨(R Z163 u3 3),Z1373,(R Z3234 u191 191),(R Z163 u3 3)⟩,⟨Z525,Z1609,Z3854,Z525⟩,⟨Z770,Z2185,Z770,Z770⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2641 u113 113) u123 123),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1447,Z3324,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z579,(R u50 (R u42 Z1729 42) 50),(R (R Z4022 u26 26) u90 90),Z579⟩,⟨Z795,(R (R Z2273 u106 106) u124 124),Z795,Z795⟩,⟨Z1060,(R u120 Z2680 120),Z1060,Z1060⟩⟩,⟨⟨Z386,Z1555,Z3415,Z386⟩,⟨Z631,Z1831,Z631,Z631⟩,⟨Z864,(R u109 Z2412 109),Z864,Z864⟩,⟨(R u71 Z1167 71),(R u120 (R u118 Z2889 118) 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1251 57),(R u57 Z3012 57),(R u65 Z66 65)⟩,⟨Z496,Z1589,Z3689,Z496⟩,⟨(R u71 Z736 71),(R u120 Z2054 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z943 u3 3),(R u57 Z2503 57),(R Z943 u3 3),(R Z943 u3 3)⟩⟩,⟨⟨Z183,(R (R Z1389 u89 89) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128),Z183⟩,⟨Z535,(R (R Z1629 u28 28) u160 160),(R (R Z3962 u26 26) u90 90),Z535⟩,⟨Z775,(R (R Z2195 u44 44) u171 171),Z775,Z775⟩,⟨Z1004,(R (R Z2646 u113 113) u123 123),Z1004,Z1004⟩⟩,⟨⟨Z334,Z1487,Z3352,Z334⟩,⟨Z592,Z1765,(R (R Z4033 u26 26) u90 90),Z592⟩,⟨Z799,(R u42 Z2342 42),Z799,Z799⟩,⟨(R (R (R u22 Z1098 22) u54 54) u150 150),(R u37 Z2716 37),(R (R (R u22 Z1098 22) u54 54) u150 150),(R (R (R u22 Z1098 22) u54 54) u150 150)⟩⟩,⟨⟨(R Z410 u137 137),Z1559,Z3427,(R Z410 u137 137)⟩,⟨Z664,Z1865,Z664,Z664⟩,⟨(R u22 Z876 22),(R u109 Z2421 109),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u22 Z1183 22),(R u57 Z2919 57),(R u22 Z1183 22),(R u22 Z1183 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u22 Z1196 22),(R u57 Z2925 57),(R u65 Z21 65)⟩,⟨(R u42 Z447 42),Z1568,Z3505,(R u42 Z447 42)⟩,⟨(R Z699 u94 94),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R (R Z2457 u44 44) u176 176),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z141,Z1358,(R u57 Z3118 57),Z141⟩,⟨Z505,Z1595,Z3754,Z505⟩,⟨(R u71 Z751 71),(R u57 Z2080 57),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z958,(R (R (R (R u50 Z2567 50) u54 54) u58 58) u178 178),Z958,Z958⟩⟩,⟨⟨(R Z188 u67 67),Z1425,Z3274,(R Z188 u67 67)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1656 u94 94) u128 128),Z3983,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z780,(R (R Z2222 u105 105) u123 123),Z780,Z780⟩,⟨Z1019,(R u60 Z2655 60),Z1019,Z1019⟩⟩,⟨⟨(R u7 Z344 7),(R u22 Z1502 22),Z3382,(R u7 Z344 7)⟩,⟨Z597,Z1799,Z4060,Z597⟩,⟨Z804,Z2388,Z804,Z804⟩,⟨(R u7 Z1137 7),(R (R Z2829 u39 39) u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1217 120),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u1 Z38 1)⟩,⟨(R u42 Z458 42),Z1581,Z3645,(R u42 Z458 42)⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 Z1912 37),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z919,(R (R Z2482 u110 110) u128 128),Z919,Z919⟩⟩,⟨⟨Z160,(R (R Z1365 u28 28) u155 155),Z3231,Z160⟩,⟨(R Z515 u3 3),Z1604,Z3823,(R Z515 u3 3)⟩,⟨Z764,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z764,Z764⟩,⟨Z970,(R Z2615 u179 179),Z970,Z970⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R (R Z1443 u90 90) u124 124),Z3321,(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨Z575,(R u50 Z1724 50),(R (R Z4017 u26 26) u90 90),Z575⟩,⟨Z790,Z2267,Z790,Z790⟩,⟨(R u22 Z1025 22),(R u60 (R u50 Z2662 50) 60),(R u22 Z1025 22),(R u22 Z1025 22)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1523 u26 26) u62 62),Z3388,(R u71 Z364 71)⟩,⟨Z626,Z1818,Z626,Z626⟩,⟨(R u65 Z840 65),(R (R Z2408 u39 39) u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1149 7),(R u120 Z2841 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1228 120),(R u60 (R u57 Z3003 57) 60),(R u1 Z43 1)⟩,⟨(R (R Z490 u90 90) u106 106),Z1585,Z3665,(R (R Z490 u90 90) u106 106)⟩,⟨(R u7 Z714 7),Z2029,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z932,(R u57 (R u50 Z2490 50) 57),Z932,Z932⟩⟩,⟨⟨(R Z164 u3 3),Z1375,(R Z3235 u191 191),(R Z164 u3 3)⟩,⟨Z526,Z1626,Z3866,Z526⟩,⟨Z771,(R (R Z2191 u44 44) u171 171),Z771,Z771⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2642 u113 113) u123 123),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1469 u157 157),Z3327,(R u71 Z320 71)⟩,⟨Z581,(R u50 (R u42 Z1732 42) 50),(R (R Z4026 u26 26) u90 90),Z581⟩,⟨Z796,(R u109 (R u101 Z2317 101) 109),Z796,Z796⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z2683,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z1556,Z3417,(R u1 Z389 1)⟩,⟨(R u109 Z632 109),(R (R Z1839 u44 44) u164 164),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u22 Z865 22),Z2414,(R u22 Z865 22),(R u22 Z865 22)⟩,⟨(R u71 Z1169 71),(R u120 (R u118 Z2897 118) 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1253 57),(R u57 Z3013 57),(R u65 Z67 65)⟩,⟨Z497,Z1590,Z3696,Z497⟩,⟨(R u71 Z739 71),(R u120 Z2056 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z945,(R (R (R (R u50 Z2562 50) u54 54) u58 58) u178 178),Z945,Z945⟩⟩,⟨⟨Z184,(R (R Z1390 u89 89) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128),Z184⟩,⟨(R Z540 u67 67),(R (R Z1631 u28 28) u160 160),Z3964,(R Z540 u67 67)⟩,⟨Z776,(R Z2218 u105 105),Z776,Z776⟩,⟨Z1005,Z2647,Z1005,Z1005⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z3353,(R u7 Z339 7)⟩,⟨Z593,Z1773,Z4038,Z593⟩,⟨Z800,Z2344,Z800,Z800⟩,⟨(R (R (R u22 Z1099 22) u54 54) u150 150),(R (R Z2722 u54 54) u181 181),(R (R (R u22 Z1099 22) u54 54) u150 150),(R (R (R u22 Z1099 22) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z424 65),Z1560,Z3430,(R u65 Z424 65)⟩,⟨Z665,Z1867,Z665,Z665⟩,⟨(R u50 (R u22 Z877 22) 50),Z2427,(R u50 (R u22 Z877 22) 50),(R u50 (R u22 Z877 22) 50)⟩,⟨(R u22 Z1184 22),(R u57 Z2920 57),(R u22 Z1184 22),(R u22 Z1184 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1199,(R u57 Z2926 57),(R u65 Z22 65)⟩,⟨Z451,Z1569,Z3599,Z451⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 Z1906 37),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z2458 u44 44) u176 176),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z155,(R (R Z1362 u28 28) u155 155),(R u57 Z3123 57),Z155⟩,⟨Z509,Z1597,Z3756,Z509⟩,⟨Z758,(R u42 Z2126 42),Z758,Z758⟩,⟨Z961,Z2594,Z961,Z961⟩⟩,⟨⟨(R u22 Z261 22),Z1426,(R u60 Z3283 60),(R u22 Z261 22)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1657 u128 128),Z3987,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z785,Z2254,Z785,Z785⟩,⟨Z1020,(R u60 Z2656 60),Z1020,Z1020⟩⟩,⟨⟨(R u71 Z361 71),Z1503,Z3384,(R u71 Z361 71)⟩,⟨Z599,(R (R (R Z1813 u67 67) u97 97) u103 103),Z4109,Z599⟩,⟨(R u1 Z814 1),Z2389,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),(R (R Z2830 u39 39) u56 56),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,(R u60 (R u57 Z3000 57) 60),(R u1 Z39 1)⟩,⟨(R Z461 u26 26),Z1582,Z3651,(R Z461 u26 26)⟩,⟨Z705,Z2011,Z705,Z705⟩,⟨Z922,(R (R Z2484 u110 110) u128 128),Z922,Z922⟩⟩,⟨⟨Z161,(R (R Z1366 u28 28) u155 155),(R Z3232 u191 191),Z161⟩,⟨(R Z519 u3 3),Z1605,Z3824,(R Z519 u3 3)⟩,⟨Z768,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z768,Z768⟩,⟨Z982,(R Z2616 u179 179),Z982,Z982⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1444 u90 90) u124 124),Z3322,(R u7 Z304 7)⟩,⟨Z576,(R u50 (R u42 Z1726 42) 50),(R (R Z4018 u26 26) u90 90),Z576⟩,⟨Z791,(R (R Z2270 u106 106) u124 124),Z791,Z791⟩,⟨(R u22 Z1028 22),(R u60 Z2667 60),(R u22 Z1028 22),(R u22 Z1028 22)⟩⟩,⟨⟨(R u71 Z365 71),Z1553,Z3390,(R u71 Z365 71)⟩,⟨Z628,Z1822,Z628,Z628⟩,⟨(R u65 Z849 65),(R u109 Z2409 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),(R u120 (R u118 Z2886 118) 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R u57 Z3010 57),(R u1 Z44 1)⟩,⟨(R (R Z491 u90 90) u106 106),Z1586,Z3666,(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z723 7),(R (R Z2034 u39 39) u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z935,(R u57 (R u50 Z2493 50) 57),Z935,Z935⟩⟩,⟨⟨Z178,Z1384,(R Z3236 u191 191),Z178⟩,⟨Z529,(R (R Z1627 u28 28) u160 160),Z3868,Z529⟩,⟨Z772,(R (R Z2193 u44 44) u171 171),Z772,Z772⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2643 u113 113),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1470 u157 157),Z3328,(R u71 Z321 71)⟩,⟨Z588,(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),(R (R Z4027 u26 26) u90 90),Z588⟩,⟨Z797,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),Z797,Z797⟩,⟨(R u22 Z1087 22),(R u120 Z2692 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩⟩,⟨⟨(R u1 Z398 1),Z1557,Z3424,(R u1 Z398 1)⟩,⟨(R u109 Z635 109),(R (R Z1842 u44 44) u164 164),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u50 Z868 50),Z2418,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R u71 Z1172 71),(R u120 (R u118 Z2901 118) 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1254 57),(R u57 Z3014 57),(R u65 Z68 65)⟩,⟨Z499,Z1591,Z3742,Z499⟩,⟨(R u71 Z740 71),(R u120 Z2057 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z948,(R (R (R (R u50 Z2563 50) u54 54) u58 58) u178 178),Z948,Z948⟩⟩,⟨⟨Z185,(R (R Z1391 u89 89) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128),Z185⟩,⟨Z546,(R (R Z1632 u28 28) u160 160),Z3972,Z546⟩,⟨Z777,(R (R Z2219 u105 105) u123 123),Z777,Z777⟩,⟨Z1008,(R u60 (R u50 Z2649 50) 60),Z1008,Z1008⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z3359,(R u7 Z340 7)⟩,⟨Z594,(R (R (R Z1787 u3 3) u33 33) u39 39),Z4042,Z594⟩,⟨Z801,(R u42 Z2347 42),Z801,Z801⟩,⟨(R (R (R u22 Z1101 22) u54 54) u150 150),Z2806,(R (R (R u22 Z1101 22) u54 54) u150 150),(R (R (R u22 Z1101 22) u54 54) u150 150)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1562,Z3443,(R (R Z436 u89 89) u105 105)⟩,⟨Z668,Z1868,Z668,Z668⟩,⟨(R u50 Z880 50),Z2435,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1187,(R u57 Z2922 57),Z1187,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2196008 ok2196008)
