import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2467264 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 102815948431523) (lf 12175328519692063703106) (lf 13577312605488242360368)) (node (node (lf 1695889) (lf 11543371820) (lf 1695889) (lf 1695889)) (lf 62125695639569) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 1753288) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 13134568226422340206628) (lf 3326235)) (node (lf 2751766563) (lf 7084410014100092207262) (lf 9224444023324234498218) (lf 3359079))) (node (node (node (lf 2483101701) (lf 1245251) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651620) (lf 7315496973) (lf 1007715)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 106114751733905) (lf 6241869853) (lf 14093884496544902398014)) (node (node (lf 990879889489084556) (lf 17046683727) (lf 990879889489084556) (lf 990879889489084556)) (lf 8389107771) (lf 108203214782563847118569510) (lf 3178801)) (node (lf 125905692565637) (lf 141300197630113) (lf 68726792233005) (lf 3359091))) (node (node (node (lf 581639) (lf 10469531676) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1712335) (lf 1040503)) (node (node (lf 1253523) (lf 139650460008506) (lf 1253523) (lf 1253523)) (lf 12282388627) (lf 8523603999) (lf 141304359002305)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 62129454243881) (lf 3277119)) (node (lf 127005338443943) (lf 1459208065340948484) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 7379382255801213173892) (lf 13087604776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 1728659) (lf 8389615707)) (node (node (lf 118209782210711) (lf 1597519) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 6913040483) (lf 3211529)) (node (lf 106113677861009) (lf 106115691405495) (lf 1080992019110461640) (lf 3195211)) (node (lf 10920940892388331913224) (lf 114912455614661) (lf 132507192090855) (lf 11543830572)))) (node (node (node (node (lf 1106053) (lf 16107044871) (lf 1106053) (lf 1106053)) (lf 129205167055019) (lf 1925325) (lf 132507192074417)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 837756402579759250) (lf 16913072252) (lf 837756402579759250) (lf 837756402579759250)) (lf 855786745484361882) (lf 130307497681093) (lf 3211559)) (node (lf 55528357437477) (lf 1581121) (lf 62129722712109) (lf 3244397))) (node (node (node (lf 9463472261) (lf 1695896) (lf 9463472261) (lf 9463472261)) (lf 130304007577771) (lf 14832738501) (lf 2056439)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 8855234388183685070992) (lf 8389369885) (lf 141304358887615)) (node (node (lf 2080595991) (lf 16107880560) (lf 2080595991) (lf 2080595991)) (lf 4362575901) (lf 131407143297191) (lf 3424565)) (node (lf 1026915284114751620) (lf 1153027620231053472) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 1712209) (lf 8523800631)) (node (node (lf 1253509) (lf 12885549120) (lf 1253509) (lf 1253509)) (lf 169328817618980) (lf 140202699579551) (lf 141304291885248)) (node (lf 1318945) (lf 35738356211743) (lf 7047258153) (lf 3408193)) (node (lf 127005875364007) (lf 15369576645) (lf 9298240007368015970476) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 14362673192) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 14832787653) (lf 8523833403)) (node (node (lf 10805780631) (lf 15301640259) (lf 10805780631) (lf 10805780631)) (lf 9076653869361651925158) (lf 15504023779) (lf 3162383)) (node (lf 2886000675) (lf 106115691372719) (lf 1925227) (lf 3211615)) (node (lf 128104447385737) (lf 128106595131529) (lf 140203907735727) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 1925315) (lf 9445818464107210014896)) (node (node (lf 3288473613) (lf 102266795671606) (lf 3288473613) (lf 3288473613)) (lf 132503030849705) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 1126002723126591642) (lf 1044961022799544484) (lf 3375401)) (node (lf 6778363941) (lf 1441187619047702560) (lf 68727060930661) (lf 3309935))) (node (node (node (lf 11074117765) (lf 16107372656) (lf 11074117765) (lf 11074117765)) (lf 792728653582860428) (lf 14832738445) (lf 2056419)) (node (node (lf 1812127763) (lf 13423296570) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 139103053766813) (lf 140203773386943)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 68723839311901) (lf 9076843046387410583718) (lf 3359031)) (node (lf 56628540153895) (lf 581699) (lf 139104396091621) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 131951865233436) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 114912724066449) (lf 17114783927)) (node (node (lf 1252017190627065862) (lf 126456722931776) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 20670021668) (lf 6376103969) (lf 3195139)) (node (lf 2214830097) (lf 69823216705591) (lf 128108608659625) (lf 3547567)) (node (lf 1384489) (lf 15369543813) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 14765670596) (lf 16980599003)) (node (node (lf 12416393353) (lf 16107044931) (lf 12416393353) (lf 12416393353)) (lf 9076653868811560468630) (lf 15504007331) (lf 3293455)) (node (lf 15235063971) (lf 140200686117023) (lf 16040960235) (lf 3490145)) (node (lf 8560081976655523119240) (lf 1044945627757707400) (lf 9372026984762365821102) (lf 1638407)))) (node (node (node (node (lf 1597603) (lf 11543969836) (lf 1597603) (lf 1597603)) (lf 59926672416805) (lf 7315529805) (lf 9445818463007429755056)) (node (node (lf 5436219409) (lf 13423263798) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 16846119067) (lf 140754468831452)) (node (node (lf 10478164998020239958028) (lf 16107044943) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 35738222026781) (lf 61029942616103) (lf 3195179)) (node (lf 125905692565667) (lf 141300197744825) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (lf 1062946280693858444) (lf 663631) (lf 1859763)) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 139103053652125) (lf 9445881521099197104318)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (lf 68723570745373) (lf 62129454243941) (lf 3522871)) (node (lf 88859811120685952352403462) (lf 1630403) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 941365585509941392) (lf 25233899624)) (node (node (lf 118208171548823) (lf 1638467) (lf 118208171548823) (lf 118208171548823)) (lf 11437512784544503578662) (lf 6241787937) (lf 3449251)) (node (lf 106113677910169) (lf 69823216672799) (lf 132506789388489) (lf 3211591)) (node (lf 57727649128485) (lf 127008023060679) (lf 69826438291503) (lf 10470088732))) (node (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (lf 62126769446957) (lf 1108003719927611542) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 17046683715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288604825) (lf 59930162520101) (lf 3277079)) (node (lf 12013887651) (lf 140200551866543) (lf 16040943843) (lf 3391845)) (node (lf 1400875) (lf 745551) (lf 62129856946225) (lf 1105999))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (lf 129204227498147) (lf 1695949) (lf 13577312604388730732592)) (node (node (lf 1302663) (lf 13892943916) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 6241869907) (lf 1711436586065690684)) (node (node (lf 102815008776339) (lf 15302459492) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3391773)) (node (lf 55528088969251) (lf 9371810785588751483038) (lf 1941613) (lf 3424615))) (node (node (node (lf 4630585349) (lf 1597592) (lf 4630585349) (lf 4630585349)) (lf 90673421238059478307602444) (lf 14027432133) (lf 1007667)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 17047347326) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 131407277777123) (lf 3326257)) (node (lf 774711505958748292) (lf 869299194036617376) (lf 110016382146554406048989228) (lf 3391859))) (node (node (node (lf 1122439) (lf 13087506460) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 1695943) (lf 974951)) (node (node (lf 1286291) (lf 12885450816) (lf 1286291) (lf 1286291)) (lf 12550824099) (lf 12913288357382577569822) (lf 141304358904001)) (node (lf 14966579351) (lf 35738356244511) (lf 7047274537) (lf 3326271)) (node (lf 127005875314855) (lf 13758963909) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 1155085) (lf 13423149096) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 14698602707) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 1695939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 7181475939) (lf 3227913)) (node (lf 725166411895472272) (lf 106115691405487) (lf 1080992019110461608) (lf 3244363)) (node (lf 92919941079177) (lf 128106595147973) (lf 140203907735787) (lf 12214255623)))) (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1794255) (lf 141303419347177)) (node (node (lf 1695919) (lf 131952938975276) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 14832853203) (lf 141304224768237)) (node (node (lf 981871590655615122) (lf 17047289982) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998078634) (lf 130307766132933) (lf 3227943)) (node (lf 2751766533) (lf 35738356260913) (lf 68726792478821) (lf 3309933))) (node (node (node (lf 1122437) (lf 1753240) (lf 1122437) (lf 1122437)) (lf 130303739125925) (lf 15906480325) (lf 2023651)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 8855301943827497287824) (lf 68725718491165) (lf 140204578824415)) (node (node (lf 4228112411) (lf 16913186940) (lf 4228112411) (lf 4228112411)) (lf 8389140541) (lf 9076870068535266394310) (lf 3473717)) (node (lf 1026915284316102788) (lf 9445602264933327044768) (lf 139104127639781) (lf 3424633))) (node (node (node (lf 1188959098322862084) (lf 14362574876) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449468967) (lf 7583965261) (lf 7986798647)) (node (node (lf 1286277) (lf 13893107776) (lf 1286277) (lf 1286277)) (lf 20670021682) (lf 1004422578034032798) (lf 141304291786944)) (node (lf 35736342749213) (lf 69823350956087) (lf 7584161833) (lf 3440961)) (node (lf 6715398561535624495238) (lf 13490495621) (lf 1957999) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 125355600674856) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 1810643) (lf 114248139091603012690067514)) (node (node (lf 10268893321) (lf 15302418532) (lf 10268893321) (lf 10268893321)) (lf 9076653869361651925142) (lf 15772459235) (lf 3211535)) (node (lf 11208532131) (lf 106115691372703) (lf 7449976939) (lf 3244383)) (node (lf 128104984289417) (lf 1044949476249747652) (lf 140203773485287) (lf 12885426183)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 2214731785) (lf 105565330604086) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 16846151899) (lf 140754468946156)) (node (node (lf 51129505521691) (lf 15302516836) (lf 51129505521691) (lf 51129505521691)) (lf 9224227823600260169882) (lf 1062975421309026468) (lf 3408169)) (node (lf 6778298373) (lf 11806208975238779502624) (lf 62129722662989) (lf 3342703))) (node (node (node (lf 13221601413) (lf 16912679036) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907620) (lf 15906480269) (lf 2056403)) (node (node (lf 1237139) (lf 12482895930) (lf 1237139) (lf 1237139)) (lf 417827) (lf 16980353229) (lf 9445881521099734106334)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 4094009373) (lf 9076870068535266164902) (lf 3408183)) (node (lf 56628540203047) (lf 680003) (lf 132507057823949) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 138548935098396) (lf 110511187370117) (lf 110511187370117)) (lf 12819243183) (lf 132505178579089) (lf 16577781975)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 778321) (lf 3227907)) (node (lf 4362346525) (lf 69823216705583) (lf 132506789404873) (lf 3178821)) (node (lf 26940786663461) (lf 8412634141899923931268) (lf 62129856897071) (lf 1245191))) (node (node (node (lf 139271) (lf 139649252048936) (lf 139271) (lf 139271)) (lf 26941055115281) (lf 1108007568553951430) (lf 16980598971)) (node (node (lf 828750302635278472) (lf 16107724912) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288719529) (lf 15772442787) (lf 3326223)) (node (lf 11476983971) (lf 105015911309487) (lf 15906726115) (lf 3514795)) (node (lf 8560118005452542083208) (lf 1044949476249747592) (lf 9372026984762097385646) (lf 1638535)))) (node (node (node (node (lf 873787397950718084) (lf 12215058486) (lf 873787397950718084) (lf 873787397950718084)) (lf 59927477755949) (lf 6241755205) (lf 1007735)) (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 10805813403) (lf 16107823216) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 108203214782563847118798918) (lf 3244331)) (node (lf 95119098552453) (lf 141300197744817) (lf 62129722466349) (lf 3457393))) (node (node (node (lf 73735) (lf 100066027552796) (lf 73735) (lf 73735)) (lf 1433647) (lf 647239) (lf 1728691)) (node (node (lf 12013723795) (lf 126456320278586) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 1135028616763637916) (lf 9445881518900173848766)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 7047274597) (lf 3359035)) (node (lf 100616656707747) (lf 1728707) (lf 132507057627309) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 102265856147496) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 1080978823360118928) (lf 2056315)) (node (node (lf 118209782161559) (lf 1638595) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578646) (lf 663585) (lf 3482023)) (node (lf 88521223381137) (lf 96111964126363120197550110) (lf 132506789388457) (lf 3227975)) (node (lf 10920688686960707141640) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 11543273516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672337) (lf 1108007568553853078) (lf 16846250171)) (node (node (lf 102815008792731) (lf 17047249022) (lf 102815008792731) (lf 102815008792731)) (lf 101717040758936) (lf 59930430971941) (lf 3326231)) (node (lf 15235113123) (lf 140200551866527) (lf 16846282987) (lf 3424613)) (node (lf 10994736874783114616866) (lf 876623) (lf 62129722499121) (lf 1695879))))) (node (node (node (node (node (lf 548869) (lf 15435874311) (lf 548869) (lf 548869)) (lf 129205167038635) (lf 1679555) (lf 141303419363565)) (node (node (lf 1433735) (lf 14362705964) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 6241869851) (lf 1711436586065559612)) (node (node (lf 120409073901723) (lf 15436677222) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124557991190806554) (lf 13134568224772871192612) (lf 3490077)) (node (lf 6778298403) (lf 9371810785588483047582) (lf 62129722712165) (lf 3457383))) (node (node (node (lf 2483134469) (lf 1638552) (lf 2483134469) (lf 2483134469)) (lf 97318390292645) (lf 14832771277) (lf 811059)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 132503030800529) (lf 8389369933) (lf 14093884494345342271550)) (node (node (lf 2214846491) (lf 15302574180) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 131407143526567) (lf 3375413)) (node (lf 1026915284316102818) (lf 1153027620231119024) (lf 132507057873125) (lf 3252619))) (node (node (node (lf 1237127) (lf 13423050780) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 1827023) (lf 974903)) (node (node (lf 10537345157) (lf 13087801408) (lf 10537345157) (lf 10537345157)) (lf 12550824083) (lf 140202699612375) (lf 141304224686273)) (node (lf 14966841503) (lf 69823350956091) (lf 7584161893) (lf 3350935)) (node (lf 100617059360931) (lf 125907840344261) (lf 9298240007368016167116) (lf 3506557))) (node (node (node (lf 9887797112474236461060) (lf 11274936360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 14430134419) (lf 8523833451)) (node (node (lf 7895918115861830975622) (lf 1753155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 135801968320663) (lf 6778806307) (lf 3326217)) (node (lf 1335331) (lf 106115691405471) (lf 1049465172316979368) (lf 3293515)) (node (lf 128104447402149) (lf 128106595147913) (lf 140203907735783) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 1925327) (lf 141303419347121)) (node (node (lf 927837191354318982) (lf 138550008840236) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 16846135515) (lf 139105067180253)) (node (node (lf 981886983952629915) (lf 1753167) (lf 981886983952629915) (lf 981886983952629915)) (lf 1126004372998078618) (lf 1062977070778040516) (lf 3309863)) (node (lf 6778331173) (lf 35738356162593) (lf 59930565189677) (lf 3211631))) (node (node (node (lf 11074084997) (lf 15302066276) (lf 11074084997) (lf 11074084997)) (lf 130304007577765) (lf 13758931085) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 16980353243) (lf 140204578824383)) (node (node (lf 4228112407) (lf 17047404670) (lf 4228112407) (lf 4228112407)) (lf 35738221912093) (lf 9076870068535266394278) (lf 3506485)) (node (lf 1368103) (lf 1153027619828400288) (lf 130307900350637) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 7583965201) (lf 17114783975)) (node (node (lf 85772108710020) (lf 14362869824) (lf 85772108710020) (lf 85772108710020)) (lf 20669939748) (lf 1144036915530023070) (lf 141304157569216)) (node (lf 4362346527) (lf 69823350956079) (lf 132506789404901) (lf 3473729)) (node (lf 8486285992611741450374) (lf 125907571875973) (lf 62129856929895) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 1728709) (lf 17114833147)) (node (node (lf 12416393367) (lf 15435874371) (lf 12416393367) (lf 12416393367)) (lf 9076626847213796245654) (lf 15369789603) (lf 3244303)) (node (lf 11476967587) (lf 140200686117047) (lf 7315742763) (lf 3318163)) (node (lf 6789194545579406164104) (lf 936859236700815496) (lf 140203773452463) (lf 12886007872)))) (node (node (node (node (lf 1335443) (lf 10470227996) (lf 1335443) (lf 1335443)) (lf 33538393350181) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (lf 106114751766697) (lf 14967070875) (lf 140754468946140)) (node (node (lf 10478164998020239958042) (lf 15435874383) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 4362575931) (lf 1062977070777794724) (lf 3457321)) (node (lf 95119098552483) (lf 1441187619047604256) (lf 62129722662957) (lf 3375473))) (node (node (node (lf 1351813) (lf 17046896766) (lf 1351813) (lf 1351813)) (lf 1062946280693907596) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 1269907) (lf 13893058618) (lf 1269907) (lf 1269907)) (lf 417811) (lf 14832738461) (lf 9445881521099734106302)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 9076870067985174806694) (lf 3424567)) (node (lf 88858040197222780681601030) (lf 811075) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 139648446742556) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 132505178546321) (lf 16577781943)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680295) (lf 761937) (lf 3252619)) (node (lf 4362346513) (lf 69823216705567) (lf 132506789404841) (lf 3195205)) (node (lf 57727112241189) (lf 1630279) (lf 69826572574767) (lf 1245319))) (node (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (lf 62125695672361) (lf 999917328870719638) (lf 17114816747)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 8634112179769926238370) (lf 3211543)) (node (lf 12013854883) (lf 105015911309471) (lf 16846266603) (lf 3539297)) (node (lf 8560118009301034123400) (lf 1044949476249731208) (lf 9372022478413690945710) (lf 647175)))) (node (node (node (node (lf 1089541) (lf 12483493946) (lf 1089541) (lf 1089541)) (lf 59927477723173) (lf 7315497029) (lf 974947)) (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 1810525) (lf 14093884496544902529118)) (node (node (lf 10537361549) (lf 16912449615) (lf 10537361549) (lf 10537361549)) (lf 4094124077) (lf 108203214782563847118798886) (lf 3457325)) (node (lf 125905692598437) (lf 141300197744801) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (lf 3288719403) (lf 778319) (lf 1126035161941164210)) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 12819095707) (lf 138554572243056) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 57731273498665) (lf 3522875)) (node (lf 127004935774371) (lf 1859779) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 1761491) (lf 8523849851)) (node (node (lf 100615985488019) (lf 647235) (lf 100615985488019) (lf 100615985488019)) (lf 11437512780695877238806) (lf 1585318752055590944) (lf 3514795)) (node (lf 106113677893785) (lf 96114251527134608856825886) (lf 128108474212521) (lf 3293511)) (node (lf 10920940892388331929636) (lf 8486430125394151096454) (lf 110621361578709332567638062) (lf 11275395112))) (node (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 9076798001593970114710) (lf 16846119099)) (node (node (lf 120407194837147) (lf 1638479) (lf 120407194837147) (lf 120407194837147)) (lf 105565532782744) (lf 59930162274341) (lf 3195163)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 16040943787) (lf 3457381)) (node (lf 10994736881380318601250) (lf 745539) (lf 13577312605488510992464) (lf 1753095))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 1794253) (lf 132507192107185)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 6376087579) (lf 14020088513050138345532)) (node (node (lf 120409073868947) (lf 16107765872) (lf 120409073868947) (lf 120409073868947)) (lf 138001528610971) (lf 13134568226422339960868) (lf 3522845)) (node (lf 3020234789) (lf 9371806279240076607646) (lf 68727060930667) (lf 3539303))) (node (node (node (lf 4630814725) (lf 1245263) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 15906513101) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 132504104607889) (lf 6241755165) (lf 141304358953151)) (node (node (lf 4228128799) (lf 15436791910) (lf 4228128799) (lf 4228128799)) (lf 4362575917) (lf 127008828350631) (lf 3391797)) (node (lf 1026913085091496068) (lf 1153027620231119008) (lf 139104396091627) (lf 3375481))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 1958095) (lf 8523800679)) (node (node (lf 1286297) (lf 13423345728) (lf 1286297) (lf 1286297)) (lf 837769598262853778) (lf 140202699612319) (lf 141304291885296)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 62129454227497) (lf 3375425)) (node (lf 127005875298467) (lf 112713432342661) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 95117487743109) (lf 13892911144) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622125) (lf 14698569875) (lf 8523833435)) (node (node (lf 7896026205551422750854) (lf 1753283) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7010591510958326464662) (lf 7181492323) (lf 3195149)) (node (lf 2617548835) (lf 140200686117051) (lf 1080992019110232232) (lf 3342667)) (node (lf 128104984289445) (lf 128107132035269) (lf 132507192058031) (lf 12482723847)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 1794243) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 14832853147) (lf 141304224653533)) (node (node (lf 981886983952621714) (lf 1753295) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126004372998013082) (lf 1062977070778040484) (lf 3326247)) (node (lf 3020201989) (lf 1441187619047702576) (lf 68726792478765) (lf 3285391))) (node (node (node (lf 1155205) (lf 15436284006) (lf 1155205) (lf 1155205)) (lf 130303739076749) (lf 15906611405) (lf 2023603)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 450611) (lf 14832853149) (lf 140204578693311)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 68723839311917) (lf 8781695141208057757862) (lf 3522869)) (node (lf 56628003282983) (lf 565315) (lf 139104127639725) (lf 3473785))) (node (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 11879702699) (lf 132505178579145) (lf 17114783959)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 169328817618980) (lf 778333) (lf 3162371)) (node (lf 35736342732817) (lf 69823350956063) (lf 128108608659657) (lf 3522881)) (node (lf 8486322024707295297670) (lf 15369609413) (lf 69826572574827) (lf 3441023))) (node (node (node (lf 918820095555379332) (lf 131952670539816) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 1810629) (lf 16980599019)) (node (node (lf 88520954929289) (lf 15436636262) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651826838) (lf 15772475619) (lf 3260687)) (node (lf 12013838499) (lf 140200686117039) (lf 7449960491) (lf 3440993)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 8855513644349823500462) (lf 1597575)))) (node (node (node (node (lf 1597587) (lf 11275534376) (lf 1597587) (lf 1597587)) (lf 26941055082509) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 14698569883) (lf 139105000063196)) (node (node (lf 85837127663781805736280076) (lf 15436734566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026797) (lf 1892455) (lf 3522857)) (node (lf 125905424130211) (lf 1441187618913386528) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 1613957) (lf 92369446043676) (lf 1613957) (lf 1613957)) (lf 1062944631225090188) (lf 1695823) (lf 1859795)) (node (node (lf 1466515) (lf 14362820666) (lf 1466515) (lf 1466515)) (lf 3959873587) (lf 16980353181) (lf 9445881521099733975230)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 1908841) (lf 3473719)) (node (lf 88859811084653856798556166) (lf 1614019) (lf 139104396091597) (lf 3195259))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 1080978823360118984) (lf 16577650871)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 761889) (lf 3350935)) (node (lf 106113677910173) (lf 69823216672815) (lf 128108608430249) (lf 3227973)) (node (lf 57727649128487) (lf 1468216364241534982) (lf 69826438324327) (lf 10469212167))) (node (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (lf 35737416605713) (lf 1108007568553951382) (lf 17114816731)) (node (node (lf 10404368998033204142098) (lf 16913031292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 1876069) (lf 3227927)) (node (lf 15235080355) (lf 140200551866551) (lf 15906726059) (lf 3375461)) (node (lf 8560118009301034107016) (lf 647245) (lf 1974385) (lf 1695751)))) (node (node (node (node (lf 872488965) (lf 12886147136) (lf 872488965) (lf 872488965)) (lf 90671650296583557193433100) (lf 7315628109) (lf 974899)) (node (node (lf 14026940557) (lf 14362787894) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 8389369947) (lf 14093884496544902529086)) (node (node (lf 14832345243) (lf 16913129596) (lf 14832345243) (lf 14832345243)) (lf 4094124061) (lf 108203214755541699262988326) (lf 3522861)) (node (lf 125905424130181) (lf 106115288670369) (lf 68726792429613) (lf 3539313))) (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (lf 3288719399) (lf 909391) (lf 2023543)) (node (node (lf 10537345171) (lf 138550948364346) (lf 10537345171) (lf 10537345171)) (lf 12282388643) (lf 8523604059) (lf 141304359002353)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 7584161895) (lf 3195197)) (node (lf 100617059377319) (lf 1613893) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 11274838056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 1794259) (lf 8389615723)) (node (node (lf 118209782145171) (lf 1695811) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503480342) (lf 1859683) (lf 3547567)) (node (lf 106113677893777) (lf 96114251522628260181950494) (lf 132506789159081) (lf 3342663)) (node (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 110621361574202983892762670) (lf 11543085063))) (node (node (node (lf 1433745) (lf 13423181868) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 1794139) (lf 2072701)) (node (node (lf 102814874558611) (lf 1695944) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 13134568226422340206660) (lf 3244315)) (node (lf 1351717) (lf 140200551833759) (lf 15772442795) (lf 3539301)) (node (lf 102816082665643) (lf 876611) (lf 13577312605488510992432) (lf 1753223))))))
set_option maxRecDepth 524288 in
private def p2467264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc319896a95f3036c5124af783760ba257ac3cf0a252bce18b838e95e306b428f4aef80da08e2555c63315551b66394872b0db21b6c3e0877d0d0e18842804aed863a2ba2575c205046d2ba6158899695cf13a42a88ab295cb036c1764ae389d2194c1ec854f0a612b8632581b105b12b7e13c85990cc60cfc341897f071d2b7601e803f05b92b6e28086210d052b6629e81b103b92b5631e831308be2b5256bc30b061219f456ac13b0215296e52d869308522972569c9d315a3254c16441ab857a0d8418641a5834a00340d54acf866a0b22566c0b51597123c0854ac982c20a8417c83aa86bf01ec1af87418dde1e3c3a04ac792ae1a0a562c0a701192b0e27483c90a9e1442560c3c910892afe0cf83d10a212af623184729577035c0464ab986960e3a55bc98715252ad622f84709567065c287429185220232558c5190d3d2a862d289f389d614324e9caa110861f644228815109627cc42785430a7620dc42680c913a527ce22e853710861f641ec8653144a0354557801b09e214c40de816b106e27cc2a4884c955f014c1e583f0955b17940e1852c92d725ac5554a2b8cda28aa555c3c308e12aa6153829301192a9e22a808c954b190432c4aa3814e09540464aa1902a196431f86430c8a213c425883b108a117406d83d908f12a7e158831505912a76270850095370a0c54cc44d0c052a5e1ef855707b52a5618684950d792a4e32e868295230ac41908a8f859e2a364c3868295171eb43e04a5b8d321a542d385b714b52a261ec8a250c6e14c2352c13f092a1332351c6a50c361a8a543c66906012a1630f86230d412a0e31086230a0625ce4b982c8950317a4148861694cb0a545324a7f8c920d4416d4a7d8c461a1253dc705011a29e607d837506191c160ff870494ef09740fa4a7587921432539c5d10bf929c63188696937f1b044df4a6f87b211f2536c76108011c161b9830a8dbb1b743824a6b8ca20baa534c37906f60232533c8cf0b62234a532c19503d9298e100831094c319cc33c894094070d8c5014a4782660c341888137148d297e1bb82ea844706fc1b982e683fb087c111856d03f929763378a5b8ce21052243c487090a13724e9c55d13a529665148a0e94af0c9c18a887694ab0dbc1b8808c94a707d40b581f694a30d841754a4f83760bb2526c1bf0119292e195883294930c9c195888c948f09640464a45832e07ca521c9d9072d290622e864f08f128ee3228a3a947f254c32c4a3d89d2143251dc65912a6284251cc5bf0a1d1c0e3df8702946f0e5c4ec82d0946b16c42874a33885610a43484a31838607ca517c5e9011928b633686909457179435a4a298efa196436d87ae944f19e41894a2587b2194c23c4a2392ee0e5a510c65d0b3e1a0a4e9c9f3032e274a50fc74f072d2876331868494370bac50cc6290619285e3ce87c2942b0f242884a1383760afc1764a11855e0b32507c4e10a76140a506c6c10cda282e1b686510d69282600d83b707720fc2503c2cd140b25cc2814433846208cc219806e94070d940464a01837e27de4fb836913ff18bc17749fd83760afc17349fb84a627e609b808c93ef0da417349f5851e06fc0fa49558db61caa383c44108860fca36fc6df0e0d1c763ce871c8ef325543bc49f38792279428849f1851e02324f7c79713db1efc3bc49eb83ee07d40b581a893d316e434949e7866e12a408c49e589da274a4f1c3d907e527863278476931b151432c897707291d3e3a7898d0cb1277e1ec85308dfb1bd43dc86fc93bb277414a829911a5277643c82a311151c260fd87190e11276e2df869293b31c9c3a447198f721c624ebc53b0cb1275629f865893a7030400d477b8f5a1dea457c8af0fd2006a4e8c8631206156c48349cf8e621c424e6c13f0215272e1a886a0939301ec20086eb0f721d824e3c4130975271617482ed028203924e1c97b05b5270625b8694937f19b4349477392fe0e5a3b8c7730ee126f622e847893771ef43cb49a193721e523e4c9a10f911e0e3d687828e731b7c39c406380c608e24dcc7cb0f9126de3c187ad0f9d26d6339863c93671eb43d549b189d2154429649af827602e407149ad897a1a724d5c45d08ed26a625b8696934f1f3c39ac7ad0e6926962c18692934706c428e49a18f961d1a397c6df0e5d267e22e8472933b05fc0fb496386da258a3d0c7a10c4d266e151815907552666325851d0c4a0b72379c06904711b5e03d86d70de5265e0c382c8932b01a40564993866a26460c882c8931f05cc0e7498d8dbe1eca4b1c2f906e20a8c046805712c5262e2da850e93130634164498792c21f024c2c2b10595260e11c823502da08424c0c39112ff1d243dec7bf0f7925f639887a688cf119c31e47818f961e024bdc7470e631f2c3984979872225de3d587ad0e951b5600386d38daa1b4a4bac50112e71cac4b8c79d0ef925be15782ca92db1b7c3a7496b895a12cc20a4969819e0b6a4b3c07d00fe0e024b2c00708021b4c3d2876292c707d40fb816b039d258636c872892bf198c341495d82020c424adc68312b319644abc7bd12ab1efc3d449538f521c9e3df872692a31ba43da8720929f15540e181f48823104400d494d8362147431282d8836706cc2e9851c929724044a4c3c908e1251e4a2892f0a7e24c24a2c5450a7624da4a1c279071d) (ReplayFast.packedGroup 6 0x6a3dbc8ef00351ed6421801a8f4b23ac00d47a391f6006a3cec86100351e6e43e801a8f0b236c00d476d91c6006a3a2c8e10035103e207801a87730ee400d43bb8776006a202c40500350ede1db801a877b0ef400d47438e8a1d0a391c7450e451c3e3a2870e8e031d1438046fb8e8a1bea372c7450dc910063b6840080f71db403d475d8eda1d72385c7a50e151bde3d286f68eb71e943ad466b8f7219aa3aac7b914d9001e3dc80068ea31ee43aa473f8f721cfa373c7b90dcd1ba63da86e88e2f1d4438b471f8ea21c7a313c7bf0c4d1d963ce879a8de31e743c2466b8f6e19aa313c7a30c4d10063b2840080f71bc403d46e98dd201ea376c6ed00f52dfe5cd8bb28f1f09fc3c74a4d85ee29325bacb7516fd29ee15e8a7a8ec310fc3b04a5b876e296a54ac67d15292b7e1978ade948f022452349e5877a2792544c6531511286e15e8a1a9803190c4ea4bff8c86275a0d9c64b0365266e17c899a97370a745cd4b5f8abe2d7a59ac45f16692bae2d78aea97fb14ec54e4a9787722a5a382c2bd0e09088e15e822294ff0adc53f49f585e627d20dcc03f037106d601f81b4836f00fc0db45dd887e17722edc43f0bb5177e21f85de898710f426143c1875e0f02025c03b00950f5e02083d681a300f406846ef86ee1bba551c4471545017e021805e80c3010c03044598882116222dc44108b5115e220845681cb011407240e7808a039a071c04501c5263e12b898e839b011c0e645ef888e17ba0e5c0470395073e02381ce899b111426643d3876e0f4a2f8c4470be117ce22385f289eb0ef427a44cb888a132a1efc3b907bd0f6e1dc83da8beb111c2fa43dd87720f725b2c25b16c92b3608f8acc8d4b111435249af808a26ba5fdc36d0d860eaa5fcc5d117ef138428e4bf588fa243a5f9c65307b214aa592c3d916490c3e187807a97371b0c5cd46ef8ca219e435e46d1856a0acc0c586d486b71a7c2ff826d0d3a17fc09882810dde0d6a003c6d1000d2fc602681ec97df15242a589308f9717f430185cf05022722101c20304651cf63a8873c8e771f2c39d49fb814e27ea5f6c6250a012fae06f82ea97d318941664be7852e02323d0c7cb0f410a3614f828d01192f96100830a97c719ec185499580b2265237fc20302f91b4e00386d30dfd1d8620085db0ec21ee43c64be193721e9a5efc4bd08e52f7632b80e105d52f6e31a86b697b3123424486b697af10bc218823497ab1a145e9c98705a12dee5bd86b7037e18d41744a8b916a2a2a5e8c54b15492f3e15e8bcd8cf608141854bcb8bc61ad25e4c65d154a255c3404bc7902e06344164bc586da0bba5e1c425085e18525e0c18d12612efe29d88ce977b16d428a4bb78cf615c42bb8bb70d692ece5d98b9a977705d431e4bb9866e0c8441e4bb78c5e0c2a5dac10b06192ece33c836705261b0c55480fb06120c3431782c316ca1ad25d8c6c30bca18425d7c4e90ca614d25d6c5eb0d6911ee0d885d10a4111d623a862d08f52eae32e86849753194c1ec847a8f1f09b4140874186ba1bbe3a0807a861f1e3c3774309861e18d41844ba78b061a025d2c29d02be2652585c64116152e8e0c6888697430abc5704b9f891a123c1864b9d8c8a227a4cac45513292e3e32e82af16d92dfe5bf8b8e97370d9c1d44b998aa6179430b4b978bc616a430a4b9585f20eb25c9c0d508ed293617582e901ae29325c8c1bf05d11ca632e8728971f185c30c842f0ae210525c6c53f1209122e245848908e52c063208b00971710a45c4c42507d526b62e589ac970f0dac1b4808c970b111c222889d10ce245c35c833d15c12e0e0c8818710d52e06157899696ff0edc1dc83ea96fb218c2a1890493e30a844f84b7b8ca21ae435b84470c6a15ec17481c30bdd0dfe1be837f01192de606d80f293c701744f14b7780ae02b235dc19110591ae635d86290d712dd622384410c2d2dce2cf859912612dc62a5865896df15642864b6d8e520b2a5b5c4e916a92a2e3f4808c8e531ca4545868496d3033c5b3c4bd08ed2d962be820e96c70654100823096c308040be4b5f854a2d7602d81f496b70ac419082ce96b3197435046cf8f6a1b3c00347578f4a1d5a5abc05d03e91eb630087ab8f561eb43cc46e38f4a1b8a5aac64d0bca14aa5a9c64d09e218f25a8c5b70d2128061798a00969f11e423d846309992d3614a83a4969710c40374b498cc62d1e2548684968b0cac46b47678ece10025a1c97b07212d060c6854703c12c26270853d15b22c242804b3f8b061a5a59ec2b1062a0b2a59dc2af05b92ce63168470966f0c7c1654b35895a126a4fcc2ed05d609744fc4b338cf606aa598c32114392cbe31b8534965b0cf41784b2b8c520ba2594c6230c4a1a1c593c77d0a012c9602e83f096470abc5674b21831a284258fc3211309255606784bd08f91c564aa8714963b057c5014b1b85360a2c0464a17850a25464a8807a8efb285c3be4b198e920e42375c6eb00f525ae336896b12152c5e270851a962b1d2c39a8ae0962701b411b46db8db61c52588c1c305d12c3e2a6850e961b037c1764b0b8c8a22a23b1c76308012c264f68712960f036c23c4b0581b60baa581c33d05d12c06321893a95ff18c42ae850e95fb036c17b82ea95f715442874a05940a2a7a077c0ef03d929762af861892d719b447d892314ba)) (q (ReplayFast.packedGroup 6 0x309e61388769a1b22d468685a70b6e340c6878c249a2f170c2d78c24962b09fc1a58b151571345605b863c9a270f4401a85149a23343461385af1a05343e33886949a1b1a4c34c866f1a0722d42568d0294b716c43498a5b0c621432214c4290a29342e0cc81a10821342627485309a0f033c25e8bb29a0b25ac6554d038966309251ac55b146934061a48cff829a0e423a6c7650e9933e612b8cf899fb33ec3ee8be585862f9267dc2c501fe0c3267cc173041d0a46152829094a30af45284cf787ae1d6c3b14cf5947e0b2a679c03707a533c605d80e699df19141a582db0c461a7a55dc2f5170e0ba417581c91575333e2c68cce99db195c06d89bc99d70afc16083b699d3062413a859516110ae615c82bb000d339e011804b07821d4437047738ee61a224ddca93137617fa672c1b103bd338e14e83a899c333542cf8cdf92e21f0c3414cdd8d0626ec2fe4cdb8b2206345474cd9930e0b2266bc987166133562cf8c5499a7097c0e54701860602c407bc301060615b407b87010ecd334606f84651449333e2718c54824b0d0c09283908f1b1c643c685da999b092c12181dc824b04941814ccb84861d82664c90712522b8c49b4cc784d60d341c74cc58aa6330e32a84f1038e14b2660c2b715c11e2e1a8869e8803168c200878a94d70db45354cbf82520c0a65ec5970d0132ee56e87e289cb10e421f85fc830713940c14cb989d2153c2874cb791021f7c43d89c8996b25dc1c74cb388c618f2537c65314dd32c615b82da995f13b42894cad923e006400780170fb930a6338866f1052003c6144cab8b621a42654c66f0ce230e261dcca31875329e61c85b711a532962dc85c31941328e2d885bd1943246c00c800f002e006a61dc931122616dc00c800f187532462dc8c90993f222c2d88886993b21442d8884c90c3218443c4c9b84ea09fc43c418383061402614c8290cde19c46144c998632325e0a983908043077401081de95e70d145794c9587660adc44a4c93887210fc3004c918b7e24c2647c3bb077a18f2646c9210d822322645c33d1889311e329854f188d32261358341071d321e64288d70d7e234a642c6c10d8a24fa641c5bf0d2d1e8621f843d0d390ece1d983b50f410d5633484c106a9320633483530baa1a7a538ca710a2531ee4338c7a98ff172c2964c65862a319263ec5930ec531ee0078019002e1e7263cc34518951f263e4839098ef1d943954c758ba2191c34e4c738b0a138c280435586aa1a825b7c3c516dd31c61e2854f0a1931be4d085fe98db19bc2d5869698d727641644c69875a0e9c1b58b1a9873232c61c4c678a6a245a632cb3d068a3182631c9d9071d308e0078c229747061c5d14a43967a0c545214c6193b20e42627cc4f08f1317e3a389b90d45317631182cc98b7061c51b4c59869a0d3c3764c5789c214f42804c5583121402629c89d0032003c00b87d898a314044f7c9ef0bfd313e07084cd08e5313612e81cc989719a46224c498a5614c412f85f0988f0f642748ae30a56097c2f881cb0ae205ac2874c458c8e174434f4c438c9606c429e84e10a3d30960078c24988316e434c4c3f897e13044e44b2f965e11f261ec883111616dc616c00f185930ee00b87a49873006400b800f0f7d218634a86710d32170c2d788cb185e00644304c27916a309a61bc7490e4e265a613cc2f184d30d622589c8986711d423b804908c6119400c83ba986312f41ea8474985f1a5434c866f0ce2170c0074c2d802e00643cd46fd816203dc37e80d0985718dc2394af384e22bca614c019002e1f52613c6950d3219bc33885c3184b006400b88ae9847006400b87b4984309d430142a980fa0aa260fc64905b1307632685eb0a55306e25481530229306609d80b901cd305e034823081e307c407881ee982b09bc2c389c8982717ac277858098230af41008195037605f431582ed05d2035c1b9808d00ae0a5c0f64c0d86c20bd460783a305162c6c06b8c0c981f0a5417c83a2981b0af417382eb0c52195418582010399302e1008be300312f361628bcd002d30262308470980f0abc47582cb180b1c9c3994c038cfa126a5d9c47508ee194c1ee4b9b89d618f2513c2bd06ee289a5bfc2c50586103a59ac1010cfa06aa54bc2b3056a1b52548c67d11c20c32536c2bd06ee291e33c830a94330a2c14d88fa931f18bc50c496390d6164443748fb9406023407d830891ef1a2434184a30956197c3b148e3891e19f447188f385860c42477c837031a2132475c2af05b5239e15782d891c719f420788e1058a0c42297c52f0c5614ca470c107081d236e0ff82010eda0232019c03300dd231611a82310b5216d400c800f034d225e4658205001e232c100820510c3005c3df484386de258a411c6c316fd202e3318a908fc3020c523401b9016006a3eec80f10c11f563ea88228fb31f9442147bf8fda1efa3dcc7ff0f711ede40387b68f6b1f643da47a590061e923d1c8130f451e763ee879c8f371f843cd47858fe61e1243ec67116691fe62218a96882b1fec20a47458ff21d121dcc04907711fbe023898e87bf110c1ef43db88860f6a1eec44307b91db63fd876c87af10ec1d883d6882b1fbc20a401980321052007c00f0829005e00b8414803723cc00d486191ee006a411c8230035210e44b801a8f7f231400d47b991ce) (ReplayFast.packedGroup 6 0x25562df89be908719dc3278cb28db3006436c47e9830e216236cc017001e10541638c8e8da7197c2c586828047008c40e468b835a07b2011c02312aa22ac17c8a8b116222444aa88ab0db222fc3698c3f0d161a3c01182f9066621dc14a805d0fd2066c0ca80c1115d1fa611981ed03ee155c3f7468b8c8a1b4c19988770db222fc4aa88ab187e1b1445e85450cb21ecc3d4872f13da1fa434584708fd322d4319845f1a2e1a5a345c3bf0db222fc4aa88ab187e1b1445e854500460be41998877052a13dc6b4817f0192030434588af0d2e160c2e184ff07a6017427081ed037a22ea345c8b50c6619c4337868b184a08e421684708da7008c4aa88ab0fd2191444882f30da620723f4c7e910390bbe17c82a1051e2e1c04680d705dd1fa64aa88ab00460be43f48a8b11211fa6011895511560be43f486590f661cbc3d387810db222fc27b82af059205fc0c88877052a344436086c5118222f4421851709c2174428e81ad03de07b402e8560908722ec421805d1161210e0fb855711611fa636c88bf004625544558111116a1fa429b853b0a8a22c445d88bd0d8a0a8c4218891103a0be402e8d9503ea1c940d681c10e62239c19e8ac913360232421c2a305e6070c32a894f16be01745c383ab05de04d40b146d38c7e190c32088bb116e23040e180db178903e636980f88db3008c4aa88ab066e12a46cb884305460a5445e88770b22064436c8b29159d210e6cb84a9066e210c45e85911a9e1a22421c02312aa22ac40e8d971086157c4584843976212a419b8d4f116a1fa434486850b06197446086c310861844564899b145d2a2e45a87e9116e036c458805d151603cc0b08b86976312a419b85551762353e3e089b31a9d365e25483370046255445585370a76151445888bb117a0a8c5d887c70e5e20746cac2a305f201740fb894f02fe30544484bb18d121a142c1865d176223026b3cb271441278e32689e29a9f19643218d668947128c6a74d93866e0b426c5c1910b3e2b3c31186828047207442d802311612aee32a8aba98e7178c5054a2b8cda358c3268a2b15520dbc55340238a92008c6394d6988e20efc5f4850298e719646b08d8b1175008e2a4818d1ad222fc3d9872f00460b4461fc3330ea7344443b40238a9206343d489ed0f661cbc011826d97d21402011c549031a35a445f895511561b1445e8593115a1f9c3d489ed18e61b0446086410f661c5c39787a7137222cc16686230c4a0acc15a85030d9e008c0f0828104da17e461f46cf8d9e1d4c1e04d69895235a26c8c957152535a619b8d690f661ea439787bd1b1f29f416449e38bda0dbc35a495591620ca44f1817f031a216c6c788bb0aae207402e8a3111220abc16585571b161c9c3d486590a8a255445e4a3185ee28c26c7c9e3031a216c194815317fe1ecc4b6872f07220cf440e88b7151625bc4484a8b85ee036c06089fd019222ba4f1c8b11b0e1c9c3d489e315162ffc45d4a8b8e4e1ea432c8d8b1039278e6c388b1103a151445e853b1176152442d853712ab363c39289b90e6222dc4f183d908aa33b45458891038225526c7c05d0fd203040648a09037a22dc06c8a889b1b0bdc06b80f29b17191445b8d6511213626329899e9b0f0ca41684d858e161bb26c1c243047e14726c0c6bf0c9a28aa6bfc61d0c4a15240c68d7d95a219624f1c8b713c620726bdc193152e0b2a6bcc2c90c4a140a6bbc1850da935d62a68a3c9ae706342834d6b82be35aa677c5e109de2fca4aac6530a5e14c42e585e50c6e23041a58cef12aa1a8a6b8c5e109de14b26b7c1e307dd35b657188b69ad7055c0464bdb89d22b8c6698bf2954f2e646b18aa6972b05745ca4aa386da19441d383a517b62a8a5b5c54d16d535a66b08d67917619643228891116e20744588d6587b233b26b1c5e50c9a1acc0a286b49ac3190c2a18658982b0abc164472185321842374c34706921b5c3748721182a127c2528d410ece0a1c6afc65f0b1e1a0a60ac6e90e421a14344865f0cc230544e485a1050d1df63be8a929abb0a0c60ac5971829356e24f84a50ea935660a180e29aaf0efc2384d558e621e0416e851f1aa7033c1ea847898df27b427f4b15988a174463745d783620d2c324865d055e0cac4738b1503a61ccc3e387d10e4e1a0c342869f16b226244cb841f0bae120420041d3855e25b4397873903a60e3a6a8c49f1a9f19843424d4d8d0a1a0c20f849f0ec5074e16c81d30591352e32e87330e6a1ef43e78d498d0a13445ac4d47871e0e5c680834702aa2722699c9ed1a65351613e8155072d337e5f682c8953b16440c68a9c97b704d409c8bda950706342838a8319bd350e2a3818d03b934fe2c38d3e9a8309bc60a89c91a7f197c34145d58baa173c4e44d3d85a21b4636882ca9a7700ac01a81f28d531aa413083829a7311dc176825d028a0e0a69bc5390c8e174458b4bf98a722fe269aca9306962602699c3bf09fd2f6e5ed82ea9a630cbc1c74d2f857e19540e382f09a5b11e423981431a5702cc0714c3f987e1a72694cc450c42146a693c4eb034d2d3e23a8479169e18ec0a28bdc98fb161463e4d2588ba11c2332c5d1188a1a8c3328c3e9a47033c23a4d2189de18f268fc6670d3930d62268c3498af063462b4d1d82a6137268dc5950bfd262615789889a3319c4687c4ad0d29))) (q (q (ReplayFast.packedGroup 6 0x391c7228831162a24bc4688b01131b09fc4c64b158cba311458a87cd04fe27b46d288ce9c8f21ac438886f10e621b4723885c9cab384c46845d7923224fc47885d711a51d36709827f0c061d344cd4e13919e224c7098a9c9613235449e827f1611175e49b85d71149394e0cc8e49046d308e5d887470e9226e44f68a9d126a19746224b299c8a308c594887104fe24f2594c32b0d121f1c39782c9055e2ca44504c2396120cac1c78c230e912c2643888a712662c2449c4e51858608041858311027a08bc009800d14c60a3460b88c495eb06642e08af491e70804009800d14c6048447984b5003139262d68e489337292c1c7422f8402004c0068a63058601b40348019140629a427988f30cf604f453d8385133609841178580982f0804009800d14c60b0c0ca8b63182e01b400c84f311e6266c727c13d01193936009800d14c619cc25b86971c97170c2d78018918b08d42dd88c49c93170400c4e4786561df2722ce451c8e24bc2a089309c8f14f42a389369c8b21ac437853910d9384e1578e1315c1390e08f847096270804009800d14c62f9460583090ce612d403680fb018e11c41df842b079e2c4c11a8195051a2c6c40f88331507218c54189070a8e240a541c82d150620c2720c3c3096a11c271fc693085e1a5271ec351183d38ee39387bd14fa0b2a4e3c409138d38e625684b318a5298e080867d16fe298a71bc54b0ef626cc280861d16e1291e1b38a469c6b0d8c18449ef8ba227ba719c6351b5138c630b84270c2138462ac8e109c5f25c45fe4e2d841623ca715c9610f8228823c8c5a70d3101ee03d879084130d8c104830a979719d45e54e29818e206a479c67b11e5389e2d2850e9c4b12d42578c528d0f198c5ad89870d0d388e33e810106192f8e2bb8be29c43169c3494b9388ca2e4a70fc59d1c3b12943444e1b8cba1b4c54986850b3a127c4e44e198316060436a49e38c9a14bc295863109e2282c4f181ca9c2f16cc2d28cac9c2b0bd41754b61858613c40ca8b609c271ce43bf4c7f835a31fa2d4c2050b5217842c04c038202300a708c6370a19383e4b58e0d895a1a4267bc3b119ed30460098c10952300445484e0b8cf219d433b8a8a9c13011c024852e9a83110c223852e86b71e841ad47cb85063502272c4e50f951ba61c586e8935b194c4d64a8386562a0a2eac43f0ba930d621c8c34929b192c4a64b3385e62cca67bc43d19ed345e33d8d169bbb18dc6ee48fb85e623ea06ec01101b92a762a08a9c8d9f0ebc3674a2b8d7e28aa627c657189d304617b8c1098170b0c60549f99b8227e261fc551187d2d261928b489c0f191432c4bdb8a9e2f6a60dc3311835080e2d68202952319f45484de9852e37a26f1c62f1bc50fbe2ae83ee9b7715746dd4da98d8636a2583c657160d2c3e2748b0e98e313a46384b6f8b662dba61ecca518791f8603e87e0961b195c5864cef8aa633ba6bac5b11ae932962d78ca4994716ac6514c9f9922327a609c675182530b63628c40983b13bc60e4c25910630b2545c8b5184910b633d8a8a806710b401947f980921fe21efc04907bd0f7602483dc840706641014daf9246003c6d74e0582e60732701c54104fe0772700c205062137fe052805e9bfb16bc3494dfb8842045a5a1cb4311cd37e62c186889bef261c3444df580fa015c073c0e701e536be4918019002e1e8a541c59115052a4608382c5002a002c2098a911b5e0c426f9c62b0a1d37c6339830d15961a5a6f7c1c30caa34226f6c5bf04712fc61508bf09bd70d8415e82e89bd3066c5f84de18cae0392599c5570caa070c1ec8b330a620a841478de09667070c2ab8b3313bd33de25f8cf6966718e431581c30aae2cca6f3c55d0a1927ce1e4855d13e529c61e8851314e213ac25684b3001d34262a88d089bcb16ac3494de38c760b8423e4de18c722f724e2cdc113890f6e02483da97bb2e1c5ee808c80c3028c03081f29bbf0af40df837305d13776238803701660ef26edc4b90d3137661748dd78c7611ca6eac1910b2a368a6e9c2a1009a07da6e8c00d005634ec01b81f70a22094427481ce9b9f13c40de852c9b9b1b4c6a64dcb85da05041744dc990660cac40f4dc78cba1a726e2c67906ee1ad26e1c595032225cc6d14dc1808a011c1764dbf83de00b40fa4db3833607da57bc2bf15ed0fbe02a83cd07dd36b6190831d1119039605c80e4966736b417481f500b62e1a47dc2bd06c20bac17481bf037636cc14a82a1011a23ec09d8b33041d26b61ec8bf3135a11ca6dec647069a176434f4dbb80aa067c0fb4db98b2226ea6dbc8cd04f222126dac8d104f222223bec5910efa36926d9cd6b074536c61ec83f09b5f09641074dad8086011c0fa4dab8aee083a6d4c36f1b4f17a435a4da58b22368e27085390a0136863238bf881bb0b045c380dd0119367e22384450d6536762b885f481bb03741754d9b80ba07da072c13b01c9366615f81c705d9365e01580f29b2b0afc1dc4d4f801600540d340a383de028c0f94d17882615f418880b902152f9e1298be69a230cdc19488d4996719745a34b0d85822c3261fc4e9033e065c1dc853098471c9c3de82c90c461a1a5e2c84918452ec619589ff84fe0e3a173c9ff05cd2b160998ac48a67194c2ab83d90a652a2e339867d195928be460832510a9266e12c825d02f9) (ReplayFast.packedGroup 6 0x29fc57081ad019e243c59789169cbb0d841d34bc99792245a72ac4431ca9396e4cf890e9caf190c58e4e55905233b448746c98d361b22729c271065e2ae2728c32b1525393632186451c99393e13b89c89c9b245c0e1889c983f0abc1a58c1e9c8f0f241f54e45819e2fd271bc657121d38be717872a963b14ec58e4e138dde22726efc6430a7619643d489ed03222ff26d2c6bd1b47193c4874ab9957225fc5494d9f8ab228526c8c7570781308e3e089b31ac1302e3268d9e965f194c5974bc98aa623fa5e0c2b71c7a2ec64be865896d3157c47f4b638c86256a58ac9b30cb12b1e0c6897318ad09a65638d60823b232c48b811d14c6220c2238445159a248c58a867304d2160c4d44b15910625dc4894acd86ce2a0e36086b884d314fc13449ef919627bc4898a63096e19cc4e289230a7e1a5c2c185bf110609a655281970ba2237c3fb843705861e9c3d789b90eca17fc2fe826504f609a4225866511fe0cf42ae830b02e607ba531c2f9105127be33988cb138a248c29f811d110637544f689cf8f522a924e2c6c11b3d266e0d68dea92ef14fc3218a291ba9047646586730586080414a8311023a2d8a4b1c197032a171a479c2610be523166e58ddf01191d865f7886e8e9b1eac2ff471393de368a2ebc9d912dd0b7e0c6892e85af0b7c30f82d689c71cac4b089710f822b6a21ac655038e34bc07682e88837189430e82d8860f2da4350422f802600345318201045e394c1618e4d060e13c458989630e2605f40bf8435083624cc2a484e317822502271c54914da273a20dc013001a298c100822f1ca60c1c5898963058610d4462874d09e21c4c0be817f046a160c5f7833d0a2e25dc478893111e61a6c32e86410cb2175c3d387b30f5226e438b89ed16b21a7c66684d51ae61204271841b0ec123ce5f7833d127e23cc53688d3114a0cac6054977802600345318201045e394c1838b1312c610d4462874d046a160c5f7833d12ee19045528bc90f4e26e42678b5892ef0c1c589822f12c6004c1618201001a298c729874d09e21c4c0be817f086a231411a858317de0cf4479899b14da271446788a1176225dc70349c5962a28ec449499b926a2c5446b48f3948e0d8451d88a8886b0b0c100830709e21c4c0be874d162608bc009800d14c6394c50c822d13f6094c479813d011a0a34055899b027a00540638acd138a304c00c8435077e0f0c541881e938b0bf41c28655138a117462783d91049266e009874d045e08041838a1904ca0cf458989631c9a00345318e53126623542a48c2314da250455287b312da031c4cd4c239c9a0804009822f060e2c4c4b1800d14c6394c4998549058613c4389817d02fe273e51d88a68e271d3419e8307162608bc4b18e4d0026003453182011ca606b40b581c7046208dc1328a1913f6160c479813d051a1c4c49988a7127a19146a189cf11cd1c4e38988cf12622284195854b181719147038be783a61eca389c549031a077438887130db61cc44f687af0a02189430e82d916e222925b0c32b112508be009800d14c601b41178c0a962706f45b049638026003453182011ca6393416188711626258c07d830913f623ca589c2c31c9a21c4009800d14c60804729886b046223140bf886f0a8a2c4c4398bc1954a1ecc3d4872f13da2fa426a4b2986562632589ca4714da217442c832b15a3381c1578ad092c721ac1328a19051a21744378963065615144c688730cf229b41858859067a32d4703498d9b222a92183c3070e9b2f94009800d14c6302c25a863315562c4a26ac2350462160c0bf8500860f08bc726874d09aa004c0068a630402394c1618307046a08c4462858302fe263452386c6860f13540098201045e39344fd8a1911e60c1c72886cc8e9b08bc0098b63052e27ec1298e4f11e5135611780131cb21354479813d0e9a2f9c5b1474d845e396426a88f3060e3944009800d14c608047298e450e9a05fc118826514322c2419e8b2910e221b442e832b0c861d3e3a7838e96530cf40c68b2912652c265e0886e8e9b08bc72c84d511e60c1c728813d0026003453182011ca60cf43a68583046a099450c8b0910de24f44698937065632d46b04b09802600345318201045e394c2c1823514320cf4584893310d62ca64678b29125d305e4bb89fe9613004c0068a63040208bc72984d511e60c1c7288583046a04f4129808d015608dc0b88e45067a164443889391ac213843d387a90e6227b45d08503114e0efc53685f30b02006425a84348e9b39644c68b1b0e99263619e898d06ee3914584886b10de21b442c8da30ef2381a584cb09182e39544694c179c8a305c5948a3b1149305e51d88a2965335843d9896d17612c265848870931b39147238b01131a24f449989391452368a4c6cb01131a24c449b8b1d8cb21de45fe498d931a24bc4688b15976238dc3a5498d962a308c46b474d86c20eb406382fa8baf19643d489ed0f7a1a04310865d0a0224d226ac013001a298c100822f1ca627ec60b8235046223142c1817f163a052419e85d714d20ddc0ad88171062135449788d1114619144c644d590663914709874d09aa2ca22ebce471c8a04dc0a4833d1b4a056c04683731612395c2eb8b1511a2228c1958d349caf24fc72b89409cb319cc4e04da59c8e20cc6d2893f1caf235c611893a9b4b)) (q (ReplayFast.packedGroup 6 0x57460743ef8f4e1cc4014889d055e06b4221844505ba033c23a890e8423043c48f82b7170a0b62014c0291052243c221844501b6378c70a40298e0e02041798b69122e14fc57b87a913da110c045840d088237ac174821105821db401483ef122500a6040870709c2375444182950336135401481ec96d30204221844703860ba431c8534821f043c742892296c7020472686430c8a245c487889d01b62cba087c7070cfe17dc34d86c7021d298e040844308821574723410f821e232c0408a63121e1974383810f1196020472a889d055e2da4329891715161e9c3d989b90e5e311419e82cb066a2d8c1d24b69888611144cf4b63852a220a433c0810aa235042218441079235bc561410f8656043a040c08110cd2bfe39d896d0f7a0c0c1c781250d0a12143e549bb8a8a381a2eac2790b3226ea1f7c3ef11fd043e04088670baa245c087889d0557070c6a0855711fd043e383810f116a198c15589130b221a0c46fc7c70ddf1cbc4b742ab8baa245c04088670886111c2a884e91a8239c429581ad0386193444e892306960aac5a145d58dde244c2ea810f116a198c383808110ce111422386430a7e256c32c85830b321e9c3d987a911061cec4b687bd033a1a1446f833d067e227432886bd15fe23fa46fc10f116a0ac43318707024a237c3fb843706060e3c2428d5c8ddf043c45a86630e0e164429c8b628bab043c45a870712460d1463c85d50f91043e3778923021e2b361a58b68951714fc552410f8dde248c32e87070102219c54587c9188a245c087889d0c9234d45a18591035a2b34489410f8e0e02044338443038619546848d41122614dc0874a8b8dde1756155889d12461974383808110ce2a2c2c885d512262eac3dd89b9188a245c0e18acd8aa23502545c65d0e0e02044338e510f7626e462289170386350429b898c8bab248c38388df0fee10dc2cb814d02aa134424f8d5d0baa317c1c742ab9246192432e8d4b11ce06b415587a70f5226e43de8d488ddf111422386ef113a191422384450dde2274566896f0e4a1c9c39887a915152b366d2889c9517239c0d682aa8ff7165c70e42ab8e0e196429b853f1cdd020672a889d0c8a020454588b48103395444e82af0e0e19145b887a70e621fec5e087071caa22743228b710f4e1cc404081d108861114186898f0c7639e448b81b105551fee72a889d055e1c1c3228b710f4e1cc422184450ff52a2e3838acd16e2236e3d9872f163d04362cb84ab0d11020620580891cc210342058403021a2a2c709870716e21e9c3988081113a0abc46d8bc1867a39d246dc40d0816100c0868a8b1782236c4414bc1959a1c1c2cc8bc091b720a4040889d055e10342058403021a2a2c709870716e21e9c39880ff1d06384c221844517ca1fee319862918ce0aae72282dc810310342058403021a2a2c07f8445088e1bbc491808106c2396a040ce13159a1c1c5b887a90f7a07442fb87fb0116022404088cb055639442c185910b32244c4418e6b11b5396e206840b080604345458447088a1bbc5668707105219fc2fb815d05ea1b1c1d34e13888a111c32086451c26248a087c59113190436414840b01120bfc08680bf021d302e19e8be497831c1c566854b088a111c0c38335131a248c377889d0c8a2c8c4a98b70975f16643414b2f888611142238b2e970b1114223833d06a22a0c4914acd9caa22743228e811196247c383854b0886102c044840d088a100c22382af170a2a2c566867312462a943d3873117822ebc4418c83121e396c4148e5f08ea18bc19e80d5061a12dc0854baf923e2f0474088cb1caa2274383854b088e1114206840b08062e145458acd12462a943d98717088609d40c381dd035a06c448b8baf121d2f0648987071caa22743228e811196247c2238445081a102c2018b8515162b34491854b154a1e9c3c08c0b1782245a605c1b117f12f066c4890e970b395444e82af0c8a1c1c2a58b851782248a5c2ce55113a0abc74088cb123e0744360866d1816245c5c289bf0e66160c39389ed18ae2bb44898955110537861748de105cd3a3e17a815d07453a067408b689d1b110c223817b02e614d2745cd8503713a2622284470cda194435e4e878f4e1962742c90f0c9e396a741c0c50ed93a06383854b0c8a19643d38731055e3a04491834b1ce93a0674089130e0e152c32286590f4e1cc46d282af0c8a110c2238ba105b2245c0d684e90c9a14d2740c7070a9639fe32286591cfb1ecc590c72f164139ee23083ba9cf3110c04584470c720b0c0e585349cef05cc0e54e5b8886111472d4e759cbe243a739c0d305d939c63218e4d1cdf350448b491b830e0b42383c91b1052110c22288ff121e1c1c0758474960b195c5824e6d867e326264bc329192d39ae0d081990ed9236e119823900d6236a734c6230595399e71d87a8985730ac29a4da5888a100c223833d067e382c6d24e6582aa1b5a730c0b502152f260d882d696d3395444e491b92362f245b4886698cf18a43188443088e06b40d88c669c7b0adc71e4bc99792395444e85370c8a19643d387311cc2243a731c443088a11d2730c645088611141578d2305b92f2648d8e55179222726c4c443088a36225e4c1b11791397e2218445088e2b8416c82db122e06b40678b2e978319643d387310886111422383511782) (q (ReplayFast.packedGroup 6 0x33c61848fb85e623ec0238dea9c8b16ac2894e418c86249a704c3330d2a1a4c43a85af1c711aae31c81c30a6236fc6ca43c78386117466883d90aae14cc5ef84730a62307426286ab0c7213c464783c7001d2a9e2a884e9157e37fc31e437d8aaa17947048b9d1256070c33686bf1b0214bc6b1837d07b60a445534e139c26241a4efc45d114e224441d840d10ea19b434b85c30b5e277c6294e3786ee0af41784e138a8a240a6ffc1c31b2a34221c5c1170715300e6a5851093bf1314601408b8116277a6f1c45d1c8136c62598da5895a36ba6cac2c11b2933c633a8cf09b470c7c4294d89801e005c00c87b895a723bc5694d6f8a92240a6b5c00f034535765ce8d351251356600c87b69a970f441e78d49882a350600b8019076d34d636185e5141533ce00b8019001e1eda678c5eb141532b61e484e90a9e35d453a8929194611742568948994f1b044e04c9f8ef2140a63cc4b7190531ae276863c93c71b0c1ec85e50aa6278a52fc2bd14bd138e27182c898d30f6c4938b6b1251319e2f285530c1d317e19e8d80986714dc5aa8bee982319e46084c2f8792153c1ec83f107d6032c6ff4c1980321e12530c32b062a23fc45f8a6118230af431e4b6d893a2db2547c61b0c3e153c2748ac314ea05fc2c18a8e981b234c2d38ca697eb152c4834bdf808a012423c4bdd86fe1adc35a84c90bd20232551caa314152f36022804705cd2f064b589c0965f2cbc4814ba389d206742884b8782d6072a5c2c61b0c3e336a5b4c5e50a592d8e2598c3896c3033c4de4b4f97062e8c42b4b478c6e11a42894b4587b22f7a599cd5908e52cbe13f818d0805262e0ce84e913152c6e30d8b46918b11744a440298052231257ec029166527c601489f0959b00a47254ac580523922117c029045d2aee0148ac494e300a453842ef80520bba36cc0290db123ee01488fa81bb00a406e4aa980522f72553c029154d2a6e0148b4e951700a46b54a2b805228aa52dc02914b52a0e0148aba852300a41484a7b805231a2007c029001d005e014801694d300a46174a6380522f3252ac029163529360148c10949300a46194a198052286200cc0290031281e0148c0c940700a45c349fb805227ea1bfc02906fd27e60148a6893df00a452a48238052208a4e2c02914990a36014828c92eb00a44fc494380522aa2491c02914f5247e0148a02811b00a4046491789d216d453a491392ea0b22487c939065623421e3c055078e36c247fcb61114d232e4478335128122d603680350461114652488d5066a21e2027c04f078e11441fa489d9a22214c195883e91072d144a0486780522e7c00b800f082a323a424c4b7022e081441c40618aa20182414c03708e11fde2388a3319e501862748c3f157e01823b6c0a5015607d23a8cb3f09fd1ca612d85f08e0f02dc16187d88927124c31e44478c3a187c223847089ab1ca4164447d89de19ec2d44447877e281a222c463180510de30e84368887151c28044378b2a151c62a442d993e22342da893c881b229c25b883a8807187c1f7cc6b072d0e2e42984b5095e32b208bc4b7095a12cc5e2410f857a0bb2045c4f10c6e0f64512899f189e01142448ddc805300a45b1882880531c1c0148443088a243c4cf8d890c9e245c545892280c70cfc1c740298e0e00a446587b312da043c48f8445088e0fbc19e8403011622d41c5849d096e21241948153072e099413c888300c61a3c35c8acd1245018e087891f1196054c19486df0e5e1c1c2fb8445088e1a4c3658e890d7a22744c78c1501ea05fc0318116871723fc206802911960fbc201810f123e0e2c34b440d8e0e14fc2a2891710ce244a1c5c58311fe0fbc01488cb0e0e1ebc3b287a913da1ecc3978a9b071617fc301824d089610345318912881b160c4658403067a1c1c087891f0bee1fdc21b8445088e1a543658e890d7a22743268349122e1bac58e84e10ea2064c1e084fe8717232c201833d021e247c38385f707161a543658e8912de2272205c70b18b1100e087891f0cda19cc491834511690fbe414802911961ecc4b68c97018e21221c3c657057a2bf2155c6ef0f6508463ad83d683d70c9c4a1411d82aa0a0c1cb408b8052232c044c7b301031cbc59e4029821e247c01489230cda368c4e2402980520cf43d389b901021c1c04580890d36047445a838718960aac48b411d8052243c19e87a70e62110c2228361113a348c47540e7866625ba014c829023a248c0148e3701cd0476087891f088a111c54140e7913a00a43d389b90e62043c48f870701ce22d45c2821114fe312c0d680cf122e2cbc48740e781020be4314862f0712043c48f87070816022c044840d06160c341f78cf9041e0054085815d023a0e8c6a0865303d6039a1f7c08108160224607815d021602e4731890e8053043c2218445080600a41f784d5116a10b4414876d08fa0c3431d8bf488fb043c201842d0816022423e830b05860b14741810a88fb243c087891f0712020438384430816022c044840d088a11f45978465122e042c4f7815d181e083a3b6c081021e247c201842d07121c1c205808b011210343b68c190172042c0ae8c0f16d20c2c1078e8d02392da622184451bad1db60878403085a110c0448445061a18ec2398cf089ab20a4014889d0f661cbc4b78081063e0c7442488830883) (ReplayFast.packedGroup 6 0x392c06980d71d020bbc31c863516da1ee40b08bf10d561fe46ae8925006214dc2e5859116ee112466e461d82ea21a44158ea9119a278c415817510d20bdc754863f0c3a3a9c5e6892901ae3a0402b8e8286fb19141be8a8f8c7e3aa45ce881b02ea21645478898957b3a9435b4a8f87b201742ab8b25183a0fcc2118c53098a2af21becea9078e2d541e3863f06fa036c54782f70386318658682ed18a30afc5c2cced01920ee25b6c6391cc237fa547c37d14c30f1c0ba845d15f2218a1bec3c70cfe05d475488cd10d20df4494861d13c70cf41bb88b712020c540e182f700ba155c51881f502fe09946318a9e8c3b05d443481c305ee3aa430e863f1d4e2f341748af701a6035c31c87b91d021fe47308de90b9624946db88850a8a16540c88c50878f3aa40ba8817105618fc1e388248d5f12cc551417582ea1abc0e88ea90c8a278c5b68b9d114e318454788a1170a2982547cc610c8a2a3c44c4c618d5e3aa43228321066e0cd4448883b10ea0d9c1178ea1018a1f625b6c9e30d5e3aa431f836d05ea2f346308ea90d5e0db44f182f5179a18fc5b686350cea19dc70a82e91b12034c0e380c908092db60ba892b0c362db430f86af1d52357466d8cc512492db64f186af02ea3aa41b682f5179a2db431f8c6181b638544fb80db19da365c6ca4b6d9256392c19b8335109622140ae8a0693c705d435781d11d521914415881b10662db4630882d170a20944f1883098c32a3c4124b6d86da0c8419b8335103a205440c822f1d422b4e06587d494c322944f1889882eb1abc75486450c3a187c5308b6d15a631840ba88a10a920634164872b12e214042c189be82eb3aa40e8864502ea2262630cea90d5e1b04336863f06da036c17a8a0b1c2a0b9c31d8529160d2db675486af0d8219b43228ad316aa031c704883a96ab0db417a8bcd1c992b4e5308ea90d5e1b0433686450c7e206c1b68cf11cbe38fc551c00f00323a32530cea90d5e1b043368b9d10560db417a8bcd1545277e53088fe8d5f2d5475486450c36187c35789df119e063456988d516da0b244b087c10d0a12a462fc0c7107d2db6449889d1c9211441bb822f1d4203143df4ad393be191444988cd16aa3aa4336845d19da032406083b91b2a2d4a530ca6106562db24efcc690d5e2d540e886450c3e277c5978c5f1142229c0c682c912c21f0458d80c715a5317e0e8861f1aca031c569861f120624240c68cd916352cbe063889c93bf31a43578b5503a23aa4322861f13be2cbc450818d018e0b24569840312c2054c13f874b0722317c4524b2f83a2187c6b28cfd15a6054c5978ea90c3e240c483818d1b020b2419e8c6099fb044467e49df8cfe31a4754864506520c9c18a89df16aa0ca46b28cfd818e2112634c6af16aa24940c6861f18d224ac19582c912c21f0458d884298d30634754861f185e0b244b0874b018e212c0a98403072209fc19e8d81125130be1948843818e212a0bac4e907b22f6c2a78ae3183a05d40b58843197216f400c404f81b60f6457c8cd10a9e2b8c5d48c1d08c6011c0e481c709920eec046804f001d2e2601f8e8a96db392444e845106ee031467e43e18d7e0f82357cb551d52191431f8b6d119a1abc4494b6d971213a45aa8ea90c8a190431f8c2f0c8a18fc75486af18d2229c5b6889898d3191431f8ea90d5e19b4063883b18d222942f286bf0b623a4a634c64504fe100c44c817f15851abe22e80c909d2036c67684771b2a18f43578d2f1d3530be22e8a6106560ca419383150c7a277c06382bd1ca92e2675486450c86190431f8b89185e31a46568a8f125530be6178b54998b2a3c4804c2f84fe2404561817f018e100c4254b8994c20cac19483271256212c63c888496ab30bc322881b10563aa431f845d1cc620c4755882501be179422e8bdf07b233bc6628553133e1f545aa84c50796003c5c48ddc9d573aac4154e639056117440f882d0a9207445e385f704fe398c2018815096e111a617c81f09d220ac7548c2f106217942a68bf3104930be13f8825105607446178ac3102a05fc2014eab944a20924fbc2f51d3207244fb4ea98c8224b441a8b0b1a77117457c890a9a130bdc0e18d3b1a1236541764ea785ee070c1734b9988aa2e62177c1c305dd397e33b8e5e975b19d45d64ea589920232751c1c305de07d2593cb270d053a8633c8cfa9d3f0f4474ec1a10a253a6e06083b89d3305840ac808c9d2f036c52847218aaa1c8274ac677098a1aca749c4e90a9a35d45f9860f0c2228cc748c0ab08b128e60ce8a389d1b005c3ea4e89868e09bc1c74e85801e005c00c87a4982708146094e838522253a740c1c305ee39d4046863918cf17b43fc4995853e056c4ca4b6b8c1e02ac30843e196d616c46ba83db07c2319a73cc1c70a6139d66e0837f138929160dd8a4496db186c30f845d16da2522738cb9b1a9539be02c808c9cd7132c35e4e63902e20cc6e48831170a20b2201c32902a6100a69dc2f7038634ea730c551157d27ee0288d9713f600d40f64b2d8b9614a459686a2999715ac6654e5f898a1ada3fcc5350ff214b272dc5550bca14ba724ce4906420cac4554e499c922352723ce471cab0ca418a883c9c9b1b043368aa29c9724ac19088b694c318c4319866d0cf2298446a83211155392618a88be9c8f22ac18f883e9863))))) (q (q (q (ReplayFast.packedGroup 6 0xe0a489c6230c42244a3e4c4eb0b011b465b38c748c3f11541f9452781b62a6a21ac4ad16c5056e21a815b11a223346b288c689a30ca465987c705d725b439782ea886b056c268886d0a4e21c44f180c70192030441b879d02a612a415f84351c760cf458c452789a2056c4368655018e032406088370f3a054c15f84f118ca216c4da845d10d113460ad852709a21b4432c85370a92152c06380c913a6054c69c8cfd0c3d1b4636880c71899134615e84d10cb214dc2a4854b018e274c30fc153018e227430f87c918462404492891712511f2606080c90cae036c4de845d077211dc25e8cc3086a2cb419e87c88c3f24e430f8a8e89a30af43d987a90da225b439787bd018e032406088531bfe1ed41958bab086a0cf42688d988a4f056c5ef8e090a4e2f7c3d9896d0e5e2cf445987e7115a031c175884a8a4f2f7c0ad85271c13249c32c89010a92152c65689248a4f2f7c0ad87b3018e149c4254dff900a23b448a82eb109d2f7e0ad865701b6031c06480c1137a117467e83b908ee12f46ff8e091c32274c7238bdf0e8e1d244dc87271cc32a141654e198f6631344b68bde9c130cf41a28435117537fe4da84f109da213c49785270a921ecc32c4c4d8f661cbc59e883c9847361c6ff8884951f1f1c65946d18f521ef43d9872f12da0ca436845278e5e25b40a9832907220cf430f8527121a1ff447282ea8a4f195415e80db05e226f422e85271369187e397896d100a23b448a82ea8a0735fc28142eb865234f41754373856a0b2a175ccc70eba0e44547839682b7187c466861f10ba0dcc28b865701b62a6c1ee815b1ac21ecc39780c71ab9056e06d865710ba1fb428b82bd021e31341758015001a07141ba808d18c203cc0ad883f1c12358446a889d0f5212a471d461f8c3e0dcc06380c91846212c0a98d3998ca22da611c65701b6117467e8d3905d5187e06383730a2e187c70c8cd910d2308c6c34e19857a195c06d845d021e0bac626847702ee0dd42668c0b8cfa18f230fc0c10192031c1b98e090ce621a44258cd90f72150c0a986590c3e1ecc442896d18160e42704c673057a195c06d845d021e3704647817713693356270853d19a937fe3e3896d15e5361e4958cb310952986193891a86e70dcc42e8d610f661ea439787bd01da031c06480c1107e1efc6ae8a6111aa22746594d5d9156391c4c24a6194c22332457c41d0d9d0dce1b980ed115e216c63280c702a620da457cd610f661ea44b6872f0f7a031c06480c1167a391c457883d0046357416886d1117205fc45b84ed18a216fc2878657137a0f8c4584c2f831a2a7a530c673057a195c22e863d08ee05ec6c34373857a145c530886510be1f6c07680c70192030441b879d02a60ca400988690cae26f422e83dd185e26d443884a91c760dcc3d482f117fe19640b5886b0a6e2852617c4ed02ee21ac1788bff067a25e2530cd610f661ea44b6872f0f7a03b40638c2f113a331c53086d105960b4442087d7108e0acc15a818b000e35143754c2f8a2e35843d9872f018e25b43d389b91bfe30bc16582d10c460ad43d0884b02a60e441cb827d0ffa239470c4dff8ce60af432b8dff05a2061c704815307220cf46904e199c323162704c67311de20e422e85bf1736045c34b4dff864e0ca441c80c9018211743da84770402361e35283108da3054c1c8839704fa32cc48e88f5101a361c3688c589b331ecc4b687a713722d641c8815310a5357643b8a571235356613e86ec9a4319cc5aac2bd16a90dce1948153067a0dd41b98391011a1d1c3a4808f13721c0c393811905960b440128623150a2a5c6de84c10dd933f631d8b079b2a2c1a678c32715e5336e0ca81ed05120a5c0464cd98652212a662c1bf03d913462688390851b16d41468238989b0af40878c4d05d532fe15e830b05d231a612b8e0498c71a5c34a85b10d952fc62a1832704e22bb45cb818715e607740a68155035e0d7a5aacbf116a931860218e6e98b716c42ac850e98a316fc6574bf185e205cc1854bdf82a6391c1c84b9d865220e25cbc32704e20e3a5aac2f10616095c0e64af384e20e5a547c27d18b11d760a5814f0dd91c363ae870c94c30d3c67f4a4f8d2a1a5c2dc86ca948719546cc49e3865621c24efc6730d251c0605f80c50fb918fe05f80c50f71187e1388c5a8c3b061c54f89d915e5186e65f8700888f19bc690437d89e239e20bac1751c82190c32288a3105e036c580863f06fa0db470a82c118a10df60ba8e410c861914451882f0c7e0df4201c2f701b633b406080c91b2a293c3db437d82ea190c436837d125e0b7c468861b126e19144178b010c82187c31f84031272277c16489610f822c6c1e3440382ea3904580863f0c8620bc32288a301b6117423b84c519da0f745ef85490cda031c35f8447109e2f74259840308aa09941388889172e03040648d5886fb05d432188d102ea190c30d893710da1914451882f1c8218fc22e8ced06fa03245ef83dd04e20f242ac888913ca16d4286461b82ea190c436882f04fe0df416f8403078f031c427437d8c8619140ba88a3105e2c04720863f08ba03245ef89e5018e304442788bb02a6290a0bac645151e0df40e181750c7e0f1c06d82f718c10df6530817586fa05d4754861b0c7e20ac495886905ee070c30e836d1bd63a9c57b8bcd05d2) (ReplayFast.packedGroup 6 0x231c3d48a250cb2234429b853f0a76233c53384ed15650e162d7820515d608cc14b806e804b00940428385113e0d2c495898110850e1604280250572183459783848c1b11743f288a711fe2264063883b0952054c65989810f8e1f043e2834f069a25b439789b30ee20e5c32c85370c1a22841e480c90182279470485108c1b054c44d88950fc603e45ff8099114613743298b44870b316c063860a804b031c1c2802506963a44305c2ab13a50e1615c808506520c9c06388391c8e19cc52784ad0966212408b85af13be1b2c14c8233046a06540cd8b4b0f6a01fc03e838514c5130625b8a9a82e713b450a4025810a3a4c15c80c71076226402e80c9004a0cf415d867301821c1c3ec830b02e6082c0b68e390d2a1a5c365860d0c1607c207cc6ed1af60b42012cc970e8e1d244dc8727059600942678a84804b325c3a4872705960ad4159815318ca0b443818747137222543f18e61097e130408c8115004a03e2749c3151d2619cc4484e938cfe0ca4193840d149e21d2748c5d7192d3a36393896e946b13b451a4b178a762c5a745c17f18293a0621f843d0d4539e60cd81f09c13067c7044e6f833606543ec4df3833a37ca732c153065a0e42704c1970fb1381619389969bff38146b04b8f91aa031c5c784a9107d2e3e063889d171d284e0608a12860f1cc44dc830711d5301e2798c3685730ae404280c7180e20fc46a84a9066e2eac3e088cd136637fa603c2b9180e2332683ce09119d1a8668386a09cc7194c4684c0788ba031c04282b910ba224c60383511156030406487bf1c3225bc39387a91ac223443298d38980f0214449845d018203243df8e1912de301c39280cf0e62231c5128ba111a1386641f83331c8e21e433982c3149e0804256813c9c130f244634e0592fa2e826ffc85d1ac219644688549118e233c5ed8ac302d62b8a6ebc8f50cba0eca6ccc6730c76117c230813d1092081434b85c3178904f6185813d0621361e6128c6d110d34e62788c37858626d25e6c15306620e424c0c153095226025cbca2507b22e5a5a1c60f13c73a4430844d1895a352a15cc08509a20ae4434889f186e24aa15cc4d110d213444f1834b0572031c425832903a61ecc70449e3810a227a2d4cd391685134604285a909a221644f18871018e25bc41b89610f8232ca268cbcd09a1356e2a48658986f0d2c1958c37146e1f1c2678baa9a7724cc5f3c5491cfd2f361a58be702a634445e64be78696031c44e8be713a513463f188951136229c2688d23818e20ea2d4c085018e16a442c883718b70d2c1578d228b5302140638c5b069616a40a983291686074c1c88d398f661d243938c1503aa19622d4c085018e316c2d488ef109a152451d45a9810a031c62d82af06961be42d48d2382a60ca41c887490e4e0b2a2d4c34b0cfe20e415c89d30b7e213c70c89df09d219cc36585a90716293a62dc7e3112a226c41d82eb0f66358432c88a31132152459688a0989b18e4433410f8ba2043a09ec13d0215269e3348e3d134e1a82233c2c508cd30de1a58a370fa22d62615c2c501fe380400b4c238ce6320c25884b900d60684575800e97e306c42a1852113320f546914bdf83622fda5e6c5d707212f26010804a972f033c5cb42b9857235825cbc65305ae0b6c0d68623150a1a7c25e85cb18552cb61ec86530a9e13a462385d918b52c763178dd693030cc44c04b19829a39924c0c98117552a6e3398a4e946f0cac0e946f9864e30dc5cb46f584e234c22ecc5310a56106e0b58cd287cb169c63d430f8b7e277a15cc54306960ae215dc34b068a224215cc7b30e2e1e9c4dc87810e6206c45708bc9129a106c28f82bb150a00f421f85d90762130406886f50df20ae4187827d0041021604283e5138a24b2293cd5b0dd50f961f280851a7624b21f2c08511ae24b416988731022248449d8d610f661cbc38b896d17e2223c47c865701b6117423b86a5018e21540a98329072e0e4469e827d04d60cf4376812306861334460867d057a0c4c17881ff1c090b961f283dc82b70644168410f8f0226e428e862118e9021651b815b05ee043c32a808505ca031c293410f821e056c54d83df018e240466c89271b0e017459687c1124a26cc5ff4b038b22256a54dc9c502b5043e0878a3782b627144664a1381921efa4e2c2f70cae2a6a087c0c7138a043a4fdc1c30caa154461f8a30938b056c17b8655010a0b94293c1c30caa0bdc66c884b02a6149c32c89010a6e017451881f502fe099451b45278f6602244b688b707220af458142e58386195417b80db0a4e2c347538a1313f60ee2087cb19018e043c32b815b05ee3364493884b0a76054c32c87b3011225b445b8391072e0cf4132890100ba271417281f503da157c0bf86cb163a2d9e2c189de938b03244e24b6380ba2cb258cc10f0cae0f7c0ad8b1900ba2494596c3c90aba0fc258cc6571201271617b89fd042303043dc410f82b60bdc08780c71632021449382f709c214ec5ff87a70f661e044b68cd9121a1ff4425808902a6008c1c882bd067a0ba44e281ad011e147c1088c5896332c640ad410f82b60bdc042810f16320f7c492805d05ee157452283f307e20f345048ceb01a603cc054897496330bdc54dc0db14262a3e0608b84821f056c17b83dd0a4e2402042c045008e020c0428bcd021e)) (q (ReplayFast.packedGroup 6 0x30ee6518c3b0b4e24c2779c17f030e2ef44444ef186ee0ba2519ca330b7a28f2777c6bf18813bb619f88a69dd716dc25c8a2c97b31ad434a8bd91c7e1a4c2b88ee49dd32cbc7724ee78afa096c2f74ee5882a005c6474ee38a8e06240ee4445898a1112770c13f092a132a76fc90d1dbd273624a89cc9dbf23943fe89c89dbb164456d4edb8f42197448e4ed18cf63b42700c67b1c013b6611788749daf08bc3db4ccb878a332a752c4fb15251d3e320854504f21d3a281cea50d3104560c6850281eb03d408a4ed58cae26d26a4c82908e20f0c6a4405f87920fc41f580a50056017a769c27910dd3b3e69c8ece9da315dc1884eaf8c6619bc3388eae9d9f26d4766c2c50771332e2d9851489032a4c5d5841f0902332a765c49f0b1f16842c787669acf06446b34ec98b661432763c67d1a953b16273851a98ff192463f4ec3835a3682350c9b90e6219a43508a7e9d8311c441480c3076d3afe1a589809acf167c6b34e2789d6389a75ec55d146b28d450a4ebb8ce61a5a75cc673190507160e282e69d6f09f40a7437d89d21534587850d06fa3ad601c83b69d671cbc1684eb188be03241dd8af500313abe6a58470980b26246028ba09d5b032400d4eab857a2f3c7118aa295a7030c5694ea98d2a3a962db8c2882cf191c0b34793883e03da2edc2b70e621cec4dc8e3d150e1a7c125856f1c8a176c387c70f0f253a8e49580db106532564568669192913d62bf817b09e9323e0078019191d3a8667d87b69adb22ec45c8d6d1161391615b86691c8a38f2575caeb005e0e1251cc55114711c3638683d688170ca42054bf18c962fc26fbc2751bed3a5e32a8ea09b170cd46c549a78c92269a684c6551a1100a615e802897bf192c5ef4e758ca239d2592c55716493a561c48e9698a306646284e098cae3a52653c66d194d2e5e1978b9695630ca4558430782ea0c1a389c5390e2537de29e8e089b8337046fb4a8582ea2a1251bc175146d3a861798ea283a705d40e9410f8c8e043a1c2c409070921263238848934f0d444d34c1f866a307a553c655154d2f763288bdc9a13154468440299b8200a26e8c19f1ba10a36004828c97bf14f45ef4cdb8026336a73ac2f71ce90bbe32a82ee8d5718bc35544038cae100a343c3210d0d29e615e8a789d2f04447234b6d8c5e2db258dc33116353a5617a8e96931715344c54c118ca230425d1c5511745245e2a6891695eb13b457a4ddd808a3772475c17511d5239e0ba88e69d2705d45b840df8cae037a748c64f1d2938de3288e3694bf194452f4bad8c9a2eb21bec65506f910b627b842c9c2f16c470b4e7784ae39da51cc4e914713a362a588169b0f361c62d88869cc700ec01f87db04fe36e62a581de81c30114070808c99bb0a0c0a7c14f072d2fe6144808c95cb195417448ff8cae2b923bec5b913bd102e4b6872f071e0e44141826f11fd059e29c85d10b221974549877d1b7233743dd828304de10e43c089b917f21a7c01f81670696102a730c5bd1849306600b800f1831393e33786711789391618081b782d206da615cc2b0cf6005a2eac32f0ba9102e20581b49a3709e468d4e2b8b062ff2578c3d515e138661d883b50a3536e62e885391b712ed6209867b176938260c485950e25380e270853d18a92c4632a8b1098ff1cc44dc8e3d18fe1a7a146c1a10519037e23280df08ed2f0e5eb84311786096c4c14c5b8972316a6fbcdcb052207b2613c6950ce6309a222c4b1088935662db86989a53092428e4c5b8b7a1a5a611c6730d291bce0c6818708010a7e491829f0de52efe2d78205046525464a88286969712e42588aa2968b13ac2874b2f897203b62e18696810b19cc1178c83184612e42588c2b0fa9009601288d7010a22a4076894111062d2c5df8935165e24b44858c5b168a1d243a587270f7a26cc60a868909f6196262dc2af183e223c22e80c910e60cfc4608e8d0f522ffc49d8b13144a03543d14b45992e2d1260fc9930b3e37da5dfcb2f102621ca5cbcd011abe393c6a348139026242c064855d0792279428880c1032e1e8a597cb4b165e24d40c68b8f8a922b425a5c4a9168b031c42a4b2f965e223c409890b01920f244f280c11c761e8c3d481990cb214dc2884b2f855e061c7028ad112c214dc2a485430e961f044858935127633c41e48a3d09ae37e2559c5491c0d2a6e53a8a35819227922d4c1b11c0503b604280251152235c2d48a9b018e24b442a815310261174485805d019225bc4b087270e961ea41cb8e0704ca14dc0608a0914a603b4512893b17fe300449a893f032e28d22d4c02511ae021454d892d10e622a449088f91022031c42a81530b520d241a38ab10f663584703890b127615245968934956325b439783971a7a35622d4c153192e074c2d44a9b91ae0c9c44788d706520c5442a84c111812a161a5873113722ac460f48ff829603e2424c5d10f0226e46944707832a06f40f8460d89d63912012c085004a224c3068b8e8e0738ac4c9460d804a2334063845d010a009444982b90c1a030406487bf1c3225bc3928727118e1cc44dc87a900ba196429b870306a222ac38381f3037a05dc4688a15177d1c1e22e819702e2233c61b853b1cc51c0e29b88e7172e06b446881f30a76065c467460d810a009444980c708ba0ae406080c901da1efc70c896f0e4e) (ReplayFast.packedGroup 6 0x21b440386590a6e2df42a4892f0b6a2a6a765c6851d961a0a313c5f7100e2e342a5886d128e067475e44838906189a4abc9570d113cde2a58175066a061c2cc8acf0c46256a0f9c05d0aae07ca57dc4e915f53cd60ba846308e613140124f33833e374a796c5550d562c42795c46501aa11e2794c4a91c693c961d683a502c2247a790c161075936461588175062a33d2068c2dd05b204b40684a5993aa022e045882e8f97009c6c8414f9d1204340a7834914b1053e69f84a3021a27243e5814e9e3f3bd41644d4187960f0c6a04f1d9d7a15745b18abf032e0ee26d1cbb91b451de63bc86589de306940b587f89a9316f420a4b27879205d453a85130a6e05fc797415b864e056a3bcc77909fd244e31b84f31a91105620a8019001e005c1db83bb08e1138e27189130c4a2c9a3c5c6690f153bae0c381dc9b8b17946e24ec782fe06444ee81f694b7156452d4ec5867a239a759c44f07e93a9605a830c9327261c4c94e7b8cf63b1a71ac59906721a226aec4550c2d345e33d863c991708bc40c44818cba19043d387b30f5226e44b687bd16b21a7c1c78a930bf21202627c4e91586252455f81971cf52da639287bb1d4a0b22045cb69011620ac329845d1a59130634d80890556207419484c11029022e412869b189e155c0e1808b1055313e32a8b69104a190434d88171056267c22e8c4f091223144168bc70a9219643d987a90e5e27b46b44b69904a0f644154b538d5e1a52045c655011513061c483271b92130440c4ae5857a2b92566c6511de11abe25686ae8b9b17347624a5989460e3c1c8814b0f95289e1588191063a0b224ebca8b03fe38d244bc153065a0e5a3f6c53b14b100763d487bd0f661cbc41388210fa6362c58f8819103a1ab43118a7d1b9a12a454b8815003a08bc06187d48d5b1ecc39782ca86a70bdc41282f717fe20bc41585e5038614ca15cca2718d238da0d4c5450cb105be0d48175006a1ab46a7816f0d36225c15c80cc848f0d4c18082470d3d05be0d486ad006a069c0d2885d119e05bc46988d70fda275c44e822f1c91275e0ba817f05a2257639387a91ab51fb64b58eea8d5b207c0d488cf02de234c0ba803502fe030406387bf107e05ac0ca817110f20ccc16887270f5200944eb88d10aaa1a1e3268b68859f127423841a9918e207c0d4816f11a600d40bf87ed018227943df8b6f14ea05b42c185b10b4a235461c845f129212744718687115506a60b788d30ab2231a0b7c17f02de231c3568acd10f206a40cb885d059e153c17e88d1018e358441f87b306663aca167c6ad0352065c42e803502fe0b3c7958f1d12ba3ca2167c8c70d5a06a42768a75032e21740ba817f059e3c8479842cf9e3a1a3c16741a9806a06a2566c6ad02de00d40ce81990f7e030417e46ad82fe05bc4678d5d103e0bdc44986a98a8a28ea1c1c5f915b10b3e34a86931c7e12b42d58c3884571a6434a8671159905be01a8f1f02de06540d4416f9e3e00d40b7819703533c943df416f90f2225c1158f1f006a05fc0d4801502d605b40b8816f019a233c2ca85f70a8a28ec44982cf11a22c4432a8a431b96036c3fc8261191622ac354838310161ab45a988d508d61a52645ca6d1a2e17c2167c5451476224c5fe87770efe1dec4dc872f0f820b3c31182b10d0622ac46a8a6d0ce6235c645830a84573c7c11588790666391e41f8897818e207a115c035032a1efc05a80b7018622747238673062208ac34b84ad0966225a78fc0350fda357478f8f2d1e66257425b84ad096620fc7238c39066621e46858e01816a02dc700495d98da320c34b8879034616f418e833302da05bc61c88ab12ba20fa799c85d02fe3ca2798c54b1e5f28fc1684f2d9aba3cae42e817f1e423ca67498f2792a60b42792c0c1103d3c8601a8f209e3f357442e8f1d1e3d3c86790889c9e3f00d40bf8e930f661cbc1688f1f1e43114406181990f7d3c763378671187212cc7574d5d90ba00d40bf88cf034a069c6a7816d02de357411788ab05620b3439387a91e39357641f87ed1e423c743d987a90e5e27b41668d5d05a2189409e8d110886238c791c5831d753c8678f87270f523a4a78fc83f1aba0b443398d109e3b151c78dc1750cb13c6620384130b8d10de2a3877b136610dc32c47138b2a1c4a771c2751dc53c5e012881e9bb31e044dc8da11a6e311463a81ad07aa0cf425e8dd89e2b032c06187be99b706ec66d4aad8ca215545564c678382319a660c33f19813c4e1e488249da709c47694f118f6e14ec3d24aff8636198c32c87a70f662bfc3d44f0f82d605bc1744f0d825e23aa2eece99004907860c681e080f710fc03d85dc9e1700540bd89cd062534c61a382671a6132964ef8695095a3292784c63905822afc2074b458b5a2d125f5c2c117d53c1e26184dc9e0b157c0ce83c917792fe60518bf903dd25fe19f8b4912fe2f32764cd4b1d91396e0e18e5a9e072cc44c38b1e9e0310945ba4eff832e07ba77ec42f0b91316e3368651057a0ddc62d8c6d1c4633ec6474efb8ec619846a64ef9832230524bdc39112f623aa6bbc1931aed2e761938b9c9def2b142894c3d994a30f42d3888a9dd71afc4f44da788c6131423b4a5d811a27e46d3449b88aa297207ec64f184628b477585a70db23a4423184c5093617a435b80fd07013bd615782b11121))) (q (q (ReplayFast.packedGroup 6 0xa7e19980f5126e05d40c38f30834f0b0c0ba81bb159a00941b089fd01ae03a44f883a281fb069c07e87b704022b24066884f04260bfc07a893702ea201c14f89390ce63ae46138be512c624bc4a3833d07320e6c48f83610352228c3d38a3b0e6205fc16f88e7046221b40d6809b14c90a7e07a893702ea0cdc2548e3b0f52189c32c41a7819220ba07ec0c1105d03d648280fd05c621b40c680f511a21c0c36289390a9205d432c87b30e5e2d6c45d87a90f7a364c4278d8b111227b427b8aef059a08bc436818d09ee201c31282af0a02228c2c1829f1246069c0168ba48e0703f4171886d031a05d438188bb056224ec427831f12ba0b2249dc70311760ac407e82e310da06340ba8549127624e41908d7c927712dc7a789c08e07241441780f511a21c0c4038995111224ec72c8938927703f4171886d031a0cd42cf893a932b05744ca891f19c524ee2a484e28e07213c49d870301ea2344403894306ca0a4c77b83a69277213c07a88d1100e1c0c792882e8e0720bc07e82e310da03d446885f702ea0bd445185490e0624e432c87b30e5e24ec4c4470385c621b407e854901ea23440ba8337105e196417a87b311461cbc4c442e381ea234440382a30e060b8c45d8a9b105d0b8e07a88d10e060b8c151831f109e2e544174a9b85f23c9249dce590ce6213c34a8693066612b461e45db8c9e27bc55e42e385c6228c38180f511a20a8c2fb882f05f20abc0e88175100e3c941d283ad1176058474c89ef04ba24ec33485db0e4a1e9c164865902fe14dc0f7470385c6228c15781d101fa03d446885f702ea1b1436189391276197454d870311122c042ed88bb16d22b244274b6995360b8c45180f511a21b0c49d86c512720abc07e85f70952241441784d500ba157c17c8ec68bb70d442ed4b0182ea1e9c5b48658959308bc0658f3c953703d446886c512720c8419b83351176213c444822f1536032c3db4a9b866e030c42742e385c620ba4f0c45500fe157c30b8d9d09350b8e07a88d105e605d440389e106da280c1b485dd00ae24145af82e301e52786482880701ea234417982a300ba157c4fa8e9907451b7617982a30d862fec3288ac91d3238cc73a40fd925e1b7407e490f9c12249a39ec1bb1dfd1b7607a88d10e7a24e42d886c50dba277c427831f11751cf607a88d1100e0cdc19a8321109e222445d822f0e7a01a4035806d123e1edc7a08cfa8e7b23442da829d045e3cfc11c46dd8b621b146ed85d79e9a1a4a07ecf55125e20bc4828559100e03f42d88a9a81fb24142ac80fd10da0f247798807127212a4201c0c905a227944b0850d0f8237e21e3c17f05a103f6482855901ea234415180fd105e01746dd8a53057303043db40fd81ea234417c882e81eb03d41c4890f06520c54193884f1176222433985b9135103d61c48b01127603f43d9872f01ea228c417892701b6100c22e89e1018e030459e89cd057222ea07ec0fd01ea228c0ba8927105e100c4368f39111209c444b83c681fb03d445181750e921d2c39389b3124e20bc201886d1e72246c44440f581fa175c07a40fd87122c0207ac2d3071224ec07a866d0d7e1b7442784b701fa249a36ec0f50d7e19b42fb8153192e0cf419f88bb194a2224678886d100e20bc49389050c9e3d2c2af805d0d6e178c2628cf31a823aca07ac2af122a23b4403880512723d4c4278db50952054c64b882f120a03d46788277183e21b4374892f0f8e3af43978e8a81eb24e439e884f02a60cf441784a9117619e415788890192030416587b70e5a0b0c10086dd01ea0c4a7aac84f1ea7031c417414f8f521ef43d9896d0662053a7a8c33d05b528b635f8a2c975f156453a49cb8cd2272a191c323175d3d3e6ac8f4d8ce219bc6794f4b8c9e1ad277bce99105d39ae1d683a706d627c2236c45f08da3bda580c69b160131e6328866d10da24dc2a5827f02ea19643d9896d0e5e1c5c6da884f18f22a7c0ee88bb035a0ddc15e8a7905e229b471180db1dce39aa63cc86d05be061c63c88889b6b054c19483968f27234413f886d0652100c3c988a31b0b0aac70347938c4e36d239ec91511da2014089cd850cc60c6c19f82b70c8a1e9c3d987a90e621cec4b6873d0f7a0b6c18181250722256c34280b1090a044c3c94d858cc60c6c19f86450cb21cf43e386851e921cc43a38d849e93198c18d86450cb21cf43e386830d0a107c19f82b705b63d1c3a3873b060604a4058848512fe03da7a3c33f0cc60c6c3428d8589ae0e4239ec33f056e19144b687390e7a018c1c882d90602049411f809703ae36140db478d8f1a07ea580cb01004a20ba7a2c9d702413d0e217850c9e8319f433d8cf29e7f068479ec0c30f6d352646d865895df074449782df15de15240ba8d490cb12bbe436892f0a920b7c49c81750b0616442cf8937111219643d9872f1b26213c79e8321121e22ec14e822f0cfa19ec6798aef006a069a79ec175125e152432c87b30e5e0b7c1684d498f661ea439789ed04d9258e49b8697120a032406087b71e7a251c2a58c6d0b7a0f2443689631a913cf6468858302ea19643d987a90e5e27b449388c51a4a031c49783bf109e13fc1948625059535262388caf0c1a117c6a444d98cb21ebc3b287a90f7a166434484d90c053cee1e48904958b2b146574ef78c6e118477b83ba9e73) (ReplayFast.packedGroup 6 0x28e406247078e0e03125edcd3901890b9628b82e4975b145c6904ba98a2e32fa4fdc9fb01892d5628b8b548bb317640624b2d965a03125d2cd650189290e52180c4888f111c06242ef85de0312027c04f01892e8e28b8e40936326c40624b6d96da03125ccccad01892e5660980c48d571aac0624b8d97320312390c7210189262e4c580c496fb3a0c0624b699d4e03124fbc9f701892c965d680c4954f2a9c06243e187c20312589cd3501892c3e5d180c495fb2c940624af99d2e0312573cd0901892b8e61980c48ff31fe40624ac38a2e31a2544cba90189245e48b80c480c301840624a8395fa031223ec47d018929be53780c494cb2c4c06249ad935a031251ecaf9018914ce29980c4946330fc0624a2b97e60312512cc49018927a651e80c493af34bc06249c797b603124b1ccef0189253e6b880c4928f2c3c06249459b02031249ccd75018924de51880c4925f358c06249279456031248aca830189243e66880c4920b31c406248ed99720312468ccc3018922ee60e80c49147311c06248898a2e2df2407cae70189200e56180c48fff2a2406247f395c603123f7ca25018907260e480c48383070406245298a5203120dec1bd0189071e0e380c487b30f6406245e78bce03122f6c5ed018917ae2f580c48bc3178406244f189e203120e1c1c30189193632680c48ca7194c06245558aaa03122a8c5510189155e2ab80c48acb145c2b246558caa03122a7c54f0189154e2a980c48fcb145c3f741cd8a2e07322f7c5170bdd073e28b81ce8a6b14d4062452f8a5e0312296c52d018914c629880c48a5714ac06247518a2e251a2f2c5e5018917ce28b85f28a47148c06245258a4a0312277c4ef018913a627480c487bf145c1ef45f58a2e17d22b1c5170ac5158628b856087bb145c1ee4567929e03122a6c54d01890f4e28b856681070d9c33c8f4a80930abc4c881911c5d01162d2860e80870a8c2ad86188027151430040118a6e0efc1e984ff0aae138406240098fca020c0248013001201140088043101e1f543ff87f308ba26f423a8a250c9e133424488c5018e3c443da8047866e3612021c0430f5227b404180490026002402280110ffe1fcc22e89bd08ea2894314864f099a03142568d25118a0efc4018f1109c21d42021c7e50c8a012402380430026002402280110cb214dc3ff87f315120fc41e48f1090db18a436289e88fcb1f943ff8049008a26f2427c64100491f963f286570ffd01360268e78905f198c4ad480782ea33d2402ce9312a63cda3c9c2f91e4a0e9c150891e8e1f0bd472e45df8e1e177a191c6790d6a1adc1918b6506160c2416289cc8647005416189cd06190b7e3d987a90e5e27b447941a78cc60c8a07ec05d01b62de45008e9881eb1944336836d0d821ada062c1a710da0b7c41780fd093a03d449b81750a9619643d987a912da1ef43c988d1004a09fc06288bb1662018c49c8c791145031607a893702ea069c436854b0cb21ecc4b6879311a2265442782df13fe0cf44b18889105e009433c80c512891e4e07a893702ea069c436854b0cb21ea43de87b30e5e0b7c07e849d122a23b4402879312721a2469f86850b2e198469e87628f2703d449b8175034e21b42a586590f661cbc16f879312de228a3c9c0f5126e05d40d3886d0a9619643d9872f05be20bc3c9888915da243c45d4793900e241425cc673140e1c1474c42b99d32281a0d3c4b9125e069c49c80fd096e213c15c88d101ea24dc0ba882f03521ecc4b68db50f26249a15cc1a7127203f425684b319e612e449782df105e03d449b81750352251c3d987a90e5e27b44798889057224164c288ba91e726440c8859517d912e60d3893901fa12b42598cf30b5627cc48241a7834e22ec07e849d16621f1c3978b5b02fe1f044d984b8834f069c07e849d05be03d449b88890b321a243e089b301ea24dc16f882f01fa12740ba8807035219645c684b9125e14dc0bf83c9080512e607a8937105e05d440381a90cb22e3475e892e834f19fc41780fd01ea201c25c88f3085e069c4e389d70b8925161178ea091e712e447989450aba24124a2cf3b0a2923ce0ba80f5126e0b7c07e849d125e175e2c88a64897303d449b82df02fe06744978591128a138a16fc82f09720b7c49c44b981fa12cc5b4882f01fa12e47aa811106660c7c44488bb0bae12b467945d781fa03d42d78205172a175c15c88f3002a2e92479c413027a18e42c088f30be60c240438aca974b2e5410285af0826002c53188f3073616046938bbe857308142d78295177e08d4018819505712e563608367176e26fa5b4c0fd11a20ca425b884e897319cc7a688bb09720c7c42745d78966175a577c361057a0c2a564c44d0502180a55ecee90b5e26a2532c6890f8226cc0d4452786860d042938b3093af3af4482499584fe36d24b1c0f5126e05d42a586590f661cbc530493b830e2b42491c05d05f207da3dbc33d181d1c0e6bb87628c4f046c4eb42e3875a0e9c14d891e85bf0c8419a83371176222442781a7817e031476b40fd81fa22ec158882f018e213c18f81a6853f1b0450541a781ea05d416587270f52249c4828659118a251a07ec82f01fa2224063884f0666069c45180f5126e05d44b78727124e24143d488c5035224ba0d3c0c901821edc063884f100e0a7c43682f7034d)) (q (ReplayFast.packedGroup 6 0x2e3250dcda90bb504d609a813314351f8609c87e10c5e1ada696c65307b234b275ec95b1d6b188c4034eb384be073a6cdc55f1b3539ce1608e72846f08142d682369d6319546f54ea78cba256a750c5cb0a691f2e2a2865912b61ea431089ed0f7a13fc280810d0f9623da74cc16113dd3a5e1288b869d17155c4d64e8380ae07da73cc161122939ae15689149cbb0f24462849d0805359e19a853b09c2359a6bfc5571cb533866bf8ce09cb7017457c4c3385ee30cc5be805d07b5393619a859f032214ec2714e418492076a719c1c305e60a8c5af8a03187d38be02e8d0b032e067c0608a088003012c00080d09c5313b41de4df9866a167c0244b5785f22d5a343c54d09d21a1a6f7c64d0bca1ad26edc4e90c79089e50c8a55044e03ec6b1495f8642257a661ccc31b9f05644a14dc596ca14d26cec3d91e55365e31b8512872b16c44a3426f84de0d1c1ca4d8399d618f26bac5ab0aa227a25a8c5ab13e517b63628b508a4b13c432a82bf0c79148e158831f059108a62f1814082b705d429d8a3f02b5041627081750cb21e9c3d9878112da1cbc0a580f90682360c1c7404d8a46193431e8a95061a0c2c29285ed020a08a4026808c82970d0c0a5839098b712dc62d4cf194da13d46084cef85222e325b5c5e50aaa05021c0c5370a76094e32681418d6a1acc3088b6b028a27e4129837f0701038e0718141026a0ea255dc91f0619093e1278aba99871b9c1d2836919e9324661f805714051b761b686dc97f70bd45fd46e785ea0e9c1d682a71405019602580650dce1b8210ec2751dd5085610e82150bfd0e6e17c839b13e2302606b82e695cb17440ba878b11e72f844ea48df87460c3407d89f08e670bdc5884715864e23ca0f9c2f7038607ca2d4c187064e2e0438a85a88aeb0ca43978ab11a7a1d72215c33719650b8e1718d2f02b2295215cc2a116ed05ce15c88bd02ee234c572842b127a15d46618175127e19742c1895b152614dc3e3872f12de0b44452817f05e621bc3b0817317e915d649e8575127e160c00d8d751812328433e81ab114a1ccc19b80c310a11cce46f8a928b8b0054100822f027910ae4698ae5127a15d4678893f0b06324400d8cc3085632842e285c90cfa13b40cc820117ca2bbc0be833d114a06b447387330f7a2a4a215c42b085e33ba6c0c63308e1330e19b833510a208bc4454c9199e215d400a84611aea3244661830d0cfa36046504c9188c232442178d81885611c2648c3650b9229543638d2f10611de6704892882ef22f44698ae50aea1de46488cbf184619cc678858302ee006c06088309aeb02d400d417789ee05c40bb817b09e20c2c72b891f07360e6458481ef03da016c2b04c919262324461d84ed1522006a3bcc2b9127e22f45728575197e1de461d845f1262252c49888c5120d1de665f86410ce633c42c18779125135c66788673061a222c61e8be511c11de622e863d09ee194c59c875109c20efc3bc4d6588ba194c31e4575906233c476885770aea104c05a80c7027933c616182c50035334622f8828997f12cc2568ca08573234c45e867906ce0ae43608cd119e232fc1864009801239aa3c9c0090f2503f600480fc8973002425c46278012189a171c00905c52a6e0048a9a8bb700242ed46dd80121b72201c009080528d60048a3488db00242364d6380123d122eec0090bb9313e0048c4e9a8300246a04d3980123ad269ac0091e3934be0048f2498b7002462d4a5d801229725fcc00917f1349e0048f08991f00246474d2180123b02350c0090d41342e0048ebc9a130024758437d80120df267dc0091c990bbe00482ee99eb002474c4b7d80122df24fbc00913ed2f760048bdc95f3002457c4a8380122a0a4f8c00913e12aee0048aba955300245544a8b80122a2a493c009124d33ae0048cea99e70024685491580122452148c009052129ee0048a7a91c300244704b7f80122dfa52ac00914a90ede00483b6877b00241de440f8012103a504c009141110460048410877700241dd48e38012238a50cc009143110160048404976700245d94a078012281a501c00914050dfe004837e93f300244fc49ef801227ba411c0091045250e0048942923f002448f49e580122792046c009011933c62bb8cf115ca002400d88e1002e3026217842b181133c62bb82011dfa17242158cef9a4a24a2668ca47197f0b0c162801b15cb032441842b991a60d9c33c82b9148e0c2431782c3058a1adc00d80cb13990ae646983670cf20ae435c86b715ca193215cc00911a60d9c15c8cd1176e125409f8ca1085e10ac60489cd0236031c1d38cbf0751334600483670cf2263c18686b50586096c5b2822907523a644184cc3885e2e7c6504cbf93e20bea15cc8d31062002415e82f5159a2f8c5368cf904ae0ae265cccfd01b60bd46cb491b8666246a656c1bd0a5d111622288bc98ff224476c883a98f338a441d4c71818e1ed2427c7d507121a6c4274c69866e25ba599cb3308f127862f4836f0d71145e28b89e089eb145c27a4ae58a2e3b9a062cae50189313e62780c498cf37140624c4998ce0312623cef101892bee57d80c483e707cc0624c3f9e5a0312556caad01891a1e34380c49867396c0624a339466031260ececf0189304e63f80c486fb0df40624bf39b9e0312588cb1101892fb66f780c49473) (q (ReplayFast.packedGroup 6 0x3b7c47e804f1222152421f47ab8916350221fc43b0aa628ac3d585e51241106e21e8919083623f221ec04f1222004c48e84398b22151421c441b904e0fec1fc83f700f201dc03a8edf08ba10ec2a987ad14560f643f7825f07e20364630404f8026247421e843f087623f4274854f079214342c1804f124219746e387cd0f7a1a042548a8c809f23f41e4843b1006153c27483fb07f20fdc03c807700ea3b7c41387ad14562bf4027841a94b3122424884708f57004c76d8be1154910e621f84390f563c6a4fcc54f09d229d24f0c45d087623f432989cb87b211ca46ec3f307e2108c00747cb8b221f2a350c6490d4123261a88e44848f19a412348b3880e3b22440c2131b3103be17c80ee908f0be4648431985ea330a0a5c3190295208e2af8a588fc30dec3f04135826e04d215cc16105711e2e324878a8feb19244e540fd85ea03f2004c2f300111ede1938ef88bbb01fc2ee44e585fe368a00ec6c5003910a641186c31516278433c8da90c5e057c55d85e901063b821a9c42f0851004e47e843b00262444274854f171a27e2009c4e511920d4c432843f087205d42a486590f4e1ecc3d789b90e5e1d943fa8c2f1166004c48c801d1cb23294423888104e20d4c43281750a92196427288c90f6625b46da401d8d7e0072009c27f002513961a9886511fa10ec21f843902ea0e2446e85370aa6153c32c891912221e9c3d987af031a26e439787650fea004c272826504ea12dc25984ad1102211c3db8dfd0a4632344598e81121a2efc102833d0ca60f6422e8d4f0612273423948dd91fa10ec46e866f09de2e344888b3f09c92e362d58a74967f12dc423835310ca23f421d81750a92063432c87b30e5e148c4598827121a194c5d287ad145611745ed8cd291bb0d4c432817513f224442a486590f4e26e43fa84e5096612b43db47f5887a10fc32d866d0d3a2482272c69502ea0d4c43285490cb21ebc3b2838911ba0fe41fb807900ee1fd421c86c5191a246459f84e493f30d4c43288fd087613a44828803079229d43db817f127216fc338845f006a24640d1854b0a4a28ec44d49058b7a24121a9c353087613a447e882713f20f2469a84b3095a35d400b49f991fa10ec1a989818aae313a3dbc019002e003c3a24353887623f42ab835311361edc46489f911660cfc4c08e6d151b211c0638826930323f421d87470e62239c47581ad130127e63db801d122223f421d8175171a06a448c8945151a27e25c6c8fd0f6e2324413843b003a193448887b30f521ebc39789ed0eca2f744fc89190a8a1c544408703121a0f6457e8f351a8127e64a286bf171a27e25eec43f087209940098919128a2a361bd82908f6f244447e843b02ea2a3445988270712155c21f843916be24642a281a90f4e1ebc4dc8765192617f4132859515362d5c4408c8d03823a0467a87b696bf1b141518a9a951b0d4c44d8911087623f42ab843d02ea2a340d48919124e0a8c49089a7035a2d5c4134a8d922210ec47e85570f661cbc5138881052a209c486805d1246194c57e8d9d0e0e34e21a9c43b11fa155c1a98e5b104d0d4e21d81c3122223f40ba88c9003a19b454688b31c8606a448c890d0d7e2f741a98b5e9c8710ec47e85570f661cbc54f817f104e017449b4a8d803a10ec1bb82bd0e66209a4c0c0cf0ffe24323d5c7ab0bf91eb632983d90a611e860ce8afa887723f43d089211302138448886210c4a137c21f843b087205d41e48a8d123214fc60087a70f661ebc3c0872f0eca148430085fd0b06379c289886502fe1eb413a81b11192220444d89550342066448e874516b6118460888b2951b2ebc6cf85830b6216d40bf891d11022896567833515191e860ba89810c421e843e789b309c224444ea8a24949f05fc2914a259ac2293c48c498182ea2894488853b130236963c08e8698270ccc4c84a2582ea289448c853f13021e045cac7a7180128965128a4f949e219252cc2a316ad293e2ad88271c5e23f2512c1750a8626043c087a71ac1279e2ac89e514e91eb62a181751ac21eb43d3878113011eb63d689190c4a35843d9872f1c0a22042da84df175e23f23d6c543087e10e413f87ad1ac1260621d843f0a351c0e2d78b948a7b14ac512857113d113060c6853d09c5085e71f86950b5e3692012c351182500760ba8025103e05d4012801d106620d44158825042e205419484c1118a1abc2d584eb164d1306415845d011620b45ff87b3098202244b6881b103a325c15e86570ce60cf44da84f50615085e0ba8025106a20ac22e8825003a20cc04584b71bc62524614882d02b6293c40c401d82ea009410b8703065620d40458981105a00745ff49819056209422e83c9118a378c721849d095e2b4c5518f031c5a2072381c1751e2d15d63818400842f19fc44e8175004a26044e982170aea261c76849818cfe22740ba80250f521ef440a8575996620d210bc67f113a05d4012882513a620d441087d3104e207c6598981069a054c0458a590f8e0d3c2ba8bff106225b436f8817105a36d47828819042e279a768c67f1d9f22741684e2b8f661cbc7154ec78ab20f245d783f100be00ac4f24ec1802a00340664e2b831a364a5d3c49d174d28660c684e28fc319e43f04a01943208c214bc29705120232077ccf5037e03bc5004c919922159a24dc49b1c56) (ReplayFast.packedGroup 6 0xb42009c32b02ea23c440489310ec22c24514865909c610743d987a90b161cbc3de82c9004e2a5c0094d8f9116364c24e832b1062363c6ccce671ac1364e4628928945324c40ba886f0ec228a408a4b6380ba27145b183df13f5363e2a78d469aeb38ac32c43bb88c20eea49bc537195a017449b80c10336065400d4d6b8e5e358e530886e9a9f0ddc71147078e0e0abc1658b3d065221440638c8a97170c546c240d59252117429b87510ec2384c6a683d90ca61fbc239814317161eb4515825f011a016c1f883cb003603544184b8b89de2e2c6ee4d4d89e206f43d647079116191439387a91252196429b8907106211746a387510ec2194c1ec87ef1b3a017455780d900360a5c3834d47946a34d60cc8ce4991b06b429b85cb0a32194c6464d03819e2f025c5cb9707b22e2c6504ce581823ab2656c5371c5e1d4236ac6d50eb9324e2308a309917207440a8c8b15a530ae15183a297230a3c67a4acb89d2154455f8cad081d26c600b8019136102de05b8ea4944713a42874a018b4e1aba465ca531d6522d62d886968efb288c4e94627803a1df2187cb91003a0c3a213c27d19c908de2cf8c92844f27b46bc410385e6070c758402b8cfe0c8419b88cb118200ac42a40ff8b6a1c82056c2c51576040c046406d866e363a033c29b00ce08e2019c2050b5a13ac11b82330a260a6c019406b86160c441b28aca805708bc0158409082630ac3d1820500d600d4500402b9a06089c313802b1b5e19f40808d6300d201ac5bf8aba805708bc036812101fe03ec3d18035116a00ac11c81ff084e02b40464d03896a12bc6d7421792d6085c3494c938322138a648c22f1a413236274852c978305d459d4575803a2f02089c67f0aea044c46b45759a06223c2ba8c8d02fe06344398295191e14dc48589231069323e19b81751d7915d6681833702ea23e440885910b1616742ba8591127e340c4478175191d044e0ba894111f22044681888f0226164449f8cab191f33fc4e5865910e614dc29d8c8f1216324c64887a299ff1ecc3978d92995716742c58591066e05d42bac4fb0cb21ea43de84a30aea1f2e15a88068227250419b817511f2323448587cb127e0634439817f1282084c47c88111956157c29d883500ba24dc454811319fe2302681c1910b3e323267fca6519860f2c57e892c998703043d14cab906a05d432c87b30e5e223c14c855f00ba32ac45482f703ee05fc6c94cab86523612648c2991921324e02a83cb07e20f644964c918e0e017441a4c8f818220d2646c33705a20cdc4b087c109521a2263ec36103563a3c6f04c598aba28525c8c6cb061d2aa632b8a0317222aa2585cb0b0cb1313e5bc80db0bba25d2622c5550386253a013c02705a1300e6808d450b9a09ac1a3838e88470fcc21183f097c325ac3494ae7893e1d124fdcae701a627ea082c3150a76041226cc32f09b12f761fb8de489b3136450f460f8a1a108c307458f8b1e38725bac91f0615145e741808c854b0a9428b49a18abe0a8c5ba456d94e6268462540a7814e058a200c34319fd096619f8645056e198c3a387490e961cec3de89b30602096434289d51c0e15b420f853b0801096619284a2826f08e4119809d026e09625cbc65307b2122a4bcc9790cb12e263208b5896930fdc6554b3f803a1b2a58cc19116452c3603f845892b325645a4425984b2023257fc05b03e12ac619b84a909a910f632a843c951b1974479c8f31889285e06c84cc93c313a42f08e271542169433d858108fa002c0b68d38939720d40ba890b125a358432c86531b3a0f6429b8549155e24d43d1880302d61fca4e4ce27180501162f080449363042c09e80871b55026e04d81ec92cb194c22e89ca92a30f043ab868c84a714dc2a18252924309fc1cb401380263bea2bac0130ae9044e00981128f97004c3e541058026041248ec0131d95053e009814e9233004c7a445278026149a488c013171124360098c7c91fb004c57f458f8026163a47bc01312c9102e009840a81f3004c07c489b80262542379c0130de521960098b96904f004c55842eb80260baa3e6c01316311d76009875c8f57004c50b478f8026386a3b5c0131b99199600986648ecf004c6a647638026351a374c0130dd1186e009861a81ef004c07b474180261d023aac01318b11d1600989c88803004c20046ed80261d52375c0130ecd1b5e00986d68dcf004c375468d80261d8a2e6c0130dd9126600988f68927004c3c7435f80260d7a005c00b002a068a248c3c51bcd10fe5f681c3161a0f6a21ec1c3136110ee5018e148553021c154441b9872005c00c800f109d0fde1fb866f0ce2352c318841b0a1910e608880cc88371a3475743fb98521abc55543f9803235aa1fbc66f0ce614dc7578d03022e0ac418cc31f100d01e618c86e680ef12442494075892e126431e404f8986004c3b587690eb61d541eb85cc80270fec1fc83f700f201dc03a80130c86191476f889b08ba23f451e8826802723f44868013009e10f448c863708e218e4318862b0876278427783d90fde154c52c8b8b0166323a027c0130c6e18ac21d84f109de0f643f787ab1bb9004e02789110026247420d84391231106e20d83fb07f20fdc03c807700ea23f476f8827079610fc432855f0876194c3d68d9d037a1d1221fc3fb00ea01e403b83f707f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c56688b7031e138429d81e91b8205fc50241e9829224940c782f700122334062810502ca06ec32882bf0a7613840ad888515ee0cf41df892904f2165427f877f0ef625b43cc839309b6180a0c7c165057e06ec0ad8885018a0bdc3288dcb15ee05244928009119a30cc278892904f215140f441659202041406083cb076d04160b281051252157c48041058292249408288850b2a377c0048105110a23340a4892502ca14dc062865105ee070c0c78acd116e05d4158865912a626420f4c33d0ff2172c68d879f12da0e3a0c7c1c30c720af43fc88b70b96289c63b8d1a820b031432882f7020a070c739815b0c720afc62487b91bd20dfc04680d716d1056e06282f70ca239cc0f18e751b9637a466d87b8820b210c00488cd0292249432189d50f6625b408e88e50ffa04140ad88b682cb240406281651cea0b0415f873282cb017417b816503861db41fa416580ba0f7c1f840c590860314492814996c62402062c009119a24b432088e50ffa0bdc0a480130a8a059432c81c30f66022420588b7067a03120a4c009119a24b419482f70d16056c45b82b118ca201c0a4853b1b1a2df20adc18f01ae0af400488cd05ee03bc06380eb19b206ec526884b159a2214496815b018a2df44fd833d00261d3c492415b8012233417b816502b614dc5228924831f0bdc52f8223125a190407789fd06ea023402b85dd01e5059649680ef02ea196404488b70f661cbc4b687a713720ca447287fd00120bdc526888502ca287c1c882651b6e09dc133834f002603e4492855b0e7905960b2832905960b4431182b5031e36f436a41e380a2015c0f187b883cf0a2466241e3857e39d20dac329064e0cac422887f121212dc00e8c40801b01446d94009801203ac0f1400980122714006890081fb0dac604400d801a27141ef80c113ea33d417b8aaf1b1a28244f88a528013003400482f70a6e079c0f281e901fa157c2ae83df006a03040da83ed089208ec13187b9001205fc006819507360cf41b083c707ce2494113859511090f9e5fe8935126215b445c43c78eee26e4282439b82c20f1a131ca0308b610142128b3915ed08ee17b836d0ca20b9c57b80d70822103c202839b082a1b0406384ba836b03042ae800903ca079c29b83bf1a720f9c1e1816502da065407e800d001205fc16981d10dba058467a8a030476098c2e589250c86138450787770f02146c28e870d03691b7617b80c700e20ae450183a285df0ac4177439b8ca20db436e82f709962dea0f4c00d07ba33b448041e380120bdc0f1805714060b9a077c0c10e6500260f48009172203ba0f4c39b037e33d40dd81e905ee1c1c07980d301b61cce06487b88e0f0bdc02e8057155224021cdc1e905ee0e6c47f81ed0d170174480457b80ae1a2a282c929125a312c45b4401925224b46d08924870f241c4818da112150b8624484ca83d30bdc0f4838703da03bc17080f2878303243ee438783d227c40ac8d8c85df0c746e141e985820afc028805d0f09003617b8d7f03860bbc00681ed00a2015c48a82c1057e1e12006c2ef05ee003402b81e90d562452006c3c102c201fc57c853713f605fc17788470206070c32a82f708021ccc47f82ed067a0db40ba8505001a06542788c470b9617c420485710af61c1c063807116ee11241c387571d4616442fe87950f2e26e44f687bd0a022b6c310869f145d1d5e49988b9110e2dcc40547078caa111c23586968a0b070c17b840111fe1ccc1b6865505da034c1e0807f05de211c01a8411077a17c43fc44018c76100401a8b0688030afc1608639078201fc1778847038619543fc840106da17c401a841088030f040b082ef078f0bdc1d143c19afe245416082bf006a1e121c3c2ef108e35fc4834227920e03f44944013802624f447888090eae089c1fb83870f6625b441883c10a0a222c383842d114a26a442881531b6a325c19e8241078e21bc4138401117a3ae45e78cbe8a0b20c41e083870f661cbc1138d63078f157448343c1920e0f041c387b3044e1d5c51a817f1a8e2b4444588a516c635aa1e0c3870f661cbc4b682270eae14dc4838831018e21446a38db511163b4c65683c710050e1e1138013127a05d432c8537125220c448388c5019232fc4f28b8c844f05d411389310eae004c49e838910121ecc3d4872f13da0f041098191144e26443db88bd055a189415982b5114a19cc1c388511cb226a4365858306ee14145f180270b8e105c367438792621ecc39783c10f6e229451388bd12da325c6b5833d10620e1c49443c18f6625b4009893d11161c1c45283c1192e0cf404488bd0ce62f3c65f8697187a33446b843c18e0e22943d9872f002624f41c48851167a12dc45e83c1184d1d5e009893d07120ca4193831510a21c1c45e88a51cb20f0633989a9057a30f46a786ca80270cac1e087b30f521cbc3de8e6900250f065148175044f035432c4013901223c41958a291262241c009886f1b161dac342888b0e0e1d5c25288a50782089c49b8830844f05d432c87a91af6089a1e0c027078128a64838a29055e2294009886f16c620c2514ca29065605d416488310e4e1ea432c8537125239744834a2982fe241c009886f1a1620c2009c90703a2004c19581751b1e061c51487270f52196441885371cba24a2514c1d10026363c0c3841d8656) (ReplayFast.packedGroup 6 0x1f044d9847b10ae358443f881901262e7c0c041e9822a221c15e888b1c4607a442b85430125045600385490a7604520f4c88b000e0bcc47d8c2b0236263a0efc0f5111e001c33f81751d4e36b40bdc87704922212049c54d09d2278404940e581ea223c003817503d21e9c3d987a90f5e26e439789ed0f7a1d94072888d02f6221c2a2859112be21dc0ef810310ae2d3c5f4844283bf1974003838905a61f7c54685d118ea04c41ad417b81ea223c0ba81e90f661cbc07287a90f7a077c214817a86b70d6c2ff85fd04820b3e04c87aa83bf223431d82c1057e0af43cd887707a20b3c598417b82f605d444781e90f4e1e040ef85050ba20e4c0d6851d09be10b21c9c393000d14162748d65110905ee003854b0a7e215c32a81c302f507a6003865917a227542a288570caa070c443817b85e62db417440e581ea039444781e902f50e4e17482f5103109b615f8c6a83d305fc003817510320bd40f4880310fd05ee21481df000e09b441c852310ee0af40d5830b0a0a1a5c636823b19f201d4178817b1bb909b627b8007096e361c59a839281cb03d444781df110e151455287a913da11ec5a7842901ca26a42c1826c81cb001c2a28aa50f5227b40ef88390a4621dc15e81ab0616141434b858317c6395c2808cf909be0ba41788d6505ea0392282c2bd061612cc2568c250afe10b618b863c8853195c44241df800e18d431481df07ee221c2a28aa50f4e1ecc3c0872f082e2d3c1798b111d860ba220bc6290c6218cc31a89b5072721dc1b9c2b10599077e23d885717a21ecc39781df056236b416541df88f6215c5e887a90f7a1ecc397888d10f61f7c43b867d0cf6309420b818b037720e409fc0c7103103d623d81bb01ea222c328800706da21ec3ef885703be21dc70582bd06e62234749813f0f661ea4612872f0f7a2cd441c8337021b04340c543738d822f6209fc1bb01ea077c7058877057a1944003813f1736221c209888b10ae0db474987a913da2a7471585eb10721af453c84cb0493382440c413f88260af4328836d08ba09242be86bd099601f409f8aba84930af452341df9116215c124837303be22321b9c6750562222c003836d194e1b0441c8a0b164a0c7c2bc857118021ecc39782c902fe2d3c306850f07920f4a124c88b0ca21a6c0038c2508be19dc12486c1095a383c2e384710a120f446c14249856236b43568e92837703d444581bb0cda19e4446887708f6077c42b41bb800e078c003824910ee078407a888b057a1024328836d10ae29b467c81bb05d1092607a888b000e11ec42b81df111a07863608e3e83bf236c749418b866e128c69e8d3f0d190456081885681eb04540038249184a03d444686c306da062c44381e11bde077c43b88db1ac2215c43f800907ce20aa0efc5b303be001c21482bd0d8619446d4836d1bde1adc7858393103107860ba86310cf222cc43b85371a91062e07a80070d8619440f08b1318ce18c443b8aad1b5a215c2a4818a84931b0c33a8c7283c314ec07a82490cf20782124c00702ea14ec32c80f5111a0db41248839103238ac004885684931b0c6f7853b0852078643b8dad03170ac44034115800e1b0c328836d0cee062c35b40f5800e1b0c2fb866d01ea282c2f18115031713144424115987a30942598690800f001c4458115110e062c446842d003a2d2425984ad184a13ac0efcbaf10fd062e43c80071116008408a88871032062c43f8559079228d40bf840283172064003888b022a221c24e887f030315641e4894901922a844f2845f012722cc61240218c06295a003c819000e1a2c43c40078a0a21e40ba8b710f661c5c64d854b000e25b44ff81df04922484093872f10f61f7c0108d3d0b9900860ba8b710f6625b40aa8920800f21e40ba850516e21ecc4b689ff12421cbc43d87df0126001c69e8754800f21e40ba850516e2326c2a587b312da27fc4908093024e0b4c3ef818b06be1c5c12481dd03020084397887b00961b841b9800683171f7c43c850502ea2dc43d9896d1242024c4ff81270e5e322454f85cd03161b8c02541158a0a21e40ba82d310f61f7c0c685490cb21ecc3d4896d0e5e1c5c4f68c2f0c7e326c0f08d430dba045449082c913fe009c0938093152e09243aa835e8dbb21e436ac8190d17031c5ce463f8a0a21e40ba85490cb21ecc3978c2f10ee1ea44f6818d0fbe222c2a0860388a22e742eec01d1cb115b60d68bf70385028e0cf879a80530bdc32a8551038639cc0148a31014515061648d7919be0acc15a8027115d141642b847b818a20621a0c34101f10f9e462849d1e050f2e0e384f10aa61eb21e3c5571a990e6e2768c5887270bd40048cf5039a2fec07e894286eb12dc690434f89de345a18bc45d11090a2622e826387b21fbc131899e84cf150423d42638286133212ec1b1178108ee2d58e60844f12b4338845f0fed088e2568ab483d3051444241e3801220620a2c0db19da195c22e83dd019211dc6ca8b0511fe313c12e814518c106ee17a8819100a20ca0c7cbd11395026e0ce809b1bd9059615e8deb1bc2263a0adc2f306d6280c4f88b5c829313bc2c041058532366a062c9c50012233408280c50c7e3362062c105018a002446682f7057e06ec566815b116e0c5c4424105818a194400488cd05ee05244928105077e059400a82bf0376)) (q (ReplayFast.packedGroup 6 0x7442ae8557110e17442708b0b0f4e1ebc3c089b90eca06cc1338d3706b20dd61eb81e90eb616142c9890d19ee199c63a426793721cc42e8864511e6188c42482db18621a8a123c00715ca21d20bdc5370d3617dc003887510ae091c6ff8b0b0f4e1cc44dc817b0fea29fc25e80cf151105ee29b869b000e21d458587a70e620f6432980f710f221dc133836511d6033c0bd8a88848f215c34d85f70d8e001c43a833d06a221dc339826706ea0c34352840b08ea0f54123440b800e21d4067841686eb001c43a862f0c76105c6a9824684cf1b1c339800710ea14dc32983d916161e9c39882670c7218ec1618b1d0fde1a940678bc1061206b46e2426786160c3435282670afa1ca2133c65308e62c7431b86330a6a39dc185424f93e22d5a123c64517a21e9c3c0826682e31174696415b8bee27742af8610814721fc0ad888f000e21d4123888d049e361407b88790d8205c444583c90cda14dc205854b13d2193440184e910ae08ec051845f1a29093e123888d10fe056c44780f710f2221c1ba853b0a8a249c445424790fe056c447800710ea093c1238886849f21fc0038875055e19141e4824f02fe0b2439387a90cb214dc209849d08062062127c87f000e21d46c28537146a20620adc24f111a0dd443f85370d36102c21688870a92215c442845d080e35345cb882902b61fba216c3c913d208ec2568413918a2212205c0f710f214fc29d888b110e1b140b844078ca60a221bac4070f661cbc1ba4407800e381c43a4375800e25bc43a424f800e21d41578645049e221c1ba8aa51d4e1ecc3d485830e5e1ef41648bab02fe12742318d9708e10dd61278887000e21d4157853710fe0c5c2a188571c5e206218bc4e9100629d40bf8583156e0b22127c65d0d36001c43a82af0c8a21ec3ef8b011372221422e81df0a6e14ec2a4865310fe215c14487ef1a9a2e5c6ee8e8a83bf19745528ea70f661ea42c5859d0e5e1ef41648bab1af613e4241868c81ef001c43a80f7111a077c44386d5049e223c1a5865d055e3614580853b110a0c0e22e8653060d093e43f86d503be221c0038875048f20644428d850a8a222c32785370a7615241ec8d9d0bca215c5578bf30f35077e0ef80f7111a21fc40c88850792231406489e5049e031c29b8f430975077e07b888d08be091c445887f103222142ac8949172e38bc0ef824e848f11fc209840701ee17dc2e4838901ee1144446800710ea091c3d987a912da1ef46808e89023a34fc3fd8cb6848f001c43a86450cb2300429b84e914ea21fa0fdcbc91b7103de0fd80f7003a222a07bc24703f6001c43a80f70652361429b853f0a9613a443f885714ea1a3c4c040f789ee03dc43b8673107212dc6c3845f129221fa123c5f7000e21d443d87df110e26ec3d982470606171c43f80f91072378c4424303800e21d444389bb0f6603dc43b887b0fbe03e441c83030c760b0c1ba430381ee21dc123857317c60c0c18b89b4860707ec1c486a7167d091e0038875110e26ec3d980f710ee19cc43d87df135203e441c41fb81ee21dc339869310fe07ec07b88771cb220e4003887510f61f7c123823b110e09664dd87b301f31cbc4b6832908163374744834901f1091e0fd85f7080e104c256845f1292171a0fdc0f710ee19cc0fd8d0f187907ee07b89df10ed04a65ff853b09c21ea4699847081ef0bfc52b800710ea10b419f82b70c8a1d1c39882d90e9626cc4dc873b01ee04a412c888f0f16091c54385cf02d207ec38d870b16e2232212cc0f7000e21d4216874b136604a44dd888709d21f7c43d80b1111a0cfc15b86450e8e1cc416c81ad05b6033c32683030cb22dc412c853710ae14b443f84910bd63092181c64d047609666d38884825303dc3ef887b000e21d421680b1111a0cfc15b86450e8e1cc416c81ad0e9626cc4dc873b0712222c12c888f0d7e17940948c3d1d22221212cc2b70f16091c543856f02d21e32094c00710ea19b435f86870bca221c1c08e0681ef001c43a833f056e10b43a387310fbe21ec058888d0c8a0b643a589b3137219644ea853b0a32222c443887f0f16223c35f81708163191419f82b70e8e1cc416d874b13661d243de873b0cc60c6c48c83030d061a1409480b104b2121420f80f688c70f2443f442d800e21d473681ba8147065c0514429877e1fb220bc1b11ac225f45e0410f821e0e8625e8bf0872713b4161863c86b713a428885130a9a1722167c01d1691093e0038875018e011c41c42498cbe198434641e98bfe0b3c2fe41e38c8a150c4d141df8a86215a0c0c3f70d2905ee23c84630999056e059879a822b0fdc6ed40f58356093c577409395de0af41d08a8b04ae31f2003c0f5012621fc447800706c221dc33482b1067a05d423d8857022a23cc5e887a70f6626e4397815b169e0b320adc1750d3e172c2a784e91456221208ac88b022a1ecc397815b003a05c45a78523082e270441c415b8f661cbc58f888c81cb070c2ab815a812703944458093111a00740038079103105c65a48559079212cc2568aa11849024e00381e301ca04543d9872f012605c45a7800716b605ea0b8c88b0b0621fc2ac83c9175e14540b88d130345024e07a80e503be024c43b895f0f8226cc23d811590ae358443f8819174a2212049c115110e0af4447865d111607a441c83370d06) (ReplayFast.packedGroup 6 0x28c41cd452f8a5e1a6c1c486cb1062060440b827f1d1a19043e988211066292c5b8898d143e1ecc3d485970b0e05540a6896d0f7a331c5738baa8a5f20c429788331496022c2e8853f104a17541e4855d000e067428a85398b062632297c69b07121b2c0c0c18117ba1aba28dc3f718c514662da800686472d2c61141e1937e19cc1b386c103c20c8c5db8c230c5e263c25689b089a309e444b8814899f115402c83f4862f190c58b41db896628b20ebc55b1be5075633785710d2500962a58537036206b40258cc9004a01944808b991255019632987f3129e242400e8053927213445a4404b8a9214dc5f78d6f105a249428486530f5a14bc79587ff09e2179c3d280d900a6187c0464025835a06c42a4854b0096019432281d709d2332401281db12020cac55c8583175d00960d8854b035a33242a4804b00ca009448081d505ab245c00341d5855e240429b8335062d00960d881ad03aa1fcc46380250e4a2842012c1b1035a1fcc412854b199214dc27486530a5a179c67a8531191a152402580650cba19140ea89b9004a1a7c34e8d6d067a0b5425e8b93099e181430383a8899f13a426780070a32141c42244cf866a133c26a4519845e3a7c1dc45098a9235bc1ec892489af127c26b4507855e2ac226bc9610f821c9439d8731055e19741a883211662257c53f84a50c3510862cc8a24848b0664003421f8032003c00b83b883fb335c5ad41db8cba0d2c646869f146e1f42025c5370096240c4928bef07b217942974065925a24d43f9890a80971a1c6644005865e357c002403b89e20ef200fc271065e25b41cb814d1a8a0e3c38b872f15da061c0018b8103b600fc1af4003800609c419583971a8a0e3c44b8187048a007c3e1872b0592135c53e401f830e1c740324003865635141388397029a00ec2e686e3030e0e3c37387190006012a002c91d0cc2163c3b1400380760cac0028003003e0b4439589610e3a1f040fe8d5f0a4d019610f8221003e108403240018002076a282c64b1aa913e61fb89da89eb067400344e58c2e38c4052c4590eda01fc05281cf94a6073a25fcb6d162112463c084858f4e381a241c4a5197911ee5de800688c73a74003443f94f6001a030c43f03860182218c4e90a790a7614e8006885b12cc2f6435589523472182c4a902a61dca12bc949174e29d20dbc2f9036e33d41b7828f074908365b2820d04ae14b20b4c84d0a8a05a442985910cc613940ba895a82d305a442641b7874e0eb41b889f082d3274c3d9872f02d2215440a86c105f2289c0038295169a3a641d64169885a20ec1a88669056e19140e88ae513a61e9c3d987310e7626e43978a7f11ce1fd41aa8c810f16289c25f85cf0dfa0c140b48709036d10b6004881481270bcc00482bd06c219cc57781ab1bc210b40498cf90b5627cc412442d801219cc577810309ea04ce15e882b08ba3b52049cc83052a06746f6843113b60bcc15e83610356024c5df8b9f074604cc00b810a885303146768868884712fc68f4415829a05543734413902e031c41b440b849a34a219dc92f0c9a17943088943028109ee497864d0bca15545b589f10c21099e42e823b818a224a0ddc545032205d479740c38186031c41240c3896e06ec06189c10cde19c420a40c3896e030c00e8b3f04ce234c0dd8ca91352001c46785c70a8a06442b985771476224c53680c708163c52061c1bb0476030a07bc27b1531032e2a280f681870cec063881b1852001c36283750186032c06389a90b8e15cc2bb841115de102e15f881d063a0ac44158807105a14e46b24375818e20c219dc4b704cd0c1e0cb839a847712dc11d8267818e091e462882a8477191416986c5096e001c11d8931125206440638d25085205c211dc007047624940c886a884770b4c063817112ee20b20ddc0c71bc620aa0bdc5d107ae1d7c3ad817b14e617fc04c844b0dae0d64332417b8b12166c67b8d1f0d19024e179809306c20af446f41518e4e273a09fc65704d9043e33983f7117103de0c88506800f21fc003888481472e443c94083860e1e9c5524007827e11740518839000e18e43178337063e223443b8c37058a1e6c0648818800f20e40518007063e21da003c0070ce605ea003c839021e028c07b8879000e21d43228337111a308c3498e3f095a08ec61e8c25110e15c42b98be30352020c6b2833d0f4e093c447410f814603dc43c810f111e1b040a8888c821f03dc43c810f11161b140bdc88d0146054619b81ba821f054442b800710ea1a6c2fb86c717a21e9c0878b2d110e001c43a8e7d17a1043e3c087310a9617440d8810e82a3054443b824702f617dc19d881882a305ec34d81511a9a099a19dcd4d07b2194c07b887915fa367402e82f90f3634e421183f31ba6116a133c3d9000e101c0b88aaf15221e6a0a8c00710ea05445ca824f8a7e099a0a8c53f0ba21a6c2fb86c70ce60bfc0e8817b0cfe028c07b8879000e21d4322887b0fbe0cf41ac835706ea221c2058c010f4e1ec43d787810ee21d9428d81e907aa0f5c2c1824f0eb21d7c34b84bd0e7e1b5c24e833b089a054426e440b8a7e174455284df01ee1f7c3d7876503d2160c53a424f963a11d4185830d135e04ec3f2824e86eb14fc2e8869b16161e9c3d7878113721d941ba8d3682f71a6c07b800710ea21ec3ef853702f6))) (q (q (ReplayFast.packedGroup 6 0xabc5708aed06a23304003883512aa207a0d9c5431c0d06ae2488bde833b1944026417b809a195c41541298caa0132058c4e10ba219243d387af0f0226e43b28d370366108c1eb817b0ebe1d6c391890d0bfa17fc22682848107059c04188310d8a02c450086928107013440d882b08ba0d4433485450105024e39889b91c7a1a7c0d68ea080eb37f45a94067804e207a026c04d103e2094094882d0792019c41885590125019e094882d07ee013403a80c3102a001c0338817103e05d47468275066619640ce87b3103a1c7c57781f90356061c2c18220835705d4026881f00ce01d40038129105a0fdc40b8e8d01862054199819d103a06ac15e8361104a0f244fc82470d5e18340058df102762d520ceca3f15d104a60ce81290d2e059e0b3882482530674026881f025220c43628ea88253160c27b807502ea17dc78c81a900ea001c033881704ea15240268825103e1ea43d789ed0eca380c2ff85cb0252283441a41298d3604a20cec075000e019c40b8189009a209440f86af095a19bc0ce85a70ae220c414f8275106a1c4c094419d8d5e19bc25689bf0d2620d436288311bee04a6144882a80eb2094026881f025220b403a88310d8a16e461686930cde1aba094c3f7079216fc6418c510d5e13ac3068e9f19e603861dd82c10c7901d60338e8d009a207c0ba84f7178e19643d9872f00ea160c1b9881d06c22f3c3578eba80eb05d40338e8d009a207c32c87a913da01d440e84f71d1a0ac45e386590f661cbc166407589ee205c3398361057a06ac5e786af01da2a8c03a84df178e110a06ec5951841019e033882516a21abc12340938d8a2d2455086ae80cf013440f8093103a0bcc416819d106a19a4412806714062bdc1148129035a06fc06e87d500aa038441882a30abe00d40fb40e19b4220ac3c1845d01c21f3c368412994060bcc57b82e905ce0b043ea8055047a20c4415812901c2001c01a81e6847b0a8c2af8dbe84532a0c4154067904a013440f82f30542016c03381c30aae07d2033c04d103e067441282291062016c150807d0126207441a8669105a0bcc0ba882b1bb2059c3bb8795047a160c2ca800719b61a5c25684cd01be1f540cd8066847b17442a28bfd0bfa05fc26981ed0d3a26dc2b642298d8a0a94719419d809a207c1798cfa825320ac1778a82809b05d401388350cda04a440e8377057a09b4418819d105a06a42a287b30f5225b439789ed0e2a001c1868bcf17ca1abc11e8ebb01da2054551899508be2a544708075102e33c4026419d825220740138835033a316c40a419d84da20c4094881d02ea054c1948229143e099413f8279102e001c0ce8eb9177e1aba114c26d106208a4746426d804e20d4094881d06ee19b435f86b50bc609b441686af169109b6013883506ee1ad42e586b718ce0af41c4817517fe14ec27088250f4e1ea43c089ed0a3a06b471b8acd02860bf41488a5d0abe126c0bf8afe82530c5401388350cda05d41808815096e0d0432c833b0f660afc3978a9f063620c4136882d0376001c4d48abd0b06117c094852484db0c04013833b106a19b4136845d10550d0601388350452205c7468549106220b435f8d0486772b4c40a431b906a1afc7778d050d76001a180c2b1062a05d418088070453009c41a866d045220c429f854503862094416880319262a9a114c537004e20d433686bf045220b429d8825128a24bc677837e8453009c41a86bf0cda0e242d8822916910c060a98027106a1f4c410881706023a342a4854310622094416833b07c10c0618a8659143e25e43d9826b0686209a11ecb2f1d55052e50183a481cb039425f412582960d02058c5030d29025e15b833f0636198c058839100c6025c27e8301024a08f444d44fd8e761eec7a3448d97fe1ea44f687b30e5e14ec0c883270a8108a611486ae890315342d9860e8677179435f8e910cda154c4b1833b0b6e2a8a1fdc55314550d361ec88248417082c09e42698b4e16dc20d41338f4e26e432e8dbd069a1202013c027104a04cc0b3c66f07f504ce0138133106200745a98027026620c400e8e20804f20cc0458027102e150c594808b1066009c0b38269102e20b42a186410cb21ea44f687b30e5e1f4c27e832b0a8109a64168641178e1fb20b3c8330116009c40b85430c8219643d487bd0cba04cc4188a4b04d22eac2c1849d1e2611c47088824804f20cc32e8027105a292c099883102ce206c789882b1a4a127434287c712da195c2ad8aa10a5e16cc55184af091a3c0c40a8ec1103a325c693833d10cd14be2ad882b0a2a34940bf849d17a9059e32e808b1b0a0abc54287250595009e41581670b3a022c29d86410fa6208422e832b0cb2077c3d982b505661cbc29780270d9d14be3e9864110420cac045853b03be0ac440e86590f52167c00387ed195638ec40a849d1921059e045853b0cba190429e895a8267022c2e8853f026620cc297882d0b2215bc0e8853d02cd15be34d881704fe1d340c741338aee022c099881d068a15ba2bccc83000d15be32088f2826715dc2fb808b0d360e24339856f0266206a297c5f70a5d15de2bb881b0cba20cc334881d0cb617dc34d838902671b2c09989df0d2a15cc3574577811614fc55287a70696093c415456f8c820d2c479453d865e0c6c1988c8a8737117423083bb07b6) (ReplayFast.packedGroup 6 0x10ca008c1750a7619643d489ed0f661cbc3d387810e620be415784f71826001c09b8291049600440d68ec507490a4629d824d82fe28ea008c6c105f2031427b824b035a1f9420083870466117449185830b861a3c064801108e1092e0f681ef00ba158209bc2f90d8a2d7c2dc83a5075a008c52781368157092c12688e6813f04c4786406b9036032404f8899103601ac42c80ab114e03ac4508d23050b05d429d82578cb21ea42548199866e38ea075c55d1c5d02ae0358859013e227c3f18899103605d4063883b015638e45a888a10a7619643d987a90e5e27b407585230a8222441998007018239bc57540eb8a7620ec42c817f0322001c1c282a4815705d44628d2511420efc29d84e10cb21ecc3d4872f13da13fc2c18ebb11223bd459b406b813e227c44c806b03323492035c81b113e226405580eb114e095c450818d018e027c71c866f107635843d9872f01820b4429182cd12361f641948891055a001c449820100d5095e0f188c5171a38e2075c09f113e117444c881b1ac21ecc3d4872f0f7a03ac45081e3146a095c0bf8c5c81d738ac63c40ab903602ac06087d88157027c44a87e31132227c40d80ab0c9e22a46b087b30f521cbc3de8199167203ac453840d05d6246c449800705d23144450419982ea0b92075cb39018e127441d8337175502ae075809f113e226440d829107c606644628559093a031c452883b18021ecc3d4872f1236001c62888a7015638ea0ccc89901d60a441f1809f114206340cc8223114e39346b087b31c561cbc5ad8c7e8333063404f8543113e206c0ba81990cb21f8c1424199813e226427989131c4a38e40cc883a8523027c44c817505220b961df83c9114206343f6429191320fb444f881b013e150c22e80c710760a442458425003212ec2798c37054b224477a83188523349444f4199914e38ac6b040eb813e226444f881b05ca0fa406087d901d62ce414840eb91320fa404f82e5112a1f8c44f881b054a193c45480c701d620ec23a8d6109121ecc39782eb1236224c00382e91142066456242e983a213dc715856310da229a152c09f05ca227c40d829181d626f204fc89f08ba226440d87ef019203ac40d889f113209f442c86531b3a1f8c0ba87d90076027c29b85530a9e229445081a9031a0a163d987a90e5e27b42a08285114e0cd4055428588ba031c61b883b0a462242055c321066e31fa04fc81b113e226413e885908ba1fbc06c865307b205d41f883f30a5614c42ec83c9035a39dc12f88a1011a115404f80ab114a06a43d987171dc60a06118800684fb194c6ce83d900ba155c1e38aaf141109ce062886910c6036c5d280c9028a33f4535426d818a21a4704885a848f1744042402b8cfe00ac4414229818e22746c2418b8a86191432c818b0452091c13687a7056e1cc4570833d010a172c13980c711b6214a139c66d0d823d2c653884a84db091c3d387311982391a123c7b30e5e091a114c1b10f4e1cc471e87b30e5e08a442a8247863e25ba114c0c7031706c43d387311c7a20d40c588150f4e1cc4660881f194e236c41941fb87620ed428f418b8f4e1cc4660881f0c8a150c4ac883303160adc3d3873115c20cf404285cb0cda1b047a5882a83171e9c39881b11c7a20d203dc27504e601ea079c0b301e50346068818a83c703244f2418b9a6a144a068c5ad0b823282057cbdf16421e1a04ac4f7118e23544698a67175d02160d885430c8a07ec11487811372078c5ef8521133218841ea80cf03162fc425e869d010a290449a4085812a19142a181b104521e0429083d503f62664067818b03c618844dc8bf1097a1a740428a4111ad0216114878103c6188432289b903f6062c5f884bd0d3a06c42a189990c4a021429083d70ebe1bec06880af019e0f5470387b30e5e26f4064864f12161e8c4038a11005623141e4817f030e250425681ab958a001a0c5c1fb0362150c11487811332078c32285211c0e1ebc3b287b30e2e1cbc0c5812d0082137c5ef8925120228440bf8d9f035624a2114c5430909062e0fd8543031502562a181fb012a062e248894c812b06c42a18645012a369429040958a86191432c818b0f661c5c04a41fb8a8619145d8418b8a86191458a876e812b0f5c3af834900820d1c36b8543084e025413e87cd067e19146d281b10a8607740bf808503c62f7c70384df09ce1e9c3d787310eca062c0fd84dd097a2fc449289291b3e24020fdc3d70eb20ec41c4849d04521bb425384a503ce08f41fb88b50a3607ec494844510a108f649588c5121108a624e847f093e12840f381fb127a242470b8bae83f70fdc61d869683cf031c42641ab8a86062c12082810dae1d7c1eb418b8c020f5c226875f0dca07ea042c543010a06ac41640a78f7a0432042c08510661f4c41081b10a86191432c87a70f661ea43c0872f0e2e1ef40f185210c420f540538831043a120c0c581b3963e322a053c1d1014e2092042c1b10a86074432280850e6e1cc437887a717be1484600882d07aa209441880a78ab2017a042c2af03661e9c3d9878112da1cbc5ef882d03ce20740538e05000e189c0428831132a2052053c1b30f661cbc3d3878117be20b40f3881d03c618844dc82af15c2191419e82d303a20bec40f80a7106a20ac1d0869c814f1b045ee83a7074a0c8c3f080a683cf)) (q (ReplayFast.packedGroup 6 0x3c8a0bec83f13a61ecc39780150839008641f89d30f661cbc00a8a9f107a0084767401582fe17541a78855002a05f44e987a90f7a1ecc39784f70a8a23bc428827b10a62274734868284f719b413d434f802a05f441f89d30f521ef4044883d1ca2214c01085c5109a1514428417d8a6e05fc2c184fb1446213200ac9d30f661cbc1a782ad002a2274165401582fa20dc2e3834f0c76005441f8b8b107a0b143da84ff167e14764ef851d184513fe5c5883d0cfe158c1c58828869f05f441b8465107e274c3d489ed0b860cac44e8e5509361214426834f136a0e2c27f45c38b86182c41d45c9913a15b472a45c382fa005441b80c5067513fe26f81a59d76160c6ab84fe82fb05fc0e881a480430c3c2508563022d005641f89d30f661c5c39784f10b9220dc2f3883d05860054428854b04fe0084530820102fa06b40ee81a58b9e23ba010c83f0b9220dc4e987b30e5e29840bf85c9106e0054428854b107e179c41e8245109a06942328020834b274c3d487bd13da214c44e8edc804312145ed4015907e172441b85e7107a274c3d489ed0f661cbc3eb85fd02fe00542e28245113a21342a48540802b17f40b6883f0b9220dc2f3883d058613c400a89d30f661cbc01081a50b862e042a689e1067a20ec45989d70caa0fe433e8ad48bfb20fc2e4883713a61ecc3978a61107e172441b85e7107a0b0c27889d30f661cbc2e28201113a05f40e3883b182a23bc2f6c519128d179e4e987b30e5e2a7c0bf8c2f0bab21342e7c8031089172642583c71089171e41d80c510291716180867f08fa0e2c75d45c384e232d44e945c188ba1fba2dfc55700ba0f1c6ce8a08892f37bc59286771789125605a889c891f12e417a899b043905360a6815512211196329884a84f70074180827a870711946ed436593a61e9c398833d06c22e8441d4363810a0e0c5fe430385ea10fc67a836905160e9209dc7270599041e19b8815016b02d419b8bb9066a0d8c1f08c7913a61e9c4dc87310b5a05d419e836711ce0b6c01581ad019e19745ac884b097a117409d40b5816a0cdc5dc83350612080406480c10f6902d619b8bb9066a02d433e8107060611d406487b4860702d424b8495066e2ee419a836307c231e44e987a70e6216b40ba833d06ce239c16d802b035a033c32e884b02770c0c5d981b1104620da05ac0b5066e2ee419a89cd02160d9409d884b08ba032423b87b50c5211d21b1c33717720cd467a815903fe0d8c184848f02160b14523830b0d4a18a45c9884a891f2ee419a8cf503fe0d8c18483370cfa123c23a8231109516ee1f082bd1cf116e63428a7d0d12197c37982c88083010462188008b6b2c3430941ab848a06aa097c12f098516be1978af2868f0d241a382af1136264c37445ad855e31e22cdc76b1c3e092223dc51908f6143401a89e4800b1f3400241f583ea34bc153891e83eb0e9c6e78d2e839f073c0fa459382ee21ba2c7c3750869162623689488a3b0dd408b42138cde1472017c9691491001e017800681a30344003407580ea001a0f0c21303c1075e0eb80068b0f338c003400d801a001a106c2130419026e04d80068187084c061435b84260d6a082c105000d16166f680068043084c010457f9786001a07fc0ff000d03b60768006806700cc00345779d3e001a10bc217000d15be6a38006861f0c3c003456d8c4e001a154c2130551158e381800685c70b8c00345618b8a001a14bc297000d0fe610983f88017084c005453d8f42001a297cb0f000d11b623680068a432994003451d9bfa001a25cc4b9000d11f623e80068a371c84003450384263bf227ece01000d1106220800685cb0b94003422b8456001a27ccca5000d13ce5fc800689cf2d1400344d39e0a001a25fcaeb000d129e684800689433ae4003449b9472001a248cb2f000d12164408006851b0a34003448398a2001a228c21308a111fe4c58006845f08bc00342038406001a23acbe5000d115657a8006889b084c5484445969a001a219c955000d109e6798006884b29a4003440d94c6001a200cc0f000d0fce52a800687d330b400343e397ae001a1f0ca07000d0ef61098b6487432f3c00343878e0a001a1c2c21313d501a60348006844b0894003428b8516001a038c21300e10816102800686ff084c2e4422d845a001a1bac5af000d0d0e2d68006840308040034295852a001a0d1c2130345083e109820e8683260c0034235846a001a191c5c1000d0c6e2e18006834b084c0d242338466001a11cc239000d0c662dd8006860316e400342e98b7e001a0cdc19b000d06560ca80068343068400342998532001a14dc29b000d0a161b08ba882ef20c41748285127a20c400988d3060224a409b867305fe05dc09e8696850b0dd44288285106224c4075890686030c64418831b117a0ac41808806863732b4483431990620ba61748906860322f41ba831f10a10bbe13085ee85d309f449442e589e61bfa152cb7315250a4600988d2841713e4003413d896e12b4259867301462d7c347813d002a0b0c1058018827b031406480c119ca11bc3ec8c7107720ef409e899f142e26f209ec2f9018a18bc329813d0a7e1f946c28a3b066605fc0038513052a092a0ffc1ff000d08c622e8d25018220a41db40a381462a6a09bc6c1036d00be11888e7067a11046078161005e) (q (ReplayFast.packedGroup 6 0xa5417180a1080233d436381ff0cf2291c18484750c5e0b144e687b50d7a01440cd825f03d902861b386c6813f005440a800910760274428802102d220f40e8884d0a8a274c3d489ed0f661cbc09b88551096117409e8d6904620644290809d10a20084426854513a600541c488410fae02c204ec015034a0a7405088550246045c41e89d30f521ef40d78837013e02ac41d810305e600241d08c2b02ca04d40df81630bea027405480b50b06041c54940b58472079430940ab902a0abc09189d30f661cbc00a80b50595027e08b883d002a247c04789d30f4e1cc41b0883b0142215409186410266027c3eb865d13720cf434f80ab0cfe008442687a90f7a21043c78495102906be0d7883b0246008442689d30f661cbc00a8815016a26220d7c1d1002a069414e8117107a07240d783610746076c3148aef070e2b0c67a816483b70af41b08deb14a22b0c18480b915ad072600a8117107a0d840d2829d035e3ac41d181c919ea20520d7c01505ea20520d2c9d30f52008442687b30e5e048c0bec7bd1b15045e08b8123802a214c36281230d261a542d3838a8247005442986c50cde393c1c58d58822f1f5c42089d30f661cbc3d487bd004221340508855019b190419082b116b6257c27d81de8143212c00a89d30f4e1cc422e80cd106e028419e836706da20f441d8645056e05f457080cf0fde2112050c117004221344e987a70f0200543618def0c9e1ad42e5831707aa2f2c0d28bc51436114c15380cd106e1ea44f688ef18ae283c2c183bf03b61864429856519aa0fb40508586822f18c408b85e507f6211208bc66d10a619e400a86c30c9e2f2c0d28bc5019a20dc010884d13a61ea44f68cd5108a0c6414e857f1555033632780150d860334091864302fa21145e581a5178a045c227808700fa268455585da834b193c72f4123819a0054151864f0d8617942aa8e91024638c40e18497107619140bec9d30f4e1cc400a833d06ce0db441e8cb110750336327845d019e11dc00a86c30c9e033c0668bcb098a13245e28845022f157c6a0844f15020fd402d808c819b0054151864f0d86274c3d38731067a0d9c4f7836d107a20ec15b864505b206b406684c50d62045c09183dd1379048e00a82a30aaa38c44a78bc4822f157c6ae40cd8c9e26aa010c0cd10a6008408b817c80430694066885307ee274c3d787650f661c5c39787a71372005442087d70ad216ac0f5857d0406214442283c916a227e430688370c8614fc0bf827503ba06bc010883b053e002c42a8aed0ba220f4300842306ca0af461a81231769080e06688530b560fdc00a86c50d2507ae42284eb019a214c1fb85ab0b02172c0d289d30f661cbc00a8b5113f220dc042883b15da2bbc41e41a5819a214c1fb801504160ba421985790d8a0e2c27581a5051607ac11285810be608620d2c015019a214c17483f70af20e2c275857704061ed41dd81a5106e10cc42a820b0d8a214410c82471076212c32b82c1173508664fc884483d7033442983f70af20e2c560860c834b033442983f70af20e2c5a888448267274c3d389b9002a0cf41b38b5910a903360668844826332bc10082c31cf62dd414d8232819b033440a83c913a61ecc39780c901822c7c3da883d048a06ac10088e30b1103364e987a9108a212c462849d066a38ea010c1ad03621194274854f0a590056010884d002a20fc06687d70919033641f89d30f5227b43d9872f0042213400a84e10a762cf441e80cd10a615b4242851d0d9633c441d8a1102fe23bc25f81170349033641f89d30f521ef43d9872f0042213400a853b10821f5c195880705a21b4c31182b51aee1d9a010c0150c86008406685830a320ba442888530a7e227475e40cd826220f441f80cd1076274c3d9872f0042284415782cb02fe0cac44e84a108de18341c54131907e02244e940cd819a07ac42a8021107e13dc00a864310821f5c4e987a70f661ea404489b912da1cbc3de883d061e214c44e8e510cba2eac168813102fe2144099850f0ab620da0f5c855004220fc27b80150c8621043eb84eb13a61e9c3d987a9011226e44b6872f0f7a086441e8ebb10a62274728865d175604c4428813303d620da099c41f1a7a1e242d1856b0d3e35143aa40cd804220fc066863109da274c3d9872f167a20f409987b50192205210cc49d07160cac71d413386ee02da066c57713a61ecc3978b3d107a3044230846d084e118425380cc8263274c3d487bd0f6625b43d389b9004220fc00a864310821f5c42a830f10a634fc728865d02662eac546859718ea127c098811d0e8907ae2698844824f190c29f827909b10086010885109ee049c0be849d03d6214c1c58c9d09d62ebc42241eb907e274c3d487bd0f661cbc4b687a70f020c9c00a864310821f5c6af8d510d0a29f43448621159e168410c86ed071e1df4205841482fb2114462884a824f00542a18845106e03ac40a4021907e09e400a853f13a61ebc3b281270c0217440104127907e0c9c13c84db0ef9008641f89d30f6625b4193811d09a207ac13c877d024e005439787d70ba6008441b85a915da0d7a010c0eb1089005641f8015004205fc0c885d480430c9c79389d2802b0084426883f13a61ecc3978015153e20f423287a913da05f442985c5090a21442a282cd055a189422385010716) (ReplayFast.packedGroup 6 0x4ee0d280370a86012c09d8182834b14dc00685430096044c27482d514ea160c401817f0cba0cd45e986828307231c0b788028277003409d882480971524492800d0a92060c499865d120619042a185370ca60f64416804b034a2e940d689bd0fa22284067873916750696006845d080e1fbc4d6818f972e13c46ee41838a86152449286530a12240c29b882d009611742038d9d155e19c401d8bbb0f490196258801480730af46054037801a15242a18037031e00941a580390ca60194481845d0fde259413180cf097a2e5c16b89a70e6a22e43e78b89126605c45ed823080cb003401b818f0072152c2a181d100ca228c4834065801a150c2748037031e00e4329853703a201941ec818280cb13a4329800d03a2017c4848065127216c41ca83cf0bb23a5c5c385290b69017e75f8015018e009a01cc54b0a92150c29b8901124a13a44948b9914ea0b5449585831ca500de2a585490a8614dc01b890112522494274803912560cac1e48a7505aa160c138805f154216cc6c48305129605ae257801480bf0f245b7845f1542362201cc5430a9200dc492854b1732240201bc5430caa152c2a4853700be19fc01b83f7034a2fd40328939072a05ac01c8d3919d60e0a0d2c5430a962e6201bc655120624c41e58289121e088c01b840e80bf150c2a4805f1206117451e882c80bf150c29b81d108ba06941ec8a3d00bd069600685430a6e2fd448481a509d2074430e88b1057a27846b288b30cfa30620d2c4e9036a003428c85ed048a27a42bb817f19d6359473d88b10562135424e82311049063e2a485430a6e074444c889f1142194c1ec84e90307176450a41138a96150c29b81d10ec2060c274892910620f2453a8d250ade044c28141838a8607442a58b990ec1024e31686370cd2024a09dc13b027a150c44c890102fb0bd406d8a43151d05a608884ba827b209409e882512de25843e081658856029a0b1c33512dd051619a8b80827704ec44c8825154a1ecc397896f027b0cdc053413b904a2a943d487bd027622c40198b30827720947048900826b1e9c099c3510d41048e2a28b02822f0f3423141138a9e194c1ec88bb0861043617587b31ac1041e29d854310d5040e13c83270ea2287a061c33d1cc902ae02e855f12c6194c1ec80c31e6a2372050c05701e637d204ec295075900ce25480a680570dd4551400d801a20d2010c3f70af100360158941001a21cc01082d3006624d42a4809d0022262439387a9161502760068873006624d40158941042e007449f8549031a00841698b0b0f5227b43d9871706c61cbc48580a1125900ce0158941001a21cc1fb8107013a007449f854b002202ac2bc8103002a36c446b831f118200cc060842680230c9c0084107921600344398021020e2e0439586db005625041e481e3044604342d585bd1b5d043601089f9175e06c42a1821d127d041e015894105d2242c1e481e3090615dc661410380420e245c5830f118100ae00688730056008415589ca8187194c2df400d820604344a081070f661cbc089811707120034008c33301860052006c0a71216044c18f88c1021a250408387b30e5e045c14a80210022017414a82f90aae14840068b570f46070467a80f2822f008446b8b3f0f6e085a089c1070f661cbc086894100420abc4c88113167e085a083c02105a62c2c29d8106822704344a08021055e085c6428545100d04360818113014d041e496827d1215040e4098934804320d40108873018a22a2069cbed0aa2070c2748655154e2afc1cd40b58562198c21040ab87ee12dc2bc40a7818e0052010c021002a031c41a409f866e1c9c053409d87ee1a545ee8db0804322a40108941013a24fc00e80ab126a027c10b40ab915200844a0809d127e16c41678db109d62ebc485409d915200844a0809d06520c7c19988d7118212e441a409d82ea152c32c87a913da1ecc39788a9004225040558935013a06340288cdf106a12e459f8b66815702ac05488d6815700844a083f702ea152c32c87b30e2e1c7c397811101562ba413a8187132e087446082ad035a0d84577883503f20bd411082e701fa160c0698df0815705d4010894105d2242c496883513f20bd40a240a982ea152c32c87b312da2652010c8f91022272c19b87b30f521cbc3de810d095202a446b883513961ea43de87b30e5e0cdc03680210d0a061c460865b07c20e1c67a40a993961ecc4b680a904d636d2054c33713961ecc4b68eb70f521ef447c88110e5e34f424c84a30dbe1d742e68391025602a425485b8815312ac6fd40058b5e34c41388004813f027c4a089cb0f661ea4397817c813f15242ba801502ea007432c896b0f661a543978db100a2169c4ef409d831215242ca8275086e395c3cc85ff031e16540c487b30f521c5c4f68ee3199a333c0c185df03710146011818d0a4500861928a1c802b0084426809d10a215144e987a913da1ecc397801500a220dc477809f144e3754402883d10a6078442280a11095027e04f8814814311744b28407091235a204fc02100a223bc4e987b30e5e00540508853013e20ec25c837310790286010805111de20dc426809d10a2274c3d489ed0b22110c312813a813f014441b89d3004239f44264051813a2144010884d13a61ecc397801502d220f440a800905f220ec04f88531632))))) (q (q (q (ReplayFast.packedGroup 6 0x34643c886951a8236021f0c6c51a320f842db85a718310f8636286930d3219bc2598c1887ab12b460c43cd8d8a337c2c189df1a19014e1fb80530b62153451985e116850f2e17c815d07590f1e2a98d5c87370bcc1518c3e872b1b145a4401580d200521c3c4bd019e29ba1bcc81f04030de41c388d50402391c1c788cf09d2234c5d788c6871f05d42a48d74871715247158aa484030de41c388d502ea160c1c582010cb6256c46685491a0e3492100c201071710bc1bc83871c8e05a44668b97118d08062c18379070e2354469838b119e14642d985a5030e30e472384a9119a07f422f8653040208c21c5c38711aa152450c438791a600741c38b49119e15240c6869502ea19cc45582b11af90e1e469801d096612b46548c0d0d250e0e2a68baf16850e060ba854b0cb21ea446187eb11aa027c72343798a9605d4797817511861fac1bc88d516e21ea41bdc09f014d0de60c688cf030e05fc17488ed118d0c460c689731ae508061c988aa80b70fc41f5805b08b50406100821902020c421bbc8610b1e1a4a1b9c4790287050c1af437185962ea21b7c17f032213cc14b81c10a2d066e0ca819b0f7d0bbe19582ef0651048616c832682230b6404640cd8f661ea439787bd019901c6088807080df0444037410b8222042a084c11102110056090801482af055c00a406980d2005208fc11f0029046e08d801482bf057c00a415d82ba00521b6c4b7002902fe05f801486cf12d400a41018202005207dc0fb00290d9634d86ca86c31a6c363435f8d3613321a7c69b0be90cfe34d85f0801b1af4006432b8d660032194c6b700190c9e35a800c864b1ae400643198bd6003218bc4c700190c561bc800c86270dec006430f86e20032182c36f00190b9e262800c85bf0d9c00642db86da003216cc5e900190b5e2f1800c85a3179400642cb86ee003215bc6c300190ad635f800c854b1b04006429f8c9a0032147c67700190a2e33a800c8513193c006427b8ca20032139c6790019040e2fb810282770b0409d426b85ea09ca121c331060901ee121807a80c30314030409b852a026a132c54d13c104c6122813084c70ebc4a840dd8a8e0372129c4e90901032e2ca80ca846f0cd411b403795c600da11fc6430fd908f60dc897a845f06e456842258cfa119a0a4c67b029108862a1850881cb0bcc07242198586158210bc4eb171908260dc8c1481f319bc07c418389d6060a102c5591995075e28c81d681fb0bd407e41d38caa31120cec6531b39050632b8bea81f316ac3e4402b8056009c00688210fa612b40ba819d103605041748301105a20c40d485450f662e2c07c8c8a8283009c006819d10363aec516881d03a620c2015c02b02822a8c18d84b30d22007440e8027106200340ce881b03a72e2c2a2853f1d1a14f441641418282009c006414186ea00ac0e980130bc600741c4881d033a206c5c585370702094c0a0882d03ae205a0e9c81d033a206c5c5854b103a067440d8825102e2e2c5a88545105900ae015856d01da2a8c1ba8ebb13be00540a9820506ea06e40ba838900261b2c2b1853f143e25e4132833d04120c24206807d021503b625980ec805726a4248802a83730c9c19481b9062a322a0dcc329014d06de00a822f0e01000615783890002003401b834b1c0e1be43d9896d03a628dc64b85c903723924495847d045e0e2c1188dc880030e240008217036e0cac2e481b91a7506de0db8d8483b3029c41641b78002193410c818d055e076441682cb12c21d2c0db839684330abc32282c915a21c942a480250e620b7406789250a1226f210bc1d1170600141938b8e80030abc32282d303a215342748687042a06b410b8271030e381419383ef0e4a1cac4b081550e621b6c3a58cbb18061b8c37b8000842f1a1c2f2854d0a320b5402585ec841f132c7708087041e0c4a10ac409116500fe2a684eb0bc214b201ec03d007e2f043f14209846a0f8c119803100dd080e56e82d9047e10520fcc6430a8609c450f41eb936630020f2c2710a9613620f0c995013e1d220efc54502ea0c9c16f865883b71ecc3e38b1b0cb1072632c81bf8f661ea439789ed0a8106de0a980a6829308140a4413782ea198c15883b281e709f449240c79206031c00a8009114206dc15782f901e624c41518d9b02fe2ac2079c05d0012228417c85f7026e03cc67a8507051e2672079c05d0012228415782f901e603243d282cb14a6258414a87c1054906de0068903036e002445086c3019203046c287a50ea20f1c49241378a6e00244508d85147606fc006813712660cd41908337117200541b38440837f0024450855718021ebc3b287a70e6205fc29b805d05f2174410a829503da001e0d687e5000d043e31a8b2a800b0c9c002406398761a4a002c00504e20e2403188b9021e24ec01b85430a962fbc32685e50d7e1acc1298c23091230ea031c645056e062c031833f0e8e1cc416d80cf120617044924005900223a4499832f000a25845c040058e961f0400241b9802200742ee83150ea506be10480ac834b12b41674183868615da09dc07701bd012e74b85b5170d011673b8580806f00dc29b85430a92152c0258183027606945fa89090d8a24e42d88053079e17844f18044834b13a41e48a75034a06bc49c892b172e08f20d7cb991279069661d8e171279) (ReplayFast.packedGroup 6 0x20b400081d9000a24cc4748801029e11bc4924001800a24cc0ec886b000210ac3e089b3154a35844818221124a050c2e0818f006d0006000886b000a24cc0ec88e91002027c4168931056e009403c88a0804b240c00088e9000a24cc0ec886b1002027c49882b708c6009414e80471bfe062c19e88b908c209cc4c78326808f0adc2a983c71c62111a000c86b03b2001449988e91002233c000842b05d61f1a000c8e902ea001449981d9066e21ac46788011206249441684a9000209ec06d8ced174a26ac1108d61097a076c1f887a90f621cbc3de87711a7a1a141aa841904910006467880111d20014499886b03b2078449888a1008e041c000409f9d26027c3d44103818a20b202fc0051266017c4674025800a24cc0ba81450e4a1c9c48187310f5219646b08025124a340c2e040f585960e82079c1ff02360c22031c3a7061e0fca018c1b9182e3a4a002c031003a001449840318062233c33f801712d6001468c8062800b20b400288a103ce00c4467882d015203144354005905a079c07a8031119e0014435882d02ea054c481810301e503d601888cf03b20c6c00e8931015221ac41681e90062233c0ec831b003a24c4054886b105a240c07a8031119e0abc0dc880683d3031445040f58a7e03ca018c0f50d8a0a9449881d900620ccc416822711420abc4928135055621aa09acbd112a6265a018c0f50d8a24c4152882d04a221ac00488a1124a00c445c8ae504fa11bc22e8134806303d4152882d04a221ac00488a1124a07643628931100219cc23780ed0f4e1ebc3b2846d052a0e2429f85d1049e0cf41ac8357080207a40b08cf50b0607fc018425181ea07643628931054a2f443d9872f04a222e41588b3684a303d43628931054a12e44508247124a0d144814227926200244358bd10f661cbc57688b91c1224920a8c5730ae228aa080c2c3020103d61e180f5090220b417c8925063611e44988c3b054611f4113410f85be0c9a07ac82d10d6114c18d848102ea24ec45082f502a2058467a8a030cb20e943d982510e5e043c57680f51171054617a870f074e22e416d815115d91206008831b87860dd418d8d191d0908760d8821c88a72fbc08381ca8787114c1e1447d8abe032402e838488f3002445082ab855611be600846d84fa240a234c2d70c210f0e2338e8509661a4431984710786240a233c6711c1911964a18f2088c7172c04282d088c309cc192832705123b8221fcabb01f602320a5c43f02ae057c1f9814a8627057c04642a185420fba0aac27306260552204c273062a102211ac36d0d2d055607d830c803f02640aa84bd00661372001c96d0dea09c438b80031c82007a018c235046600c403744538cde1a4a227c2db04f60c9a213c2b50d250f4623483d119d639c2070c4eb048a15dc0708426888f0a7c16883ef07c61092221c0c5114d110677688be88430b441934045853e0c6414580450a690a6e16d82f50842058414d83a288670a9c15b83aa884b0b4415b83268843245431d8909147a24aa028c17512ba0142204c1ff06150aee484854b10e2151449980eb1065042e00488a7014e042c14a82a3066624f46c28545126603ac484410b874620cc0ae80c10782058467a81590586081c1848b750cfa042a134c1750cb21ecc39780091422229a115c1751266196400b880d037e23540c8829502fe05d432c88331212074446a88f5101a248c00482f91b36155c45380b11279005e00b880d126606e4419822b1b0a229c13480c510e109a63208659037206340df422b90660e242a4853b0a8a21c44848291004f02ac4954017804e240c1c4801704560a4211ec36d0d2908ae1c4801d021a00741138268821b1a4c34c8d190cde12cc20d40178c820e242fb81a903be0d9420f810d06da08ac34a84250d323464337884f0636005a086c0890045009e01382bb047a04321a2c0c9028625940ce865316fe00ec03b423d814e054c3208345047a11740dc80c5147a195c06d853b12f20cf45d6423d814e054c1a2806b03720d2c6c2823d0a76033c2e043458712029c0dc8345113e0d2c6c28c970a8a1d2414887270f6e15b21a2c8e50ffa19040628431081221a2086c92505760e240f38421037223a4400810d10d60314450834b1b0a325c3a887490ada1c9c07342bb857622e40f3815318c90aee320838905760d145ff8d5b10d210860a183d90ca63cd21a2c641057610841a287b312da3264053443197fe356c211cba510d110863f3885b072306e40c68d5b0a9206fa15dc0c5014e0aec3208e9502a60e444bc87490a761c9c13e8b3d116d107e33980ed13be34641ba841a883b09f40b84415972e050a206c909125609f4419440985d61eca203c13d11310de61bc885c87f70cbc1f8c9570cb10d3e0428c7a84c309841a781cf00ae0fbe187830501190fb62aa81c303dd0fae13d82db06510f8e14f8631051e0a2c10f852a83971b14071829f12d60b44193832b061e0c1416d8943011a0f8c34a86930912169c007821f002e006401d852b0a6a15540e543e38b6e114c30a43e189e22eea071c3e10d8a34641f184b301c61a4c2d38d89028717040a1896481c71b141f083e30966346452d85530c6218a4339866f1a1a3a1410f8017001e0064298852b04be0fac0e582a30f72170413e80e287d71b1403c808287c7)) (q (ReplayFast.packedGroup 6 0x31c0bb800100e600bc08c80c383220ad44b58209045e258429d874b01860942079c9d9041101ce053881f014e0004039802f018e074407981df0b2503ce1b6896b056a1a442c185b70b4e2a8c6ef829f05a20cac173882a80e700bc063800100e605dc079814f025f20cc2cf81931036377c168812f1049064e58c82af10421f4c4b08c1f0e961f04252849f1a6221920a7c0c7000200bc0398177004e03ca088c0c51131009e088880d091a009c484411182320abc0198c1e820f099c2cf804901eb03d44634073805e00040ef800111aa151411b402f818e0004039896b005e053c0bb8301056a04440838bff09f21ecc011896d1cda0464015410782ee0ad44b58106829f00bc03980c7029e04644b5802a829f00bc0a78073000219fc4dd87b312da39b40a9826f0f4e1cc432282d303720abc01e8cdd1a02096437383fd07fe19ac1d9414f80e60764017c073018e00bc40f81d104ce321c0bb830113ba25ac16984f908ce1a44259843505ae056c30a845900fa259c19383250512132a017c81f18be031c0e880010a8a2334133802f1156046e18f8d84805f000406381d1023606a43d3873100e603244b580ed055e117414481d10236284c10c8475180e0b9c19e802e824b0bdc0e18e73033607ca04cc375029101ce07980c7000201cc41984430372103404bc53b1b090246053883280e703cc0638001029e01cc0bb853b05a20a640e8809910421f4c4128097032614ec1688537024a160c2c5859d09f6184c104844912c21f040484097813220940bb853b05a2025c0c9c81b025f070c299882a812f1f4c41081d1012e322a04cc177053202640534091895219141988d5114fa1bb43b480910eea0d54261812f1a020d244e140918662054c254896d0dbe2f341cb80910dd104961988243049e1f1c4b686df179a3404120889b0662054c2548090813304640ba8331095205dc29d82d10a6e0b4c15780990b06162c2ce84fb0c26082422487250e5a258439887710e961f0401e8d011aa204140c9409992fe008c13982d302ee0b4414f81d10486093c3dd87c70f8a0414398896d0ee200f45e6833d068e003404c812483271bb43b1876904063c1a08cc0c500d5041646c827d11c901ce03987d3104205d40dc86590f661ea40df872f0f7a0882039c1930b3a162c03980a68123024408c40738662054c0ed896d072e2f34120872f095205dc0e881750cb21ea43de8d5114fa0b240bf81ad00e62364082889480e71bac080872300e60a1a0d6c1db0e5e0cc425481750cb21ea43de8a7d059205fc3d387810e7205dc14c8add0202236402e855f03e206b447281fb0155041617b8104832705d40dc84e30cb20fc44ad81930f52129424f86210cbe098c637424f89520cc43444203871a080a0a7c0f3000205d40dc814e824b12f41aa40f3818e000440f88d501e605dc72388c30fd6040429b853b05a2231c11388cc81eb02ac46640f391aa048472340c781ea2174063896b000203cc0ef8593056a34643498e3f07c903ce07a80c712d603cc2c98301084d03ce07a885d102e031c2098153000215143ed885f12d605d40dc82590cb225e450f88590f660cf4141896d0e5e049442d83a1057a03cc0768c7b061a0324470410381da1a4c68c810283cf1a4c68c8c0c81eb03d40f382710002093c0a9832d0a9205d450f4251853e1082127c00103ce03d4063896b06da077c00982b50d29092613d804c83cf031c07a896b000207640548013056a13e402841d992d6029c01541078d261a540328c3c81eb031c000881f1c8e03d44b583330402041c44981d90b061654643869283b309ec10084e102ea152462a8ac70eee0ab41588781119a22ac06d8ced05962bc41784107866625ac6028ce9010a0cf4643824881eb391c40f80c70002041c44981d90b0625ac34b843501ea01420ecc18d02ea15244b580ed00a2196407a82bd0f5230e44f6845f03b21402083c1070b06079a124c5cb119a0a2419341e7831a05d42a4896b06ee1a5c643843500a219643d987a90e2e27b41b1814986320522083c18d1cae0a7c46388cd08ba03240c680511cae2f6c0ce87be818f079c06388710002205c3ed885f02ea029c08385370a760354168886310d2089e1ec8a2b033a2abc01d42219af6166a0f4c0330d11031e0f380c7101a00040ba8390818f079c00080c7071e029a0f3ce4711aa217400081e18a92230c3f5810083b3137c270829f0c7907361c0885c81ab00042a280d481430be405040fd81ae03f40e682bf1c29048e1908122831f0a7c1458319064d061617a814a824b06e4092414f8a8a3ad4091414582aa10240464101866e05d408041218b221514647411b8c8a099a088c2d10a35041e19881018cb204043d48cff0f7a06140c984a30da61f2c47b410386ea31ea080c4ab0b3a0fc2079c2cb08e9031e2a481750372063432c87d3037d017e079808c803f09cc08040059ea20c9a000c005003e000402f81031141007e00f8005800a24cc0ec83370002031c416401f800220b4062801e804b00944b08c68804b1d2c3e08897179a09dc374401f91420764002893318d200144678933004a24c4492828903b225fc45c8273100223a4416800103a21cb44b087710e961f045e68db50dd20cf4047801f1356003406c8110806f09cc18a8120804b) (q (ReplayFast.packedGroup 6 0x9c49e88bd00f21de463c4079800200143208d5b0f661cbc0088b80804f025c00080050c82356c3d9872f15da064403c8026812f0244002801711aa00441004091812201044188001000a19046ad87a913da1ecc397883315da15240c880110799024600080050c82356c3d9872f15da39f40488c7900f21de445e407980f222fc704892a80f31b1403c4091800200143208d5b0f5227b462b8583002e234c46a801d0219017e02f80a7000a164c020807d81c620ca036c45d0ca60f640a1844d1665017e00080a70b2606440208e570b0620cc362836d0d31010603380048077001400b80f510b9006e1d4830d01f6250a003c289051e0b9c1944005803600042a4800703a2001401d88210fa62f1c0ba81010cb21ecc3978b5b191500ee00d80010a92001c0ba86590f661ea439787bd014e12a40c6806c804f16b4166401b800e00140138001007612a4020805f066e01f42c987d31042006c412405f800e0014013800109520cdc03e859300be217c3ed88630037006c29d810080fb05d42eb405f82ea12a415b82e30046017c29d895880bf0adc14a807d03f90106003803b004e0004020805f10421f4c080405f85f2217c3ed81008077001c00280270002024401d82b70b26029c40b829500be025c40e405f85be017c1d140978cc605d40914091800e001402080a702ea01ce32c87b30e5e06ca02fc2df02ae057c02f40638c5e01ea020c005004e000429d80d50036209417c8862807700ec0208295102d00ee020815d00c5001e0028027000200ec039800703a220cc04882b700a224f413982df08ea025c453827b05ea0a142dd4097831a05d46ad87a913da1ecc38b8363121224ac0ce83c0812320cc5f388a705ea0b8c0284007804e001401d8871052a01cc0008833012205fc04b82b7018600ec0ba8001127a06a43d38731004e002445382f9000a0a54003824a812f05fc4388833052a025c061c09d121101f617c82d10aaa38c41b7807d088d02762ab8922812f21c441982f905c622fc18f8009012e229a048c03b004e21c400488a700e600040028091056e035451d409190e2002417c829502ea0e2417188bf0a461cac39389710f5206a42c980c317fa160c484805d1046056c2af88ca80e700ec0484047853e13bc18c852c8077001401382a512d601d40028027054a084c4b5869306021a540008303007638e408180d51cfd00ee17c82a5013a11140b083ee80370b4414e8046800b0004002801b00e60ccc01d8549046e06ec49e82d11212154c4198227125500ee039801b000a009c00083330376164c0618237007606442548c1f03fa09b4157806a81870b4443889090546011a039c01b000201cc2a48237012101ee139810e80e7029c00d8001000a009c03d80d500e501ee01d8073846e20ca01dc2d1056e14dc039863107c600ec71882a310c501ce168829f084a0c3c4a18047104900ee1688553008e28ac1518868803700040028027039601cc199801b037620c200dc0730666001401381cb01aa25ac1528001053e01ec0e881bb0036160c3488cbf09de063c18c82db061e0cac02282e107b2241a00dc96b053e24a44838ba508ba06741ec88a501920abc00d803b06220f841df85351a4a0c6465f407b866600040dd859280e704bc0134049856e01ca020c3a5075a057c1f74005800a00040208e4d106500de15b82df04e600dc1d4862f131e057c1858461087e081c1de4041809200141248041000225dc0e880050492031c4184049804e0004002807b12ee164c199896b054a205c12482a3103601242c18825085a119c2af8469154501ee4b582a5049231e400889a5009100de15b827305be00dc1d4832902720c4a039c0c3074a373c1d3400580e60004002807b1212167c19a84c080f7218c4848df9022100160008977000a07440138073019e0104483896b054a01ea067c1d1004e0a94000815d020e0b6c17a83a6800b009c00080730b26053c4b582a50c860f74431811100122d7c0c88333055e3c7c02487250b0624043988467085a0a244de8c19019e0b5c002414f805e218a03dc07b089d030e187846507dd01ce00089770002009c061807300820624321853b066602bc07ec809039102be15b807880f70b640574041866601ac000898900f61c943c0804080e7009c03980c30b260adc03c80270b260adc199800110b237e402488710b062f82057c2f505b609ec67a843301fa023203dc191055e26240578c050e4a1cac56387310db6163412e8ad9025a01ea061c00112ee009c0ae8073000214ec061810705b60bd40a782371279053e15283a6820f041c097c2a512d608f2061c02700e6057415b812f04f60b6c17a80c2825f000406381078a7613840c885ad00d637e4438892b03620a2422e85050e221c943bb8ad91312086c62a40c7804e25ac15b80010b5a004420989a5158d030e1d58943052603f2039c00103a201cc4bb8592814300240b080a080e7009c02e82f900120a8c15b855f01860e92017c15d05f20a941d382a10795009e01388c7004e00bc063800100e6207c4bb827d119901ce013881f018e05dc0138073005e07440008333025e041c46a412f818e009c0bb82b512d6079a061ca77039d009e01780c70002077c0bb80c3004e04ba061c00100e600bc0638177029e030c124881a829f) (ReplayFast.packedGroup 6 0x20d9cec7000106b64f3800083572ebc00041a99b3e00020cfc35300010676482800083371544000419795f600020cac4e90001064e4078000832328cc000418d8a9e00020c4c803000105ee4e3800082d70b5400041678a9a00020afc1ab0001056e4a3800082af0df40004151880600020a7cb270001052e79980008287139c000413d89a6000209cce27000104be146800082531834000412589060002091cb47000104866a5800082372314000410f88aa0002086ca710001042e6dd8000820f374400041059a260002081cc6d000104065a4800081fb328c00040fb957e0002002c00513a103de1a1800081eb16ac00040e58a220002071c50b000103760cb800081ab067c00040cf8ab20002066c3230001032e2de800081730f3c00040b18a1a0002055c50f000102762898000812f1454000409389da0002041c4eb000101fe28c800080f3156c00040758b620002030c3c50001017e1e4800080bb1574000405180020b5428c83db01820df201cc45f00710136000865501ca0bcc030404b800213a428980451a95009e5fa88628047000414f84e90a9a146416885ed042a012c2964017800213a44fc854f05aa01e200ac00109d2153410a829f05a20adc22383e30a5a14ac195807f054e0f1c5c383db05ce2722002c4f7000300540138001002e008c1d788c3000a2084004885f031a014411f85ba800b005c01188c3076a0ebc1d880050c82000444a8821055e017442f804d0a7619643d38781192a375c69b8b5f11e101762a48ab3031a327a026c017009a008a00bc0050c82000400a8389002e0cc40338cb30f8226cc02f80c51ab6017202fc06b000a005c75f8014804701d4000801500460b4c02f87eb012e14ec049801500020404041409780be01d401182d30002005404b80938126014413340978caa00540138d1106f20494463405f804601d40008015004e002402f8097013a12e40288868813b025c1ef8015000a0004214838b1255025e0028641002a0004704805104d5017e03a80230002005401385bb000a0144320826a804701d400a80010046224c466805f11aa024c455831f013a14ec463827d06f1024e01380b90009017e46687eb00ea005400081e102420404463885d11a614ec055402380d6008c5f38000804701ac03a8093000a19040008015004e017c29d86590f4e1cc401e809d004615b4058859280bf001403a80930c82000400a81cb01aa19643d3809d0046025c434805f10c5027608d8014812f01d400286410396035432c87a7012e009c29080ee812f001400a802700021174329805f0266008c06480c10a420ee40488230812701ac00286410002005401380930a7619643d387a90e621ef4215887104560a5417c831f04d222fc0bf8a9b013a0e740854093800a005404b887110d212a478184070126216a04bc005002a009c065892b0a0e101c0bf8096819709f4002813d1211017e0028641002a00041a2805f0045024e1a2800480eb001403a809300cd02e62b68365083d024e0bd8005002a000441588330fa620941c581010126205a03ac0050c82009c00080b902ce206c3e98075003a20ac41880d5035220940b88e7d016102e600280150002206c41987d3020220ac09e853b02e1005600a8005014e019a041c005002e235200ac015014e2082026c105104100b62c18238802b005401680a702f5005600a8027000a00b4053881b06da0fa44188ae5191500b600280150c8e000401380a70fa620cc29d8659019a322a00ac0830caa0054053804c802b020c32a8027000a029c0658817052a0bcc0e1814b06c2159c1f681d30aaa0e6c0168195018e1aac501839d0faa0bb405c80148107009c0028001019e029c41586530106322a067c005004e029c419881b191606cc26b8f02819720cc00286410002356c3d9872f004e06ca063c36702d62a8a061c16112e9027617c829508020cf448f857b11cd025e14a809c812714ec5414091891601061b98472804f0104013406d85520eaa013c06d0002009c00282750bee03543208595086e356c3cc87b30f5203dc06e871713da112c5a08ce7019501b604980270002165403680911212218c44c81911cae0024094409180da024c01380050c8200042ca81911cae024404b812910e22a0c495409790b2107444f409184d601aa036c027000201b4048890880db024c00282d3004e17dc06a80010b2a064472b81bb063a0044438892b117e09a403640938002009c002801711aa024600881ba80fb096c19f4079945605443d6825f067d017e1ec89b90e620d443fa8a7f01260e1a01dc3d90bb1009e0028027000200ec32e80790b2600040c8800508561f1c3978b230f8226cc320865d00f2359c035807d00ce017c40b407d818a0176218886280770014013833300020644320807d0076019c41981cb0a7619643d987a90e5e27b429183cc807701f4013805d007501f6013833300020644002864101aa03f202ec333000a00040c886411e5e001400085370a761524071890910e2017415182f9070a00d46cd403b800a005c01383330002064432088d30fd60724000853b0a9200ea03cc3350a923382013c041004d017e7198824808300140008335144206445e9402780be009c41880270082024403e8004804f001432080011ab61ecc3978aed012e)))) (q (q (ReplayFast.packedGroup 6 0xe8c07489f6803f0cd40ba88050b3220bc42d4017806a068a00ac0170016011c00a8033114e2354157801f117e11045c586f9057621c449e80eb0171007e014893d003e0aec4388187045d00ce2288089006602e4148806b118e2b7c45840b9853e011c0ca82d102ce0854295852d07c60f6c22e8d6507c203041634089808e00a41488599003e07347698243014d007e139829f032a066c07d801f01720c6406e83bb0c7a2dfc1628121080a0dfc058402984e60a7c023819505a2059c00f81130111007e0ca852b008e03ac07d8bf3017a0f6a00ac0170016007c45380150c8a24f415d86590f661cbc2068871030e284200fc017001600a40ba83351dea005400f8033004e19643d987a90e5e1ef407f8997034e216a019c04703e60624019858302fe1a244c38f1e802b011c00a82f9009100a600b800b053e09cc16f842502ea0cd400f8029004e19643d9872f01fe201443140ff914a2e042c94029808e017c0c681890066008e0bf8150803f011c075817701fe3ca43e3872f01ce226200bc01f114e002c011893d0576043c45f8b8b11aa005c014410f803e002c14f810f005300a4484411388be089412d804b8192103a00fc00b0096008c148808b003e044a09bc1750cb21ea43de87a7026e149c47e4113808e01ac46388b112fe029a00fc04b00460a440ba829f021e073401381b90cb21ecc3d4872f0f7a007c05dc0a910c5007e139829f008e065400f80bb044e05241dd863d055a2dfc164812104e9043e0ca819b01f608fc10b852104c608941db4023842605ac011404b80960cdc07fc0a7008d012e00b817501fe00a401386590f521ef43d9872f0096031677a88068097005c0148047032a09cc16f8475009602ec1ed8227017b3b346b2404b802e0a7c023819504e60b7c23a80bb044e012c1dd817f0c7a0ab416440bb8b0607a2025c29f032a089c0258225081d01de0ca853119a614aa014c29f008e06540c681890bb2086c0d08e9a802f0a7c023819505f2066c07d823f052a098c0fb81ef08be0a3c02b81c1037a18f41f7808d19ea103c05e80bb062e051a005c195002e0b4c32a800b0c8200a4228805106f201dc43881870c3a09c445f803901120a4415d8269026a287c3d982b312da1c5c663814d03b902260ca8167042a072203bc45100a20de40238077052220142cc8b290846009a03bc089120200fe0b38195042a014432a804719da036c22e8477019233f403b81cf043e068c0e3803e8113059c0ca821500a21954023805f174a062401981bb021e05fc0fe8039116d014606280468053002c0238017022623543648051052209a404488bf005221c405481b68227002c02380170c821b2402882910116031401386590f521ef40b2408b808e017c075818d031200cc0e6817f03720542028c04700a201fc0b5826e8017005c005804702fa24aa005c01701160cd4023817d0012002c2c18a93131a1f1c29b886912021cbc02f8113132e133c735400b808e05f400481f307b621a4402892902b6002c0ab408b8116160c00b804702fa01440048361030a0cdc4c68027022621a2045c017008e05f4028800903e6009c55287a90f7a0d842158184808f05c40458249008d034e0f080d30caa0de40088021046212b421a800101c204a2026c195056e0b4403f82210495011e0ba808b02e219540ca8833008e013440f81c3102e079441882d102ce14ac1a6882a838720cc045817103be034c1688273106202e440e817f0169013632a82db009a205c402883101ef0adc1688167084a08841f140479066011c40b817502e219540ca82650b0601fc06680f710622a8c5b880390f5220743de895e821f0fe41014047811605c40ca81c30336034c11f8047051e094a00cc45f0776043c0e3821b05ca006211ac1e1046909d60bf809c827719540ca81f3016204ec1ed41c983920fe40e7426f8caa06540b38215048a2d0c058821b0bc234e409dc13b024109b615a805284cf0a9410540ff856e0b4407f801480f301e40bb4171905605c44124017802e099a134c2bb1549099e495890901cb105408d40b9833606540cb80e50ae202e41bf401780d6005c133817f0a0e029a133c189080d098e07281430241005e419801704c605fc13385071035099e19a85ad059225843e08a930b0609960f9882484c70624412425b8cfa081a12cc0e5013a14dc29c4017904a005c415425382422a8c066809c80030f44000405380a60002128ce290001093e1ca800081c30384000424b87060002102c2050001085610a80008307060c00041a5834a000209fc13f0001045e08b800081f303e4000403f807e0002098c1310001010e0218000848b17b400040d381a60002120c47b000106860d08000847f13d4000423796a200020f1c1e3000108c617480008457126c000420b841600020ebc1d70001089e2bb80008443094c00040d181a2000210dc2450001086625080008043008400041818302000204ac0950001085e2978000842711fc0004209859e000204dc09b0001081e1c98000805300a4000420386b60002100c307000107ee2c28000822b045400041f393f200020f8cbdd0001079e1f3800083c30fdc00040ff81fe00020efc43d0001076662c800083a72b2c00041cf939200020e4c265000106fe10b800081d703ac00041bb9542) (ReplayFast.packedGroup 6 0x2c0004041800203ac438854300be091c6c2893d066600fe0678240805b001c0168014807300040d88ae105ba147c205812d07ae0d743a1875e805b032401682f50052195c06d8cfd018500b600080c10192078c075805f095200b401c8d6103321ea201cc28908ba1e740f3885b04e6081a016c001018200b46b087a90f7a10aa016c79d066e00b410d8258800f20ac4198007002a00e401dc001066e12a46cc88168073046c02f805d05e6003421c810500aa042c0a5842f07ea0a8c22d400d8282037c1b582db14b20d7a003c015000e000419b881b102e002e2a18d84800f003408d805f002a12a402e80070076041c0bb8289087202cc4d58a5902d2002c0cf83391c6a05fc5e9400d8002005425482fb000e05dc01d800d007238d2006c0010512017408d8015047e002c0ec814302d218c417389ab05de34ac1cc80870bde003201dc015005a000432e800702ee017402f8015095208fc04b85830d0200e60f587c0800f017408d8015027a0a8c0168289056e00e400382e7061e34ac4d540399e0205a2016c42b0f8e1cbc073806a8037009c01b827300360b6430382a7015a18e416180ab1a7202c200ac0a7002900a617a865701b62de402c8cb90875009e02482b700c6006e01b82b705be09cc1cf801a801708fc02e80cd001500663158012802b005441940178b0606aa00ac05f10560cec69281e7103a031c08f8e2c802718c431c80831dc9003e11f82ad0c4605540a2895b052e01a4016400b80c2025a000c00f0002011c00582bf058203243c2400b8002002c32a801308d60452009c001008e004c31d82bf058203241db84708027002c0008655002619540f0804708be149408a82c10095000600780011201004e0f086970206032c772400f808e03ac01d4001808e002c0ca800f053e004c00a80c903c235940008017003212cc36c80f506321604013804502f23a6a013c1950336064c10640199a4a040c090401785860b143c2401388ba0b9c08980a70182004c43e4015808e03ac00c401388ee0364084400f802a003c000800b03c20044013886900760de400b801306ca02a411e4027802a011c0758900802b00540ca800b03c2359415680e5001e000400b801110c604d414840158016039400781e10336005c1b281911a3207c420d400f8016003c14f8015005200e415281e1032a00ec1ed8027019603d436c845f095a11c4071853107c201da01dc0010016017c0c68189033a06fc11183f880730a940f0807b03aa346471f8d888053002c152829f039600040f08047032a03ac0cd80fb014600bc1ed81910a6201c4295845704be0ae418c83ef011a1b6418b8328802b002c00782a5053e07840238015004e032c07a86d905ce001c06080a710fa0c3c08440278016007e0f08692803306540c6803b031100560078015001606540f0845d008e0a9414f8113186e01ec0ea8e3f02f6306200ac0470192002c152829f039600040f080eb0336028c017819108ae01c415c83ef000e063c36c400f801e002c0e58001002a006443480111dea04d4494401981ca005400581cb004e003c320800103c2065422e8d65055a004432c87a70f661cbc4cb88590266216a00ac00f0016011c075801f01ea24040cd8047039607840ca86531aca006416380dd0029007e0cd8195032e064c0588d3900330304023401597e606f419f825501e1003e00581cb0712000417f800f00220054434801902e604d4157889e8033002c007801510d200040088641039607cc01386590f661cbc5c08898802b002c00781cb0002011c0ca80eb033603ec1ed8015019603d422b80a700e20ae448f8d89032a066c07d8001001607842268b7f03a601f41854015832a066c07d81e1008e064c34b80b1095a0edc09080a1058a06ba007c047032a194c22e81130192003a000c00b002a0004069822b046207cc00b803301760a42000c00b0462005432a81e1008e06540be8021095a12cc000809d01c2362200ac00b046207cc00a801904da007c1158033046207cc0ba8291004e19643d9896d005226541bc831f115500ce1b680208053216442e8b8b10b5007e005823103e600640f08099043203b41ea4019802a002c11881f3002e0d941054017803a014a00ac00b046208d40e581f30456009c00a80c5063e22c200ac021095a08c41338195044e011c09883bb0422003e0ca8653183a0102005c00b002a003c00b8051006600640ba8291003e21c445f8b7112a62bb200fc805003e216c01380b502fe062200bc051053e0654168816711a214ac01f83db002e062200cc00f00660054005829f008e065415e8039059609cc0148d650d9a063c19484cb041e035c4eb400f802a0144019800b001e39241bc80190522013415d8d91117d0136019800b002a00641488051001e39241bc81750116009c32c87b30f5225b438b87bd023a398c69f87fb11620ac409b4019853e06541688167042a01fc12288d10a560f8c11380e102760ee2007c29f032a0af401c82730c7a00640c18227019a003a019c015008e05f4495800b002a00cc16d804d008e05f40288929100a21a2026c29f01ed00ce00a800b008e0a6c00a800b008e16ec0be8e4b05b600cc0268051004e011c0be85bb125205d432c87b30f521cbc4c2885b0fce22b41bd4033808e0bd40f98189045a)) (q (ReplayFast.packedGroup 6 0x121c0958cb3009d004e0008003000e14fc0e68229047500460038380801f044400140058002000c00380c90182094405384a90c860a4400285431ac21ecc00681ad002a06a42c183fb02dd0016000800700060a4432180a709520324002800b067238ec3d486590a6e003c43188d90fe2009408c400f80060324060825100be008c0d4400d800600041ee8009120206d467686ef00d5002e003800310ba03ac46340058002000c2c9801507ba01fc002890110c6090400981d71e560eda004c007118d000e000800d0c86002c0018833001e0cb40a981f9102e002429f8279143d00260038009052201e415a8075041212cc35782d7046e2d0a007c0070002000c419800b00120db400782910a7e09240dc8d851035003e15a810080070004005800d065e000c0a981f9102e049c0bb8079104a20ac02f81bb040212a4005832f00120a2408d81e71c7620743a482731cca0cf405b87d501aa03ec1028c4c8007000400686430016002400788170a8619640c380030f65003e412820106750036005800d10660784015400d8002002c0068643066212a4412805f001e14fc05483f1102e160c11f805d012d003e003800d104a0a4409e803a801b00cc4198001000e002c0198009001a30043d987a912da1ef441087d3149604743fd8d511a7e003c40b82fd04fe00c43b185271036004440e400f8002002c60087b30a7e190c0048081103a003c403400d800e00043218291001a205c2a180728023000413d827306e1003603f807900260cea005c007103d002603380078032003400b827b0022099c0058001001214fc003886318021ecc397871715da123c45840118032004400580a7000e242446c87f1013e218a008c011002f00640068007002e099c00f800b00420ccc44c82af0035007e006801704ce0a9400c800b005e028c0008ef5066614fc4034017800200642fb800d000e002c00b83d318021e9c3d987af0e621c5c3b2803d000214fc00383891212236444c8863100a027c04281b10316105c6ff85d3116204b43a08493011e2b240ee81450b0605fc31c80aa802f000429f80071212226460087b30e5e058c00080070c8608fc14a801f12b20cdc25488b107e20b7c2c180170801007e0008295047e0be40ae840107de015c03481ed0fca0a0200cc007120e006400682a500ea007a00dc00107ba218c4cb872512021cc41448b6104b90066006800700160064057890680330064003890680330034005801b000e00644848001000e222432182568033000415b800705f201e4151801909ca0b6467a401b800e241c000802902ba001c00c801b00d6218c0c588b080370adc013803703ea182400d4029800e241c0ae82b700fe0a741d482df061e0fbc182806904720d04097821b017e104200cc001056e001c17c807905460eac27282d704c1005e11981ff19e90036006800b0002001c1ee8ced000e2402009c093043602aa008c00700122092006c00d0016004c008800700d600042e8808510c50046000800d0016004c3238007111219643d387b30e5e005c00880ff0d8a01d412789df1dea3c7c4cb817f0fd221a442d81230265005e003820b0d8a241a009c2f9000e004c00b80111132000429f8d84802f00040f08231006603b414a823f03f60434119806f0fca026a009c00103c2001c0bb80790d8a01d4151842d014a010a006c007080e2422005c825000f005c00381e10032002417a800b0bee004c152826705b60fac014800700be296400684ca80530564036400d85ea078422e800d027e2e12009c00b002e00640538013005200b60008c010f661cbc48d40298002190c1354013800e004c02f812501dd002e00b801905ea001c02f81e30016088c07e809d00520b6c13d8f0f19c900a60058007002624a2010c0010a7e099c15281e1005e1a540f88e3f1802019462987b318f61c5c10e40198002005c003805f03c6002c11180a700320a9413380210a7e0ccc0a78d85019603d462940218002017c11181e303c222942c980fd010a1a4404e85cb197e03e40b68ce4803300040038017014e002c07580190ba230043d9872f0042039c48d88588043078c075805f000e08c40108125022e00a406084108033017c053822303c6034407e8333029d005e0038017054a060200bc007002e20ac009c05f03c2117408d8657095a12cc0488013043e18f409480351b29005e415800b002e017c003811b003200042e8836d00be30043d9872f0052020c07a8129029e05fc01a8011063e284421c84fd112100a600084b3095a0d3c71c40198002164c65f88a50a860934094400b80be001c067800a802f017c003805d001620ac11b805d00be046c25684b3043e016a005c1e10d8a01d421680b108ce0062003c00b000e24aa00ac05f007d001e000800b1746001c00a802903c60cdc25480010a8623943fe809f07e2005c4944029800e00a4004800b10d100a6000801500162e8c01480010a86074432c87a90f7a1e9c398895909520f7c1c4833707e229f40168583197622540d9809f114900b600085430cb21ea43de87a70f021cc45d58a7d0d0a188401c40298016001c07588688017001c016800b05ea00a432b80db19ea05844ba8369038a0b045c2400b914e005402f80eb03c621c406083c100820a24005831f066622fc089815e8017) (q (ReplayFast.packedGroup 3 0x6000800b000a003400b8153065a07e2006c00700060004148800b002a358400687b2800b001c148800511aa082421a80830129002e0008643002e006429f800b02a6003c13c832d143d003e009800b0372003c43180030462078c0a7400f8002000c00c800b0a7e06e40758d85001d006600380170522002c0098075041200740d284b3003231ec04181ab10c5006600180eb00f22d0c60c82d7027205fc08c834b01e6325a00bc0a70005004e001800510e203ac484400580060004002867f0c8614fc05384a90026054c19881db180225e450f83f10dbe1e9c3d487b10bf6165c2fc8c1b0f021ef43b883551c32) (ReplayFast.packedGroup 1 0x16000400b802d002e000400580a90002002c0088009000e000c02f81251425)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467264 : (runProg 6 (evenMask 217) (s2467264,get4 s2467264 0) p2467264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h48 h58 h60 h64 h74 h94 h106 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467264 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z322 71),Z4006,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1201,(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z635,(R (R Z4106 u36 36) u43 43),Z635,Z635⟩,Z1469,(R Z2563 u58 58),Z3449⟩,⟨(R u26 Z866 26),Z1600,Z2748,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3946 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1225,(R u48 Z2333 48),(R Z3234 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4130,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u26 Z1507 26),Z2619,Z3545⟩,⟨Z909,Z1652,Z2773,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4064,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R u121 Z1277 121),(R u48 Z2392 48),Z3294⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1555,Z2654,Z3610⟩,⟨Z950,(R (R Z1734 u36 36) u42 42),Z2798,Z3876⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,(R u71 Z1175 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z538,Z4083,Z538,Z538⟩,Z1381,(R u57 Z2490 57),Z3352⟩,⟨Z801,Z1580,(R Z2694 u124 124),Z3663⟩,⟨(R Z996 u28 28),Z1845,Z2833,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1064,(R u101 Z1892 101),Z2892⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,(R u101 Z2304 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),(R Z4112 u36 36),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1494 u94 94),Z2573,Z3500⟩,⟨Z877,Z1606,Z2757,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3950 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1106,(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1231,(R u48 Z2345 48),Z3246⟩,⟨⟨(R u7 Z716 7),(R Z4143 u43 43),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u26 Z1512 26),Z2639,Z3566⟩,⟨(R Z915 u90 90),(R Z1656 u94 94),Z2783,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2011,(R u57 Z3012 57)⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4068,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2427,(R (R Z3313 u112 112) u124 124)⟩,⟨Z758,Z1559,(R u60 Z2662 60),Z3615⟩,⟨Z961,(R u106 Z1752 106),Z2803,Z3880⟩⟩,⟨⟨⟨Z287,(R Z3991 u43 43),Z287,Z287⟩,Z1186,(R u106 Z2148 106),(R u57 Z3118 57)⟩,⟨⟨(R u74 Z573 74),Z4091,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1389,(R u121 Z2516 121),Z3382⟩,⟨(R u1 Z823 1),Z1584,Z2700,Z3752⟩,⟨Z1012,Z1860,Z2841,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),(R u101 Z1899 101),Z2907⟩,⟨⟨(R u7 Z337 7),Z4034,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1215,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,(R Z1498 u94 94),(R Z2591 u122 122),Z3508⟩,⟨(R u26 Z882 26),(R (R Z1629 u28 28) u64 64),Z2764,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3956 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1123 u94 94),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R Z4053 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2365,Z3257⟩,⟨⟨(R u7 Z725 7),Z4154,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1516,Z2644,Z3572⟩,⟨Z926,(R u37 (R u1 Z1672 1) 37),Z2790,Z3863⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,(R u71 Z1161 71),Z2050,(R u121 Z3038 121)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4074,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58),(R u48 Z2439 48),Z3319⟩,⟨(R u48 Z773 48),Z1566,Z2677,Z3620⟩,⟨Z970,(R u106 Z1758 106),Z2811,Z3886⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u74 Z586 74),Z4095,(R u74 Z586 74),(R u74 Z586 74)⟩,Z1393,(R u121 Z2529 121),Z3388⟩,⟨(R u65 Z847 65),Z1589,(R u101 Z2729 101),Z3762⟩,⟨Z1019,(R Z1868 u108 108),Z2856,(R Z3915 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3941 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1089,(R u37 Z1908 37),Z2911⟩,⟨⟨(R u7 Z344 7),(R Z4038 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,(R u101 Z2322 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z678 u10 10),Z4124,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1503,Z2601,Z3519⟩,⟨Z897,Z1639,Z2768,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),Z4059,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),Z2375,Z3261⟩,⟨⟨(R u71 Z740 71),Z4160,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1520,Z2648,Z3579⟩,⟨Z943,(R u101 (R u65 Z1698 65) 101),Z2794,Z3868⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,(R u71 Z1169 71),(R Z2059 u112 112),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z526,(R Z4079 u36 36),Z526,Z526⟩,(R Z1363 u28 28),(R u48 Z2450 48),Z3333⟩,⟨Z790,Z1572,Z2685,Z3644⟩,⟨Z983,Z1799,Z2824,Z3898⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1197,(R Z2220 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z625 u5 5),Z4101,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1437,Z2548,Z3427⟩,⟨(R u65 Z854 65),Z1594,(R u101 Z2738 101),Z3776⟩,⟨Z1023,(R u37 Z1879 37),Z2863,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1056,(R u101 Z1889 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z327 71),Z4007,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R u37 Z2281 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z637,(R Z4108 u36 36),Z637,Z637⟩,Z1470,(R Z2565 u58 58),Z3452⟩,⟨Z868,Z1603,Z2753,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3947 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1102,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1226,Z2339,(R Z3235 u64 64)⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,Z1509,Z2621,Z3551⟩,⟨(R Z911 u90 90),(R Z1653 u94 94),Z2776,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4065,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R u121 Z1279 121),(R Z2408 u43 43),Z3299⟩,⟨(R u71 Z749 71),Z1556,(R u60 Z2656 60),Z3612⟩,⟨Z952,(R u106 Z1749 106),Z2799,Z3877⟩⟩,⟨⟨⟨Z247,(R Z3987 u36 36),Z247,Z247⟩,Z1177,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨Z540,Z4084,Z540,Z540⟩,Z1384,(R u57 Z2493 57),Z3353⟩,⟨(R Z806 u112 112),Z1581,(R Z2695 u124 124),Z3665⟩,⟨Z999,Z1847,Z2834,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,(R u101 Z1895 101),Z2896⟩,⟨⟨(R u71 Z332 71),Z4013,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,(R u101 Z2307 101),Z3186⟩,⟨⟨(R Z647 u69 69),(R Z4113 u36 36),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1495 u94 94),Z2579,Z3501⟩,⟨(R u26 Z878 26),Z1608,Z2758,Z3816⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z3952 u12 12) u43 43),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1109,(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1233,Z2349,Z3251⟩,⟨⟨(R u7 Z719 7),(R Z4145 u43 43),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u26 Z1513 26),Z2641,Z3568⟩,⟨(R Z916 u90 90),Z1657,Z2784,Z3860⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3972 u43 43),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u7 Z1148 7),(R u48 Z2025 48),(R u57 Z3014 57)⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4069,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58),(R Z2430 u112 112),(R (R Z3315 u112 112) u124 124)⟩,⟨Z761,Z1560,(R u60 Z2665 60),Z3616⟩,⟨Z964,(R u106 Z1753 106),Z2806,Z3881⟩⟩,⟨⟨⟨Z290,Z3993,Z290,Z290⟩,Z1187,(R u106 (R u74 Z2150 74) 106),Z3129⟩,⟨⟨(R u74 Z574 74),Z4092,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1390,(R u121 Z2519 121),Z3384⟩,⟨(R u65 Z840 65),Z1585,(R u37 Z2703 37),Z3753⟩,⟨Z1015,(R Z1865 u108 108),Z2843,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 Z1901 101),Z2908⟩,⟨⟨(R u7 Z339 7),Z4035,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,(R u101 Z2316 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1499,(R Z2592 u122 122),Z3509⟩,⟨(R u26 Z884 26),(R Z1630 u64 64),Z2765,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3958 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1124 u94 94),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4054,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 (R u26 Z1244 26) 57),(R u106 Z2372 106),Z3258⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u26 Z1517 26),Z2645,Z3574⟩,⟨Z935,(R u37 (R u1 Z1677 1) 37),Z2791,Z3864⟩⟩,⟨⟨⟨Z182,Z3978,Z182,Z182⟩,(R u71 Z1163 71),Z2053,(R u121 Z3039 121)⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,Z1341,(R u48 (R u44 Z2440 44) 48),Z3321⟩,⟨(R u48 Z774 48),Z1568,Z2679,Z3632⟩,⟨Z971,Z1761,Z2813,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3998,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1194,(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R Z597 u108 108),Z4096,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1425,(R u121 Z2532 121),Z3390⟩,⟨(R u65 Z849 65),Z1590,(R u101 Z2732 101),Z3763⟩,⟨Z1020,(R Z1869 u108 108),Z2857,(R Z3916 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3943 u12 12),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1091,(R u37 Z1910 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,Z2325,Z3211⟩,⟨⟨(R u74 Z679 74),Z4125,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1504,Z2615,Z3521⟩,⟨Z902,Z1641,Z2769,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),Z4060,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1251 57),(R Z2379 u112 112),Z3262⟩,⟨⟨(R u71 Z742 71),Z4161,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1524,(R u60 Z2649 60),Z3589⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),Z2795,Z3873⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,(R u71 Z1171 71),(R Z2061 u112 112),Z3105⟩,⟨⟨Z529,(R Z4080 u36 36),Z529,Z529⟩,(R Z1364 u28 28),(R u48 (R u44 Z2453 44) 48),Z3335⟩,⟨Z795,Z1574,Z2686,Z3645⟩,⟨(R Z991 u28 28),Z1813,Z2829,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4003,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1198,(R Z2221 u108 108),(R u121 Z3149 121)⟩,⟨⟨Z628,Z4102,Z628,Z628⟩,(R (R Z1444 u90 90) u124 124),Z2554,Z3430⟩,⟨(R u65 Z856 65),Z1595,(R u101 Z2740 101),Z3778⟩,⟨(R Z1046 u5 5),(R u37 Z1880 37),Z2875,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3929,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1058,(R u101 Z1890 101),Z2887⟩,⟨⟨(R u71 Z328 71),(R Z4009 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1203,(R u37 Z2285 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z641,(R Z4109 u36 36),Z641,Z641⟩,Z1473,(R Z2566 u58 58),Z3456⟩,⟨(R u26 Z873 26),Z1604,Z2754,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3948 u12 12) u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1103,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1227,(R u48 Z2343 48),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4141 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1510,Z2633,Z3563⟩,⟨(R Z912 u90 90),(R Z1654 u94 94),Z2780,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3968 u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u74 Z477 74),Z4066,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u121 Z1280 121),Z2420,Z3305⟩,⟨(R u71 Z751 71),Z1557,(R u60 Z2658 60),Z3613⟩,⟨Z954,Z1750,Z2800,Z3878⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3988,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,(R u121 Z2106 121),(R u57 Z3116 57)⟩,⟨⟨Z541,(R Z4087 u43 43),Z541,Z541⟩,Z1387,(R u57 Z2497 57),Z3359⟩,⟨Z811,Z1582,(R Z2697 u124 124),Z3668⟩,⟨Z1000,Z1854,Z2837,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),(R u101 Z1896 101),Z2900⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4015,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R u101 Z2310 101),Z3192⟩,⟨⟨(R Z649 u69 69),(R Z4116 u43 43),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1496 u94 94),(R Z2588 u122 122),Z3505⟩,⟨(R u26 Z879 26),Z1614,Z2760,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3954 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1115,(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,Z1235,(R u106 Z2361 106),Z3252⟩,⟨⟨(R u7 Z722 7),(R Z4146 u43 43),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1514,Z2642,Z3569⟩,⟨Z917,(R Z1658 u94 94),Z2786,Z3861⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,(R u7 Z1149 7),(R u48 Z2031 48),(R u121 Z3036 121)⟩,⟨⟨(R (R u74 Z487 74) u90 90),(R Z4071 u43 43),(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z2432 u112 112),(R (R Z3316 u112 112) u124 124)⟩,⟨(R u48 Z768 48),Z1562,Z2674,Z3617⟩,⟨Z966,Z1754,Z2807,Z3882⟩⟩,⟨⟨⟨Z293,Z3994,Z293,Z293⟩,Z1189,(R u106 (R u74 Z2152 74) 106),(R u121 Z3132 121)⟩,⟨⟨(R u74 Z575 74),Z4093,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1391,(R u121 Z2523 121),Z3385⟩,⟨(R u65 Z843 65),Z1586,(R u37 Z2710 37),Z3756⟩,⟨Z1017,(R Z1866 u108 108),Z2850,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3939 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1087,(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1219,(R u101 Z2317 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z675 u10 10),Z4122,(R Z675 u10 10),(R Z675 u10 10)⟩,(R u26 Z1501 26),(R Z2593 u122 122),Z3512⟩,⟨Z891,(R (R Z1631 u28 28) u64 64),Z2766,Z3826⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3959 u12 12),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1126 u94 94),Z1957,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4055,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 (R u26 Z1245 26) 57),(R u106 Z2373 106),Z3259⟩,⟨⟨(R u71 Z736 71),Z4157,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u26 Z1518 26),Z2646,Z3575⟩,⟨Z938,(R u37 (R u1 Z1678 1) 37),Z2792,Z3866⟩⟩,⟨⟨⟨Z183,Z3979,Z183,Z183⟩,(R u71 Z1165 71),Z2056,(R u121 Z3040 121)⟩,⟨⟨Z523,Z4077,Z523,Z523⟩,Z1352,(R u48 (R u44 Z2446 44) 48),Z3322⟩,⟨(R u48 Z778 48),Z1569,Z2680,Z3633⟩,⟨Z974,Z1765,Z2815,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4000,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1195,(R Z2218 u108 108),(R u121 Z3142 121)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1426,Z2537,Z3424⟩,⟨(R u65 Z851 65),Z1591,(R u101 Z2734 101),Z3764⟩,⟨Z1021,(R Z1870 u108 108),Z2858,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3944 u12 12),Z35,Z35⟩,Z1094,(R u37 Z1911 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,Z2329,(R Z3232 u64 64)⟩,⟨⟨(R u74 Z683 74),Z4128,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u26 Z1505 26),Z2616,Z3531⟩,⟨Z903,Z1642,Z2770,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4061,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1274 121),Z2382,Z3263⟩,⟨⟨(R u71 Z745 71),Z4163,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,Z2651,Z3596⟩,⟨Z947,(R u101 (R u65 Z1704 65) 101),Z2796,Z3874⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u71 Z1172 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z3106 57)⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,(R Z1365 u28 28),(R (R u48 Z2459 48) u64 64),Z3337⟩,⟨Z796,Z1577,Z2689,Z3649⟩,⟨(R Z992 u28 28),Z1814,Z2830,Z3900⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,Z2222,(R u121 Z3150 121)⟩,⟨⟨Z629,(R Z4103 u36 36),Z629,Z629⟩,(R (R Z1446 u90 90) u124 124),Z2560,Z3443⟩,⟨Z859,Z1597,(R u101 Z2742 101),Z3780⟩,⟨(R Z1049 u5 5),(R u37 Z1882 37),(R Z2880 u64 64),(R Z3923 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R u101 Z1891 101),Z2889⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1205,(R u37 Z2291 37),(R Z3183 u58 58)⟩,⟨⟨Z644,(R Z4110 u36 36),Z644,Z644⟩,Z1489,(R Z2567 u58 58),Z3458⟩,⟨(R u26 Z875 26),Z1605,Z2755,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3949 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1228,(R u48 Z2344 48),Z3244⟩,⟨⟨(R u7 Z713 7),(R Z4142 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u26 Z1511 26),Z2636,Z3564⟩,⟨(R Z914 u90 90),(R Z1655 u94 94),Z2781,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57)⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4067 u36 36),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R Z1282 u90 90),Z2424,(R (R Z3311 u112 112) u124 124)⟩,⟨Z754,Z1558,Z2660,Z3614⟩,⟨Z958,Z1751,Z2802,Z3879⟩⟩,⟨⟨⟨Z285,Z3989,Z285,Z285⟩,Z1184,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨Z545,(R Z4088 u43 43),Z545,Z545⟩,Z1388,(R u57 Z2499 57),Z3373⟩,⟨(R u1 Z814 1),Z1583,(R Z2698 u124 124),Z3670⟩,⟨Z1009,Z1856,Z2839,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u101 Z1898 101),Z2906⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,Z1213,(R u101 Z2311 101),Z3198⟩,⟨⟨(R Z651 u69 69),(R Z4117 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1497 u94 94),(R Z2589 u122 122),Z3506⟩,⟨(R u26 Z881 26),(R (R Z1628 u28 28) u64 64),Z2762,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3955 u12 12),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1121,(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R u57 (R u26 Z1239 26) 57),(R u106 Z2362 106),Z3253⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1515,Z2643,Z3570⟩,⟨Z924,(R u37 (R u1 Z1666 1) 37),Z2788,Z3862⟩⟩,⟨⟨⟨Z180,Z3975,Z180,Z180⟩,(R u71 Z1158 71),Z2049,(R u121 Z3037 121)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,(R (R u26 (R Z1313 u10 10) 26) u58 58),(R u48 (R u44 Z2436 44) 48),Z3317⟩,⟨Z772,Z1563,Z2676,Z3619⟩,⟨Z969,(R u106 Z1755 106),Z2808,Z3883⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3995,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1191,(R u106 (R u74 Z2161 74) 106),(R u121 Z3136 121)⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,Z1392,(R u121 Z2525 121),Z3386⟩,⟨(R u65 Z845 65),Z1588,(R u37 Z2716 37),Z3760⟩,⟨Z1018,Z1867,Z2855,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3940 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1088,Z1905,Z2910⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,(R u101 Z2320 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z676,Z4123,Z676,Z676⟩,Z1502,Z2594,Z3515⟩,⟨Z894,(R (R Z1632 u28 28) u64 64),Z2767,Z3827⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3960,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1127 u94 94),Z1958,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4057 u43 43),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u57 Z1248 57),(R u106 Z2374 106),Z3260⟩,⟨⟨(R u71 Z739 71),Z4158,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u26 Z1519 26),Z2647,Z3577⟩,⟨Z940,(R u101 (R u65 Z1692 65) 101),Z2793,Z3867⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,(R u71 Z1167 71),(R Z2058 u112 112),(R u121 Z3041 121)⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,(R Z1362 u28 28),(R u48 (R u44 Z2448 44) 48),Z3328⟩,⟨Z787,Z1571,Z2683,Z3635⟩,⟨Z977,(R (R Z1787 u36 36) u43 43),Z2817,Z3897⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4001,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1196,(R Z2219 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R Z621 u5 5),Z4100,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,Z2541,Z3425⟩,⟨(R u65 Z853 65),Z1592,(R u101 Z2736 101),Z3775⟩,⟨Z1022,(R u37 Z1873 37),Z2859,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3945 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1097,(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z364 71),(R Z4042 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,(R u48 Z2332 48),(R Z3233 u64 64)⟩,⟨⟨(R u74 Z685 74),Z4129,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u26 Z1506 26),Z2618,Z3534⟩,⟨Z906,Z1649,Z2771,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),Z2999⟩,⟨⟨(R u74 Z467 74),Z4063,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u121 Z1276 121),(R u48 Z2385 48),Z3292⟩,⟨⟨(R u71 Z746 71),Z4164,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1554,(R u60 Z2652 60),Z3599⟩,⟨Z948,Z1712,Z2797,Z3875⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R u71 Z1174 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z3110 57)⟩,⟨⟨Z535,Z4082,Z535,Z535⟩,(R Z1366 u28 28),Z2488,Z3339⟩,⟨Z798,Z1579,Z2692,Z3651⟩,⟨(R Z995 u28 28),Z1817,Z2832,Z3901⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4005 u36 36),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,Z2276,Z3158⟩,⟨⟨Z631,(R Z4104 u36 36),Z631,Z631⟩,Z1447,(R Z2562 u58 58),Z3445⟩,⟨Z864,Z1598,(R u101 Z2745 101),Z3783⟩,⟨Z1051,(R u37 Z1883 37),(R Z2881 u64 64),(R Z3924 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467264 ok2467264)
