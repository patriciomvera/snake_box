import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139648446742556) (lf 286739) (lf 286739)) (lf 128655344124075) (lf 15906611405) (lf 1711436586065559612)) (node (node (lf 3288604689) (lf 1015875) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 14967070875) (lf 3424537)) (node (lf 120409073885339) (lf 68723570745373) (lf 6778806307) (lf 3162443)) (node (lf 106113677893785) (lf 9445602264933327044768) (lf 69826572574827) (lf 3539321))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 130304812884109) (lf 53331750363153) (lf 140754602934462)) (node (node (lf 15944596496403) (lf 819279) (lf 15944596496403) (lf 15944596496403)) (lf 104465954029718) (lf 68725718556701) (lf 3457315)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 7584145509) (lf 3359063)) (node (lf 87650737709102135901454371) (lf 98531217785703672605851654) (lf 9372026984762365821102) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 12482797626) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 1531274456545771588) (lf 3285391)) (node (node (lf 14429708439) (lf 983124) (lf 14429708439) (lf 14429708439)) (lf 12953526441) (lf 69825364418591) (lf 3309873)) (node (lf 12819112095) (lf 12819325087) (lf 8121098281) (lf 3440993)) (node (lf 127005338443943) (lf 119310502125705) (lf 9445818464107209818288) (lf 92369177608216))) (node (node (node (lf 385031) (lf 13893107776) (lf 385031) (lf 385031)) (lf 62126769446953) (lf 122060220711062) (lf 3162383)) (node (node (lf 119307817394327) (lf 15435874404) (lf 119307817394327) (lf 119307817394327)) (lf 105015911211163) (lf 1585320401457348640) (lf 3309887)) (node (lf 35736342732817) (lf 11806208975238779568176) (lf 68726792478821) (lf 3309935)) (node (lf 97318121824393) (lf 1925325) (lf 8523800679) (lf 92369446043676)))) (node (node (node (node (lf 1351817) (lf 11274838056) (lf 1351817) (lf 1351817)) (lf 59926672416805) (lf 647239) (lf 69826975096895)) (node (node (lf 11879456909) (lf 117661166649416) (lf 11879456909) (lf 11879456909)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3244315)) (node (lf 1286173) (lf 106115557187741) (lf 7315693637) (lf 3293515)) (node (lf 123708011454621) (lf 680003) (lf 69826438324271) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 8707709974640019669132) (lf 132505178579145) (lf 141304358904001)) (node (node (lf 1243008891927830546) (lf 16107823216) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 104465954029718) (lf 123709890863261) (lf 3309863)) (node (lf 1302559) (lf 69823216705567) (lf 8121098343) (lf 3359067)) (node (lf 55528357404707) (lf 126458200178887) (lf 7584210993) (lf 12885426183))) (node (node (node (lf 10537279629) (lf 12482936890) (lf 10537279629) (lf 10537279629)) (lf 12819226791) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 31337759301653) (lf 14362116182) (lf 31337759301653) (lf 31337759301653)) (lf 12953526425) (lf 123710025195735) (lf 3309881)) (node (lf 14966579355) (lf 17114325167) (lf 7449976939) (lf 3391845)) (node (lf 1384489) (lf 972888033719779464) (lf 974947) (lf 10201096216))) (node (node (node (lf 1302673) (lf 12885721152) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 123709622395033) (lf 3293455)) (node (node (lf 7969822190145161576596) (lf 17046683748) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643761306) (lf 123710025212113) (lf 3408193)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 68727060930605) (lf 3457393)) (node (lf 828759099802173576) (lf 6241787981) (lf 8523849851) (lf 10469531676)))) (node (node (node (node (lf 1613965) (lf 11274977320) (lf 1613965) (lf 1613965)) (lf 90673421238059478307651596) (lf 1695943) (lf 14093884496544902398014)) (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (lf 1548473) (lf 68725718605853) (lf 3440925)) (node (lf 85837127663781805736280076) (lf 12953559213) (lf 1892455) (lf 3244369)) (node (lf 123708011454609) (lf 55531042054213) (lf 132507192090855) (lf 3506557))) (node (node (node (lf 13490069641) (lf 123156845821996) (lf 13490069641) (lf 13490069641)) (lf 4228259887) (lf 132505178546321) (lf 141304291786944)) (node (node (lf 1286293) (lf 1695868) (lf 1286293) (lf 1286293)) (lf 66524816023593) (lf 123160135041180) (lf 3244331)) (node (lf 2080595991) (lf 106115691405471) (lf 8121016361) (lf 3162463)) (node (lf 1384613) (lf 5436416071) (lf 13577312605488510795824) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 126456320278586) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622125) (lf 12618104422856248672278) (lf 3178761)) (node (node (lf 31338296188949) (lf 14362312790) (lf 31338296188949) (lf 31338296188949)) (lf 34638710399027) (lf 140202833862815) (lf 3440955)) (node (lf 8191210140627843104918) (lf 35738356260921) (lf 7449960491) (lf 3359083)) (node (lf 26940786647049) (lf 745549) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 113261375897744) (lf 12885917760) (lf 113261375897744) (lf 113261375897744)) (lf 132503030849705) (lf 123159866572952) (lf 3277077)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 9445746397716005191888) (lf 3547567)) (node (lf 87046201075363972919787536) (lf 141300197744825) (lf 110016382146554406048989228) (lf 3424627)) (node (lf 32438613270563) (lf 7315497029) (lf 8523833451) (lf 10469670940)))) (node (node (node (node (lf 882795696851353736) (lf 126455112319016) (lf 882795696851353736) (lf 882795696851353736)) (lf 103915460059301) (lf 53331750395977) (lf 141304358756543)) (node (node (lf 1543675923) (lf 688207) (lf 1543675923) (lf 1543675923)) (lf 103366442385556) (lf 68725987057741) (lf 3277089)) (node (lf 121508719730843) (lf 864795044787617948) (lf 15973802182) (lf 3391829)) (node (lf 3422855203) (lf 13691846853) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 11543707692) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 5704933395) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 15033172052) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1405189058262794264) (lf 69825498701911) (lf 3457325)) (node (lf 6375596055) (lf 17114341567) (lf 8121000009) (lf 3318163)) (node (lf 10846892702916925472774) (lf 4899512329) (lf 141303419363505) (lf 983047))) (node (node (node (lf 253969) (lf 139650460008506) (lf 253969) (lf 253969)) (lf 26941055115281) (lf 122060287959238) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 131956428636256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 94905178124558541550665754) (lf 8265145767599913156766) (lf 3326269)) (node (lf 35736342749209) (lf 35738356228129) (lf 16040943787) (lf 3309933)) (node (lf 3825541129) (lf 876611) (lf 13651140118577370775602) (lf 131951596797976))) (node (node (node (lf 5435957261) (lf 15033172035) (lf 5435957261) (lf 5435957261)) (lf 132503030833321) (lf 6107586587) (lf 3277079)) (node (node (lf 10404224882845128286226) (lf 1015928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 9445746397715736690848) (lf 3342661)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 131957302050988) (lf 3424633)) (node (lf 10994736881380318609451) (lf 14832771277) (lf 8255135803) (lf 126454307012636))))) (node (node (node (node (node (lf 1161964990027153414) (lf 94569274638376) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1417261) (lf 14832738445) (lf 14020088513050138345532)) (node (node (lf 5436088337) (lf 17046683715) (lf 5436088337) (lf 5436088337)) (lf 132504104607913) (lf 122060556427418) (lf 3490073)) (node (lf 120409073901723) (lf 11658900734477227884572) (lf 6913024035) (lf 3195211)) (node (lf 123705863938201) (lf 9445602263833815416992) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 62128917192721) (lf 1153061708313116862)) (node (node (lf 46730922074131) (lf 1695844) (lf 46730922074131) (lf 46730922074131)) (lf 12752191654) (lf 105180088500219139439820828) (lf 3522851)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 8121016421) (lf 3408215)) (node (lf 1351717) (lf 127008023060679) (lf 9372022478413690945710) (lf 11274616839))) (node (node (node (lf 42334217805837) (lf 109963645616186) (lf 42334217805837) (lf 42334217805837)) (lf 11745452199) (lf 1531274456545771540) (lf 3293443)) (node (node (lf 117658348617879) (lf 1015892) (lf 117658348617879) (lf 117658348617879)) (lf 12953526425) (lf 105784551419033653416149022) (lf 3326257)) (node (lf 14966595743) (lf 17114325179) (lf 8120770601) (lf 3490145)) (node (lf 15503532199) (lf 972891882211819716) (lf 1153054011731607728) (lf 94568200896536))) (node (node (node (lf 647199) (lf 12885590080) (lf 647199) (lf 647199)) (lf 62126769446929) (lf 123709622509769) (lf 3211535)) (node (node (lf 119307280507017) (lf 16107044964) (lf 119307280507017) (lf 119307280507017)) (lf 855787295844155546) (lf 1585320401457250336) (lf 3326271)) (node (lf 53330676293661) (lf 11806208975238779568160) (lf 68726792478765) (lf 3342703)) (node (lf 6789194545579406164104) (lf 1925339) (lf 8523800663) (lf 94568469331996)))) (node (node (node (node (lf 1613961) (lf 109962437656616) (lf 1613961) (lf 1613961)) (lf 59927477755949) (lf 778319) (lf 69826438225983)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 8855234388183685070992) (lf 53332555816989) (lf 3277083)) (node (lf 18143888187405) (lf 12685107373) (lf 6778560549) (lf 3342667)) (node (lf 106113677861009) (lf 811075) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 9740205152083120300038) (lf 11543371820) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8707709976289488437388) (lf 132506252353741) (lf 141304358772929)) (node (node (lf 10537345173) (lf 983119) (lf 10537345173) (lf 10537345173)) (lf 12752044182) (lf 123160135155916) (lf 3326247)) (node (lf 2214846487) (lf 11732696719070832476190) (lf 7584145481) (lf 3490139)) (node (lf 55528357437477) (lf 1646665) (lf 62129856716849) (lf 548871))) (node (node (node (lf 11611021453) (lf 117660227125306) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 1761367) (lf 3416479)) (node (node (lf 18143619768329) (lf 126458199326806) (lf 18143619768329) (lf 18143619768329)) (lf 12416524441) (lf 140202833862875) (lf 3326265)) (node (lf 12819095703) (lf 17114325151) (lf 7315742819) (lf 3424613)) (node (lf 26940786663433) (lf 972891882211819656) (lf 974931) (lf 109961363914776))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 123159866687688) (lf 3326223)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466155389082) (lf 141302345490653) (lf 3440961)) (node (lf 53330676293649) (lf 106115691421873) (lf 68726792429645) (lf 3482023)) (node (lf 828759099802157192) (lf 7315529805) (lf 8389615723) (lf 109961632350236)))) (node (node (node (node (lf 1351829) (lf 117659019165736) (lf 1351829) (lf 1351829)) (lf 90673421238057828838834188) (lf 1827023) (lf 14093884496544365527102)) (node (node (lf 14027071633) (lf 13422755912) (lf 14027071633) (lf 14027071633)) (lf 1515685) (lf 53332555767885) (lf 3490077)) (node (lf 85837127663781805736230924) (lf 12953559197) (lf 7449927751) (lf 3260753)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 11342651529) (lf 11543543852) (lf 11342651529) (lf 11342651529)) (lf 7449485359) (lf 132506252353681) (lf 141304291655872)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 66524816023577) (lf 1826911) (lf 3309867)) (node (lf 4228112411) (lf 140200686117051) (lf 8121098341) (lf 3211615)) (node (lf 1417381) (lf 44535120453641) (lf 141303419363565) (lf 819207))) (node (node (node (lf 11611119757) (lf 131953878499386) (lf 11611119757) (lf 11611119757)) (lf 35737416622121) (lf 12618104419007622332438) (lf 3211529)) (node (node (lf 10330320810210796666888) (lf 139652339056726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638710399003) (lf 140202699612375) (lf 3195197)) (node (lf 1318945) (lf 35738356260913) (lf 109412288176133265261609002) (lf 3457387)) (node (lf 3825541157) (lf 876621) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 1794139) (lf 3162391)) (node (node (lf 32437673631771) (lf 16107110512) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311931) (lf 8302034753247350751392) (lf 3178821)) (node (lf 88521357631641) (lf 141300197744817) (lf 132507057873069) (lf 3252619)) (node (lf 58827831877675) (lf 5167947789) (lf 8523833435) (lf 117658213859356)))) (node (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (lf 130303739125925) (lf 62128917192781) (lf 140203773386943)) (node (node (lf 1812127763) (lf 1695828) (lf 1812127763) (lf 1812127763)) (lf 12819308711) (lf 68725987057693) (lf 3359011)) (node (lf 121508719730829) (lf 1564735) (lf 15973802150) (lf 3424597)) (node (lf 2886000675) (lf 1630279) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 11543740460) (lf 110511187435657) (lf 110511187435657)) (lf 7449600047) (lf 5839151123) (lf 3227907)) (node (node (lf 10671562903) (lf 819284) (lf 10671562903) (lf 10671562903)) (lf 1581241) (lf 53332690001951) (lf 3522861)) (node (lf 6375858207) (lf 140200686117039) (lf 8120999977) (lf 3342687)) (node (lf 10847144907794660253702) (lf 5436416009) (lf 1153054011731837136) (lf 1015815))) (node (node (node (lf 385041) (lf 12885450816) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 999917878962077846) (lf 3195149)) (node (node (lf 10330428900450345582600) (lf 15033368672) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 94905178124558541550600218) (lf 9371950412022486253726) (lf 3211583)) (node (lf 53330676293663) (lf 35738356162593) (lf 130857723322538) (lf 3211631)) (node (lf 89462576903014139050622984) (lf 876635) (lf 8523817079) (lf 10201530392))) (node (node (node (lf 2214731785) (lf 819267) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 104576584825608357357961242) (lf 3293463)) (node (node (lf 10404368998033204142098) (lf 17046683768) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 9445746396616225063072) (lf 3227975)) (node (lf 123705863954585) (lf 9445602264933595545776) (lf 130307833036972) (lf 3449251)) (node (lf 102816082665643) (lf 15906513101) (lf 68727732019293) (lf 131951865233436))))) (node (node (node (node (node (lf 1155209) (lf 102265856147496) (lf 1155209) (lf 1155209)) (lf 26941055131661) (lf 8707854109071898083468) (lf 1711436585126035516)) (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 132503030800529) (lf 1810525) (lf 3522841)) (node (lf 119857371906203) (lf 12953559227) (lf 6778806341) (lf 3244363)) (node (lf 106113677893777) (lf 565315) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 105564659515436) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 140203706269886)) (node (node (lf 46731190509587) (lf 15436734566) (lf 46731190509587) (lf 46731190509587)) (lf 12752191638) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 8117414155484147122316) (lf 69823350956063) (lf 6913040457) (lf 3424599)) (node (lf 24741763391523) (lf 117661570236615) (lf 1974385) (lf 11543085063))) (node (node (node (lf 1207006483456327693) (lf 12482895930) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12819226795) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 1253401) (lf 17046683732) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 105785658228184424664121374) (lf 3178809)) (node (lf 10671579287) (lf 140200551866543) (lf 13282160192310947151912) (lf 3514795)) (node (lf 15503581351) (lf 7969930299079227113608) (lf 1153054011597390000) (lf 102264782405656))) (node (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3244303)) (node (node (lf 119309428072601) (lf 983140) (lf 119309428072601) (lf 119309428072601)) (lf 104466222637226) (lf 1585320401323032608) (lf 3350935)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 68727060930661) (lf 3408241)) (node (lf 828759099802173604) (lf 128657491869900) (lf 7986798679) (lf 102265050841116)))) (node (node (node (node (lf 1220749) (lf 11274936360) (lf 1220749) (lf 1220749)) (lf 90671650296583557193433100) (lf 909391) (lf 14093884496544902529118)) (node (node (lf 11879456905) (lf 13422592072) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 68725718605909) (lf 3326235)) (node (lf 85835946946058649289785356) (lf 12685107357) (lf 59930162274341) (lf 3178833)) (node (lf 123705863905425) (lf 1613893) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 10268844169) (lf 11543412780) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 132506252353737) (lf 141303419248833)) (node (node (lf 10537345173) (lf 1695864) (lf 10537345173) (lf 10537345173)) (lf 1515577) (lf 123160135155868) (lf 3408169)) (node (lf 4228128799) (lf 12953575611) (lf 7584145449) (lf 3178845)) (node (lf 11611218085) (lf 44535120453701) (lf 7584194609) (lf 688135))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 12618104422856248672326) (lf 3514795)) (node (node (lf 31338296188951) (lf 131955757547606) (lf 31338296188951) (lf 31338296188951)) (lf 106115288604825) (lf 140202833862871) (lf 3359035)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 7315742763) (lf 3359079)) (node (lf 3288670247) (lf 972891882211803272) (lf 974899) (lf 10201194520))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 123159866687640) (lf 3391763)) (node (node (lf 7969822190145161576584) (lf 15436021862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 141302345490649) (lf 3506497)) (node (lf 87045020344130017658339344) (lf 106115691421857) (lf 68726792429613) (lf 3359091)) (node (lf 1400875) (lf 5436448781) (lf 8389615707) (lf 10469629980)))) (node (node (node (node (lf 1613973) (lf 123156577386536) (lf 1613973) (lf 1613973)) (lf 90673421238059478307602444) (lf 1958095) (lf 14093884494345342271550)) (node (node (lf 14027202705) (lf 13422788680) (lf 14027202705) (lf 14027202705)) (lf 1515669) (lf 68725987057749) (lf 3522845)) (node (lf 121506840682651) (lf 106115557073053) (lf 108203214782563297027211302) (lf 3342673)) (node (lf 8265006124671624773776) (lf 11953940561512800755778) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 13490135177) (lf 126455380754476) (lf 13490135177) (lf 13490135177)) (lf 4228243499) (lf 5839167571) (lf 141303352131776)) (node (node (lf 47830433718291) (lf 17047347326) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 53332690034775) (lf 3375405)) (node (lf 6375596059) (lf 12953575599) (lf 7584129097) (lf 3244383)) (node (lf 1368103) (lf 5436416069) (lf 132507192107217) (lf 15435874311))) (node (node (node (lf 13758734477) (lf 12483231802) (lf 13758734477) (lf 13758734477)) (lf 62126769446959) (lf 12618104422856248573974) (lf 3227913)) (node (node (lf 10330428900450345598996) (lf 15033204832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 67624193466427) (lf 140202699612319) (lf 3244349)) (node (lf 18144022470681) (lf 35738356260897) (lf 16040960235) (lf 3195245)) (node (lf 2751766537) (lf 745551) (lf 811091) (lf 10201366552))) (node (node (node (lf 1140957193) (lf 688195) (lf 1140957193) (lf 1140957193)) (lf 106114751766697) (lf 6376104027) (lf 3211543)) (node (node (lf 32437539397651) (lf 16107143280) (lf 32437539397651) (lf 32437539397651)) (lf 33539064438813) (lf 9445746397716005191840) (lf 3195205)) (node (lf 106113677910173) (lf 141300197728433) (lf 132507057627309) (lf 3375481)) (node (lf 58827026554915) (lf 7315628109) (lf 8523833403) (lf 123155772080156)))) (node (node (node (node (lf 188423) (lf 11275272232) (lf 188423) (lf 188423)) (lf 130303739125901) (lf 53331750395921) (lf 140754603065566)) (node (node (lf 82814444134824463330082835) (lf 14362001487) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819308695) (lf 68725718556749) (lf 3391779)) (node (lf 6936696433977169445004) (lf 35738356244527) (lf 130857387475110) (lf 3490133)) (node (lf 3422871587) (lf 56630687899719) (lf 140203773452463) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 139649520484396) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 51132995624981) (lf 3252619)) (node (node (lf 118208171548823) (lf 15435874388) (lf 118208171548823) (lf 118208171548823)) (lf 1515689) (lf 69825498701855) (lf 3178801)) (node (lf 10805829787) (lf 140200686117023) (lf 6778593321) (lf 3375457)) (node (lf 10847144907794593103878) (lf 114912455614661) (lf 1153054011731837104) (lf 17046683655))) (node (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 122060287959190) (lf 3244301)) (node (node (lf 119307280507029) (lf 15033401440) (lf 119307280507029) (lf 119307280507029)) (lf 94905178115550791936065562) (lf 1843297) (lf 3244351)) (node (lf 35736342732825) (lf 35738222010401) (lf 1941613) (lf 3244399)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 8121147495) (lf 10201563160))) (node (node (node (lf 3288473609) (lf 16107044931) (lf 3288473609) (lf 3288473609)) (lf 132504104607917) (lf 14967087323) (lf 3375385)) (node (node (lf 10404369013426501148690) (lf 17046683772) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 6913040483) (lf 3260743)) (node (lf 123708011454623) (lf 9445602264933595545760) (lf 131957301805228) (lf 3473785)) (node (lf 129205167038635) (lf 14832738501) (lf 1711436586065690716) (lf 10469965852))))) (node (node (node (node (node (lf 1220745) (lf 105564391079976) (lf 1220745) (lf 1220745)) (lf 33538393350181) (lf 663631) (lf 2089087)) (node (node (lf 10805715085) (lf 13422461000) (lf 10805715085) (lf 10805715085)) (lf 132504104607889) (lf 53332555817045) (lf 3195163)) (node (lf 119859250970779) (lf 106115557187757) (lf 59930162520133) (lf 3260747)) (node (lf 123705863938193) (lf 581699) (lf 69826438324327) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 11543273516) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 101553901283135817486237712) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 16107044943) (lf 46731190542357) (lf 46731190542357)) (lf 12349390998) (lf 123709890977949) (lf 3260711)) (node (lf 8117414157133615890572) (lf 69823216705583) (lf 6913040425) (lf 3490135)) (node (lf 55528088969251) (lf 126457663258823) (lf 7584211053) (lf 12482723847))) (node (node (node (lf 1207006484530069517) (lf 13893058618) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16040452267) (lf 12544200348022960848916) (lf 3326211)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 12953526441) (lf 105785658223678075989245982) (lf 3277113)) (node (lf 12819095707) (lf 140200551866527) (lf 1925227) (lf 3539297)) (node (lf 126455515512999) (lf 936859236700815496) (lf 1007735) (lf 105563317338136))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494649641645491159056) (lf 119311441666201) (lf 3260687)) (node (node (lf 6789122479188201341064) (lf 1015908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637210) (lf 123710025212121) (lf 3375425)) (node (lf 53328528744465) (lf 11806208975238511067168) (lf 68727060930637) (lf 3441009)) (node (lf 828755251310133384) (lf 5436448837) (lf 206716307161144) (lf 105563585773596)))) (node (node (node (node (lf 1351821) (lf 13892911144) (lf 1351821) (lf 1351821)) (lf 90673421238059478307651620) (lf 1712335) (lf 14093884496544902529086)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 3959840787) (lf 51133398294557) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 13134568224772871192612) (lf 3211601)) (node (lf 123708011454617) (lf 46734412161093) (lf 110621361578709332299202606) (lf 3473789))) (node (node (node (lf 11342585993) (lf 117659287601196) (lf 11342585993) (lf 11342585993)) (lf 3288719403) (lf 123709085524113) (lf 141304291786976)) (node (node (lf 1253525) (lf 1015887) (lf 1253525) (lf 1253525)) (lf 35737953443865) (lf 121510666272924) (lf 3522857)) (node (lf 6375612447) (lf 106115691405487) (lf 8121016393) (lf 3277149)) (node (lf 11611218085) (lf 4899528773) (lf 7583965233) (lf 14362001415))) (node (node (node (lf 112710479126669) (lf 12483067962) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 18143619751945) (lf 14362280022) (lf 18143619751945) (lf 18143619751945)) (lf 1531963) (lf 123710025162911) (lf 3391803)) (node (lf 14966841503) (lf 1581121) (lf 7449960547) (lf 3228009)) (node (lf 2751782921) (lf 647245) (lf 1007715) (lf 10201235480))) (node (node (node (lf 1695903) (lf 12885884992) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 119311374549144) (lf 3227925)) (node (node (lf 7969822190145161560200) (lf 15436054630) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026797) (lf 141302345474265) (lf 3522881)) (node (lf 87046200935750735069642768) (lf 141300197744829) (lf 68726792233005) (lf 3391859)) (node (lf 32438747504683) (lf 6241755205) (lf 8389615675) (lf 13892812828)))) (node (node (node (node (lf 1613989) (lf 11275108392) (lf 1613989) (lf 1613989)) (lf 97318390292645) (lf 1712209) (lf 141304358887615)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548453) (lf 53332555767837) (lf 3178785)) (node (lf 121506572230805) (lf 12684992669) (lf 131407143297191) (lf 3375445)) (node (lf 2885984291) (lf 13758963909) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 13490266249) (lf 131952938975276) (lf 13490266249) (lf 13490266249)) (lf 7449468971) (lf 6107603027) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 14362001492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1405158271937216536) (lf 69825498701915) (lf 3391789)) (node (lf 4228112407) (lf 12953575583) (lf 7584129065) (lf 3277151)) (node (lf 56627600613411) (lf 44535120437257) (lf 141303419363537) (lf 16107044871))) (node (node (node (lf 112711552966797) (lf 12483264570) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 119311441649815) (lf 3326217)) (node (node (lf 10330428896601853558792) (lf 126458870415456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 94905178124558541550665770) (lf 140202699579551) (lf 3277117)) (node (lf 35736342749213) (lf 35738356228145) (lf 15906726059) (lf 3244397)) (node (lf 3288670217) (lf 876623) (lf 679987) (lf 126454038577176))) (node (node (node (lf 2214731789) (lf 14362001475) (lf 2214731789) (lf 2214731789)) (lf 97318390276241) (lf 6376087579) (lf 3227927)) (node (node (lf 50031738724379) (lf 139654083887216) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 9445746397716005126304) (lf 3227973)) (node (lf 123705863954589) (lf 141300197728417) (lf 131957302051020) (lf 3408249)) (node (lf 10994736874783114616866) (lf 6241755149) (lf 8255266875) (lf 10469802012)))) (node (node (node (node (lf 319495) (lf 11275305000) (lf 319495) (lf 319495)) (lf 97318390243469) (lf 62128917192777) (lf 140754603065534)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 12819161239) (lf 51132995575837) (lf 3424547)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 15503769766) (lf 3539285)) (node (lf 6644129827) (lf 98530627489893313900199942) (lf 8855513644349823500462) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 51132995510293) (lf 3260675)) (node (node (lf 14429659287) (lf 16107044948) (lf 14429659287) (lf 14429659287)) (lf 1515673) (lf 69825364451415) (lf 3260721)) (node (lf 10805829783) (lf 12819325103) (lf 8121098313) (lf 3408225)) (node (lf 11745435815) (lf 119311039013063) (lf 1085498367919390896) (lf 85772107743256))) (node (node (node (lf 253959) (lf 12885549120) (lf 253959) (lf 253959)) (lf 35737416572945) (lf 118761685827734) (lf 3326221)) (node (node (lf 88520954929289) (lf 139653010145376) (lf 88520954929289) (lf 88520954929289)) (lf 94905178124557991190806554) (lf 1585320401457348688) (lf 3277119)) (node (lf 53328528777241) (lf 96716463925156082222497824) (lf 68727060930667) (lf 3285391)) (node (lf 92919941079177) (lf 1794253) (lf 8121147479) (lf 139648178307096))) (node (node (node (lf 5435957257) (lf 983107) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 14832853147) (lf 3408153)) (node (lf 102815008792731) (lf 68723839311901) (lf 7181475939) (lf 3342663)) (node (lf 88521223381137) (lf 9445602264933595480224) (lf 1957999) (lf 3506553)) (node (lf 128654538801323) (lf 15906480325) (lf 1711436586065690684) (lf 10469998620))))))
set_option maxRecDepth 524288 in
private def p2296181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abe2cd861e955b15044094aab8bd21802333c75f0ccd2aa620084aa954f213442c84b9109524fe218893e929b25343f24aa58b2a170a551c109095d2a861668382953f0e8c22c4987886a261c2f34a9d886a110a54dc09f01d126ee15282a3017626ea54cc1bf05452a5e2e185c5080215541f24a338bb628ca4aac57f12a92a5619b833500e12a4e4a687e093230a044c8491986922462548c42f09f12a3e05f80ec93331c843ba47798f121812207c415081e170a38ec71d1332181238cc7790eee1dec3c5878d0e322a3630085d108812a2e21a8452951315b42b488e2950f002407344b187c612aa256c4b107be12b2542c5e90bb62a0e3c48600950317343c489da94ff15640ff4a7d8382165c28d4a7b850a29e601e81e894ef0a7c0f44a758f1a17f2539c5e90c2129be0268a6e94e327644f08a6f82fe049a37bc7730ded29b6434853310dd29ae0e1803f03d119563b9865494d30d0c30f4987930e1102533c5950a31264e160899294cb17bc531c49b0c01266e16382988e171c2c1ee46838d06266c2f34a61836a0aaa4cac0d912420da2486c2a7054a09244ca47898f1224342f34a5f94b227743004a5d86260a6252dc03f0791296624a844294af17442214a558c06294e4ee844294a309ec13580709217242c0334a4f82be1392526c9990d05292e2b285fe8d031dec34046858f02036c327c64f0d09198e331806694930c6c51b4a47884e2916033870d0f061982521c1c3054525ae4b584e49483107c27247058e0a0f7251fc15d06c5252e4a58718947b10d42204a3b82d2035251cc391131d28de05f82a4946b00a406d4a338bba23c2518c0bf058a0a92517c057024d037e06f81e2945b177422f88f094570bbc1b047078e5e19061ee86410e0d28a602b822a944f090c1004a2581aa1dfc511c7450d0524864908680928f05ec4a34a21817e0a9a50fc9c30bfd28764978360943705a44b785fe8e431e5c3904a19865a0b9a50bc47f020928560c58281059a0e02509c0670656199c3af86de921f243c2ff4a118286283e0488070941b16542e189f7067a13443114a0b8786282600583ca940f17742f34a058bb6179a501c0bb00e12806138807093f727fc4fd87fa93ff14cc3fb49fb93f61fac2f385db0bba177c40087f90fe616544fec3a30a3127ee29c87f693f3070c28d49f7850e09cc03849f5886201c2380c091048201c231bc6370e020f7222fc0bf08bd27ce2c184b90c2527c63c2863893df0b9c240862493db17a42ff49eb80fa01ec1b349e9886a114230ac5d70889184e30a85c70c25279e2fa82d693cb17342e9861093c7179c29c85db11d1278602689d893bf24bc1b249dd8f1a1c6e3bd871a93b7174c30049d98d2601c44ebc0ff06820b9a349c1fb0d25268616389a093ab0e8c23049d38e060f724e8c30b05cd1a4e19f82e48c9b193434949cf85de215a4d6c8dd05fa20c2325c369068e1ba42e5864b0e3211121a3c9ad0bcd0d161a2834700e12736266862093970d041524331865e0cc24e4c4b90c2126de09e82e985ce0ba40a089b6938f0d0c15249c58bbe179a4e1c61113831e543c349bf86760cf403849bd865a0a924ddc1bf00e126e613881e8936f091403849b58bba177c40c83a310251a3e3c5868e936706b413c81ea93630d2c15249af8386079a37ec75f0df9117e1d1845e935b248c1b449ab8bd215b42ff49a98d6e1dda4d3c5ef0c0126962e886009347085435c85fe934309d44cfc1ad03d5267619c861e933719343bf4331866201c24c9c1bf132526663a28790932f08fc4cac14100e1264e19a82a08d2b193c34a46b98f1e1dac35c499184de01c23a4c78b0e9119ee19982e68c8b191433d498f886a11124c6c3a30a3d262e24b84488d0f1e1434346b78f161ada4b2c9650e3126264c4827504f221b24c4c825050620da4c3c9170eed26160d68832930710b41e5474b8ef61d2a4c0c807031e20524bfc2c90596201a4bec467119d1a9e3af86a68ce71e0c339497b81860a924bcc7950e7925de0a4810492eb019c1ee866312e71e14381497185460a9c0a580c292df24bc1b4496d89c225ae37687438e8a1d0a4b4c4e112cf1e244b2c78b0e7d258e3f58961892e058c27047958f2e1e524afc2af06cd257605982a492b71dec3bc4959897213824abc15d06d12556259860c92a7070c28f495188a2253e3cd87258ef61c924a6c4a9094e0f924a5c78b0cfd1db62ec86010eda1e5c3c34949894218024a3c18d00e125163b685d89287019c01586610f061942335c04d0455192603386490cd5250624d84e0927f013404b493d82fa0644038493b871a111249cc285007207a249bc64d0e3924d61008226926305a44984933925e0d8a498c3630c0224be374892d8f161e22495c43309ed24a6163837a924f06c40f5474d8f2e1d32492c36312471de4490c77b0dd5247e08780f501e6247600180670c721e14331491b8226043c02380f50cba18f6001863b8c7a18ea377c64f0ddd24661a58070922f1e2c38c491580060f7431d87730e09244e2f785fe922310cc14285c2921f1e24486c78b0eed242e33087830d790b8618782e1044d24260c3817700e1241e291853b111e070c4054905838607a2481c843109e21241c884408917122c25a84e0920323fc470852911c523fe299852311d5) (q (ReplayFast.packedGroup 6 0x25d25bac7b710fa25d25b9c7b110f225d25b8c25f16df05941b44b6d881a227c4538b630c4e22ca5b5c5ef0a9215845b18b6496d31fec18b883696cf1fd418b883096cb238c46a862711d12d8e2ed83210c1d1c1e2b288ba843f013415d8a95043d128e38384a296c30c6c1524b5f86260c443f14b5d81621fd210fca5d043e0de25adc49d0ace17f25acc4070816137a5abc389070a11025aacaf1162625d25a9c82b0f4a209c4ba493b813e24ea5a8c8a110f61ecc4ba4b4f9696207a5a6c94301b52d2e5a088f896670a345994b0385760e0c581837c969305943214b47801a08aa5a2c4cd125624643114b4387de1c2a5a0c53b11cd2cfe5918b3d924628120fbc55103ed2cee02b8404967301141084b3785760ce41514b3586720a92599c28f0c7922c645883e4966305a41b14b2986362ca244dc89b07c92cbe21584f6915322a41f24b2d8bbe27a2595c42d09ed2ca615d837894c30c6c5304b27804a059406d4b2585e2058c1b144a587de1292591c3210f152c86119860e963f121c2704b1d8172036258dc01d0036036258cc3e907ce112258bc4070816138a397c0b5051a18f21f7c44307de1112252c6410e5e1292396c4750cc2199c3968737098610d44c7844307de129258ac47509852c4e1c4838508892c460ac831f06c52c3e129831d06c12c360ac813901a911d621b8475088511ee21b8487096e11ea4f8c435087227c405c46f38cc2198c37986390872110c22283ef07292c2e096812f0c212c26206840b0c192be62fa84bd15f12c1e1478638901f203c1f24b0583660a62581c33713ed2c0605887fe95ff138c2d5861295fb02cc06a4afb886e121c2214af98652184257bc5e3119d1e5e02b879681eb03d416e4af5842a083c02281f30c6e1962579c1b501660aaa430c86107c92bc600e801b01ad2bbe1cd857f0a312bb619183250c852bae21386370e192ba62fa832113912b9e0b4815d0fe92b9648b844895c7029c24b844295c30a9412481c6929f18344a7844c95bf121c249870a8833108420c8a709393178c4e44add8bc2160c3074a978c862a4e37d83a094e312dc25e8974945700940b380da93b3014c093425984b2010410a49d38872110a4dbc47701f51d862fa860f05be08dc2a880670ec216323cbc0b1024d048e20d8974820f041c091478b84ae28aa3c2c73d09661382145c06905151e0e2cd85188ef7126c0b1810e8ee723543b8c53b10291dbe219862709f51dae12a855f12e919ae187866a8ed317a43ba87810eee1e54377892d14e60d8c1b08601025e11d426180810ebf192439d4755865a0c1c161837914a202ec152475386860baa3a8c03b0862025a10ec21d04360062171c02f012d09ae183826b04f60b8a3a7c4ff12891d1640b856510350b8e198807101fe0b8a39cc89b03fa0f92398c30f13b11b9623389b6875310441d443a588220e921d3c411074d0e8620483a0873f10241cf43a1870e0e821cfc387073d191e37286468dc71b9437146d98dca1b62365c6e50d951b0e37286c28d571b94355468d8dca1a3232fc6e50cbd195e372865687bb1ce41ee40678e72019a001c739000518fe3af863e8e271d7c389472b8ee61d3a352c7730d4919de3b986768cdf1dcc33746fb8ee61bea394c78513a518e63c286388e4f1e143aa46f58f0a1bd2369c7850da5196e3c2865a8cc31e0c33046f18f061cc20d0c6f103411abe37886ae8d771bc435d45d98ef61762336c77b0cd91a863c586a08ccb1e2c332409d8f160272367c78b0d9d1a763a2869c8e131d14393469f8ed61a7a334c76b0cd11a8e3b587688aa71e5c2a9447b8f2e11ea34dc7970d3517663b885d88d431dbc2ec45538ea2154a34fc7530aa511ee394847a8d3b1cac23d43dd8e120f720d0c6a303411a6e34d81a08cdb1a7c0d046698d420682332c69d03410276336809c80cf19a403346618cc2019a321c66500cd000e32180028c7f18fc00146478c8e000a48fc2f5123d28b61878a7093770b144dd440f881e2a5a506c62b14191c0e206870293c30c3c4f049b78bb628b2037c06f136d250e00d8942929b203c5494907908e25322c7c40d0b1d06f629c8906803f007c0de41b9803e06e205bc01d016d06ee00f81ba884f101c2134395870a0e522c6c40d0b19131e20584c68987102c26144c588161312015c01b00550e8601083a0873f00841cf4425880e109205cc01d017128461a186248e0310543804413882628422cfc4150b3d168620a85a089b7104c26d44d9882613622d1c4150b4529fe1238a7e822f045c50b4adb867218a41c04ad994ae180252dc3a314b5199e333806693e3000c4f8867495af130c4b9c3dd12e61cca31cc63900052b562f48ace95a714ec2a088e2959f125456746cd8f2e1b324cbc091132d2b462f485db159f1e242fe49458f2e2512136c27f04da01c249fc55904011a2601d893e8c7703ec001863b0d111c0e1ee858d0e061e143ad4acd88d210b42794acb8f2a1dd2564c0c10549100e2008403044d2b1e2668624958b294c300445b817e116a561c03f01dd2b061878abf83fa0b9255ec5930c3d2aee04680189573155c1724ab7820a0b9a55ac4c1097e25d2559c60f0bfa15fc2ae85c0956318a42ca85bc8d2f1a5c03343ad89be0eb422646bf8ebe1afa0b6c06702da1a5e33087830d2d) (ReplayFast.packedGroup 6 0x4fc4ea4c038c5a10b42e14c0190aa210c29c884e97ff179c42a49f5954a2fec4fa470186720df41bd8bd70e012ff626686270c392fee2ca861d029e187a5fcc4170b8526c605d89b097ef24b448b84410ba2180a5fac9c10c1d2fce13c85bc97e317ac2b185fe97df190439b84c6934b24b448b8495134a29625f6c73309892fae24484990e512fa60b48be7892a13824bcc61112f213825f2c0a30c712f8e246897497c317b43004bdf82d625d25eec25f02d60da25edc92d0e452f6625d84b512e92f5e09f82a4978306140ba8a9517812f562af8bd48ed709543b5897517ab17ac2ff4bd38b0a16044ba4a5f886a125452f4bd18bd225a64b48600979f112c4b84bcd8ac225d25e5c15f1281185e30b8bc9849a0d325d7cbaf0e7d259e4b386048133026405b4bc78bfa259c26f4bc5897212ec5094bc385fa0d825e0ca5106f52efe2d581230be2183a5dec1b103c9254615182a7063602cc4a886129777070c1534bb98cc21964022496592ca11025d9c5f117652ede21a844c976b0c8c12a8366976717cc4ba41238846048a5d8c5d50a1d09062e285bb0482168a5d7c9170885257e0b4895e975b02bc14c4bab830a0a041c14ba9922e1c8a5d3c3eb12e92e960ae844312960352481c43512052e8e0ad836294a7029c2508a53170d2e8612e856906ca24bc2ff4b9f848607fa500c28514012e7608781130266011c32d866297371bec3824b97885a0f32501c2c3152a0a8c15281c514052e5615f82a6957b189c1a18abc971f25bc3024b838bc612e43064aef8bc61c843ca844d15de18325c0c0a70942243c5c34b7d84fa0c441c14b77855e029c0ae8a3496c710dc2468a810c012d161888b8e941b125448785fc92af09844ab415581e605540874931892a10d42f184b914b2114406384e08fd71254498421f8a76087c42747a9925a180210fc53b117614ec10f87d48df303dc23d421f843e0bb45a785ef0a8214c42a1853b056a1be43d48313168a27ec3fa87fb0fde1fac3fc87750eee18b42168795125a2cac50685ff09662ca4400855d0c1a15fc2dd4b45814e12845c3878d0e36256c2218b3f8b96179a3d4cb4f0f52087a594c5db0bbe28cc44b88d3085a118c505c3a314152b5e2508a848f5314ec2a185310a82238c37c82b505da17bc4348ad70f52179c3ba87810eee1e54377892d170e17fc30087f70aba0fd4246831717362cfa522c6490ade158c246870a921f1e3438d84488df30ad417685ef092a1d5c30085cb0f1a1c6c4ad8ae313f60c4c43484950bde18043c8874316b21e3438d87930c9e1bbc5878a44843f14ec10f88ba85a7243c2f3421f969e14ec37c87d50a8214ec471821f11462c0a10fc53b0a82238c15a86290c5a087c3b982b5092a20cc47482f71509087e3168773092a09f410186291142228c43d88e90bb62a1456885e705f21dd43bb87f70f2a0b4c48b8b290a921d641f8821f08912ca62ed85ef1652183a540c78d0e36110237cc53b0df21f523abc49515051be65a78b450eae2a042f7853b0a6215045ca8601056a1e344ad85e711c61ea42f785410a8614ec26e86f917392a0629d85310a82238c15a8b95092a123424e8b63150215742f785430eea1e043ca86ef16fa2cfc42e887310ce10b459585db12aa16ea59fc2b50bde2dc45878b1117022e0c59f856316ed2e0e5a98b8310792df62ae85310a8614ec5cd4b63856a14ec2988b950bde17fc3c6895b15031ea42f3491d91160e8c46347a98bbe176c45188e10ee623a45be88c88eaf2d3c5a2853b0a8615045ca88e3123a2b5c37cc2b50bde12543008a810f0e1e4c3c687910d9a1bbc327871b12b61d0c5ab85e716b2172c5718a59088227ec04f80a307e204841ca80f10df21bdc16e82d90eae153411a8571148a07c43d48646923b0ad429d8541172a17bc2ff87870f261e3436686ef0e36256c2f385cd0b96176c5b18b5714aa027c05380a313f6048407882dd05b208d45cb883d0f7a21cc45981f116e22c4448e4b978bde189c5ce4a4596e22c440b48b97163629125cec2b50a7621a441987731437095c50d4b638bb612545b24b45856a14ec2a185310a822e542f78203168a18042ff8495091a12742ae88e310d22b5c450887b17361d644748549140a2b2c5b14b9b911a23843b9842d173316542dd4ad790d20ad456b8a0516c92d1615a853b0a8614c42a08b950f261e343c886ef0e36256c3a185e70b96176c2ef88691142238c45187b311c223a44648b71161e2c442ca86610e1a2e5c3b9862716892e5e0b4849509ca11041f38426972b0bcc4344b93846a08425c8c8230ada213a5c7c37d070609ec4df413995961842095c12b027213825c6c49b0fe12e2e14685010d412e2614784390d412e1e2f782f912912e162c9861c970715245b14b81881a2d8c4594b7f8f421fa44ba4b7d8b2a2d125bdc49515092de63168629109a216424a8ad096eb095c5b9c16906d12db6129832306c12dae0148394843f027c10f47598ae20f743ac42d38f2a17bc25b847b05a629ca10fc21f024d16262c4860e95af1ddc49689170f02193c37787750f2a1c8415a85ef05e62c3c2ff8601092a0fd42468b6b16222db45b88b55087a2dcc5ba862716ee176c19083630c22031c5bc80210f56114c56b4b798eea1c844ba8769070e114a5bbc7bd1106))) (q (q (ReplayFast.packedGroup 6 0x1cc62088730866310441984071882201c2484c411121133ae24487288807015c11184030026049a674c07315d9339e047809503d10fa627083e909c50e3e1c784408dff191c37f4ce583622eb2671c2c1054533860d6893c99bf027c14c4cdd8162297266dc1ad19b302c466bc2bd0531277e4ef860499ab159c3024cd38162014c0924cd184c20d82667c00502393336161818106f1332e25c89e89993014c0558126998f27742fe4cc5815a2972661c5010d3533061ae835112f132fe24d8301150932f601980ee9247248c4af4cbb994e1baa65cc08512e932de0d882988453014c1144cb58a922ad2659c16b0c9132c624a8c8387221c620d7c1af190532be0d78b46995b06c44cd4cab835a266a654c2030af5329e4ad85e6994b24bc5e14ca384be0d92650c25b12e9327e15985e6915b0acc0ae8346914b05a4451c9250bcd104620888ad0a46228a208c4111149105615d837a882310542088518993b314c630807099370bf424a8b8e99330bf45e1892f1355325e40d8ad311e53256056829899272044648c8bb0a762302647c8e511e6159447c4c8d8bd22722296cc8d191e238429688e2991f149c29b88ea991b205c40d85211031322e2e385fe991323ec46d862711e512c61f084b093a7028c4e943fb8b860fec2de4c8783de0b6a642c56d0356268a641c05304553206308823b0c19059e0b3802501b131fe1c1837d050e26fa608c917125a304263ec10105cd31ee0c28c798092049a63bc6670cf202e263ac02901b131ce2508c71886a2b1234bc2c3054905be34b816e98df15d42b988b08ab707f42b985910ab52efe1668ba58072039a5d0c407177d2e0e0538ba493e30bf45d04987871227c22bec5df130d0eb624a85e90c021e1c3ca8b830e4210d42f184b9089a1e3438d84410f221d0c1d689c9047627a409b840d003a138426f80830c861bec1d083e70cc21c342c184268af315e41f0857c8ed7098c3b546f396261bca396c40b0e5925462f18950980b2c5c60244198816106262ac5e318a92f162058bc497830c545e04bd3881a2f4a091c40702452f662058bd8956b102c55a494f8bc6253a538c40b14e1259e17f896693e300744f84b7f8fda2dfa16fc28d05bd117e233845e94cb0be45324bff8aea2ffa5b1c5ed16c52dc61578b70964f0abc59346f98bf21be23bdc2ff0ef530c63148c3088f717cc23d406f80d201ba423c84707c931b645683e485bf17bc0f882de98d70d841b4831d02d6190a45ac8b507c92e5e2348b96974b12845d2495783f60b92202c47d09b5086e375836684330abc4ab42178096005c0048219042e086c1738097080a04540824c6985023092633c32d054531960e1898c98c72a54564807098c306fc19f82a298bf286461182a498bb0a0462dc02f03d53166176837898af24b43024421884205ac2724c55897227242e8844c98a70a9c0a582a298a317a43064c298b8a30a42e14c4f81621fda626c4350942029c52a49678936058c4b34a8d922e24b4546441f883e312e0af849b12cf259c2724c49837e0d24151499f84ee00bc4cf4c478ad227b24aac41700460f1a30bc1c30a360a8c153814b0c2d06e61d189fd12aa11620cdc4fd0bc21d342f489750c8615842c385530d4a14540cd81b8988b1784191858b0c1d310e1ff85c4975f058c24b8bae8d731ae410740c98bc612e40644c4194fe189238ec0a709421c742214ba9814e03362508ac4819310d406480d1019a2ea452c4c3f984629fc3a94c3d86b225a261dc169019130e617e89aa81931254270873d0e7e1c8448b89e901922a7261bc57f0a3930d6431825d105930ce1848b7906f11b0e361870a97532ea44f44c318676166430f4baf975e1382617c03703d530b618b8298985729340694c298aaa168a613c15f12d1309601e81ea984705140614c218996188260fc0e9000e03b260ec4950c01306e2508a9c9833079404681e6982f17a460ac49b12d1304e2f48a62941f06c44d747ef8fde0f924b2c96509bd04f609e8a0e85eb0bd416c4c1194ae17f2607c5eb0ac217fa5f0c2cd050209bc54a8071055302ec154449189222f824d7c2c5135d3036299826498170b1405d80ec981303bc09f80ea980f0b140e181e901de03ac09f8a00980b08c427284e1010a04ec32142018456088c2b9820096f306145bc4c038b2227f2600c283058e079256ac5910a350dfe42a837f0bba177c2ed88511096216456a88530b2a21544fe851b1086070c2a1880486ff0dfc42b4bff84f228a21bfc37f17572b544294b7982ea01c256ac8550a66213a1bfc85506fe201429d884e86ff0dfc41f82bd05fa208c0d682ff0fca0bb449ec0b105310dfe6008bff05da2154423884f0a4614ec428880505060dfc411856d06021f94163884916f20dec1c18bab031226fc4268ad510b10dfe14187750f2a0bb4423837f1806213460284170862301c42c893d13fa212a603c629137e187a49ec77f0e861dd42f484b9127a054c2714c05850621542e185bf0aba2de4424493d8f2a272418d8c0686ff0a0c176857f0b22165c2ca88590bd2183430784b3063630141bf862d0b662a9c49a83a3127a301e1638378927b211c0438071027e11821bfc85910aa211c2e2837f0aba24f4568884d092a2122602c4b30b2a165c42385b7085a10c41bf8aa700e2) (ReplayFast.packedGroup 6 0x97c0b74ccb94e632d61aa84e098ab0e1c1c48877097211325efcbf117be35b203dc07b02dd27ce00e802108a9138e2048387086a12e43bb89170eea1e544f989c90c2617c42f9858b18aa10243bf87430f021bbc1b383e909c6094c1ce870295972b2c5024c5582b605ac5d9866707de19e404c42a1867e0a8412182e489c70d9c1f484e304be2baa5fcc67715d92e9e15582e514c7090c0e340059aa2353458780051a9a298c46f88150fea0ac450288df0eee24b446e85e905fe180425088b894c72fe40028d4d14c6208446982b1138a20040b182b11166220c3de87770efe24b43a1848b11fa0bfc24d8941068e180430284e50976097c12985eb174d298e6a68bf9000a298c5c6881f102635043f04b9b82c634f25c6c2b11409298e6a68bf9000a1dd43bb8721125a2e6c0598b8d103e1f842f482ff14c52e361588c55171a0bfc3f887f309722cb25c6cc55150a354c5c64c5591a2332c4614b9b800a2fe43ba8795057e0a9418d8b9b103e32344094b9b857e0a9418d8d4d0a220ac43ba87951ad6103462a87810dde11ac65a83ab1ade0bfc46188d1092e2e6a6b7c77518aa1fc43ff87f3092a2e6a6b6c2b104ae0da25fccd4d08ce2fe44108d5b8a86225a658c2ff11f92fe623380051a9a2fe440a854311152fe615f80bf054a0c6c6588633140a0ac440f881110161f842f4849702c60bfc300853f0f0e1e4c3c8881b0f2a1bbc3a1860f06ca13942bf824f17f132d61b181631ab61fc2658ccff103e204440587e1102e0bfc65840059a9a0014587c807087714ec43440059a9a10ec46f88790f62205446e8005056217a44638a050eea1e043bb87950dde24b445c8d6d109a0bcc1908b0f15560d844f68a730c1e127412f8cb49adb237405682bf061a0a6446a81b3187220c221dcd4d08762c8e4108aa78a7623a221dcd6d1a9a001459183ab08761cf43ba8a050562324c40f88131a6e125425c835d09c110ee15f87210f2a10ec6ab86ff06360c841528aa7109621240598b2c8dff17a45398c8d154e204c45b82f305621d5a21dc1b5015a0afc288830d0532068c6b780b3053e0b940f6843b102622dc4688ccf0562354a21dc7210972114459684550bae0e2421d87ad11760e8466186fe999f234417e81b3105d2c8e23580059ada07146a682bf1a6602b405f8467054a039c6b78ccf069a0bb418b8147000a047c2428b23140a0ac40de881696471e043bb86ef125a2aac40f885710760ac45914d6f857e34cc05680e7061a00b469a4d6d9a9a0afc151831b1ade237c40a88dd056217a42f387750f2a35b43074d6f9a9a2e5405f80b31ade208446982b10bce1dd439088c515160e6c28f4d7185e617bc3ab4d6f857e0a8c18d8b95017e02cc6a68d6f140a0ac440f8813097232343ce8709165a20426b7c2bf05460c6c5ca80bf0eea1e546b58d6d8afe146a6b5c60f0c2617a425c88d09ad3217429c88689acf03840724d6584be2bb26b1c15702c2190a6b0c3251745357e25c8bb6952f102454b4c558f2a1c841c38c5510ed357600e802115161eba5cdc77f0e861dd43ca87210972272462a857d09be17c42f983a107ce2e6a6adcd530ffd35663218aed04a60d9a6abc8d115d2215a667c2a7054a039c0e28cce9aab056c2704d538bd21d5a667c34d028e333a6a6cd4d1aa3070c5ca80e3141d353615f88db10de23ec6a687fd02c635244be88c10972353e24b84e10e7a1c843ca89e901660a9418d8c8d11f135166a2881c9a9b23ec43788db11f2350c6a4897d1a970eb44604d4391f202b415f8d429a9320746a3c8931a8b14f44724d4385da0bf469882989a8312e469fc1630bd234f624d82ff12d12a1e0a08a869a7712e457487990f3a24b438489e9118620b461c88ba9a730b140e182a718a6038c68c4d3790260eb44084d3381c234ca69acd3513ae01c269ac1c5067e0aaa072c0e51a6705fc4864d31836620e2697c1690b8e12543f5860912d134b60048017078d2bde57b88fa9a5716741a486249a530b9417381fb01fe01c2693c9b113ed2f860e18be09a4b123457a41e983862f840f44d2387fa12aa690c18b02f201c268fc4d30c3934760bf8070983b171c60e4d1b82fe02ac0734d1994022412344c27f02fe1a2204ac5bb012a16f268bc07112322b2268ac9191375344e48c82a3054a0714688c0bb00e1343e01d807094c30d8453081da9a1b132445a4d0b8b2a1472684c3431399341e09d8a129a0334042ee85df1195340646785e511d9224668088e30a722242682c10107c9340e1a182aa9a0314fc299888c99ff150c29d888c99fb166c4ce4cfb850e10c42074cf98b2a2ff254fc463153d33de31388f496532ca447b44d79232188430f84d719eb16640384cf3874e1162380c701133933c618d862099df09745b94ced8b2a146a64ec5c714c510462088c9c932310444c84c7f882231fa619c411186504f6208813c97c310445f04c638822318a5e0c411178127d620889f4980f10446034b7988222de25a2c4111689280e2088a02940310445004b0388222c0a1f2c41107c929462088a5084d71044135475588221d5254ac4111529265e20889969233104448c434588220d124dfc411137d26ee20889ba84db1044136490d88222432516c411145927de20889f693c310444f049478822251a174c41105d1)) (q (ReplayFast.packedGroup 6 0x36162f984b70c2132d62f984b7196a1842616c0ad1859360e1cb80189b03256c5024d7f8596237417f8d7f015a1fd26bfc2ed1aee26b26bec4fd128935ee5d8878c9af306a431c4bb18e961c6c5d88440992b0b2c64a87fc9aef06b414c4d7591f220e446782fd075935ce17e8d52992b06b464a4d55849e07aa659c4bd1aa92c161b38adf89ca08cc5d047038926184c6b28adf0e0632cc582416b82d60d9c6b7c08509c935ae1658ce49acb103420586129ac32e842724925924a28126abc16305fe0d8a20ec1230b1a1c0c3b1841d0c9135460b1849b1a8530f641d82f310452ece5e98bb30c1d2c1657f83668f5302bc582435d8bd20d741a88c3c86bb17a453989790f320d743d44ba1810a019c5d086c104c9353e0b5825b06cd353600b83c89773150447a407580ea2ee26a5c25705f60d826a1c2ff1a8532ce0ad8cb29a8724cc55546718dde348a31fc5e916b62f4a054c63f0ce202a26a0c3e70881348e12b8bc28cdf110438284390cde02a25f5c053024e047400c847f1a452c8e4198391105103ae5f8860117d6198a002c0eb006602bc0758005058a06c459180ef1812065404881ea964700cc05682c501de30240d8817f00e206fc0f1899705452ba612e834681d703ac507cb2311f503ae075803301d6283c5744d3b91b6302e46a853311b12ba600280eb15d2302c4768cc191c2315629988ea9817302c290890111e5302e48088e497bf0b142444ae9858a2b5e49382c513d3280414280bb121a302a22ac9e908aa0e7444340778bd2095c61c856d134632643c9832506461bbc1b4807702dd27ce21883ca81d703ac40a886711b60ac445c8a050eee24b446e89f30fea28b617f8ad693e70afc08480ad12c620c45b38b0492c730e446a40eb81d61146403843b887621ba150c13708a103ae00280eb0dfe233c25c82bf11820a843fe81631a9d1bfe15f8489815e333a150c2bf015a258c66788ce81d702bc00280eb057e333c150881f0bd2204c25c88111a6e125466042a19026207c2f387750efe1e543a180e5102103ae1588a0501d60ac400282bf199e1dd43ca8d570542354c37f832110910a8617982a1109103ae1588005140a0afc66787770efe24b43a180eb0212058c24484b91a9a25044614499861620ea244c10911a20bfc69d40eb8eea1c8415f8ccf1a8212e44f98c5501d62ba415887810dde2db46b08777125a1fc444c88c3150a12142448499145a2f7c41640eb89721dd439082bf1a9a27a418680b301d5350629d88c893972db46b183631aca0da2075c9cb01d534fe29388e49a77234460987f2982f0eb446742a18542179c15888051026207c17983ac85431dd43bf87950e86355c0728c170dfd03ae07580e9054234ce0458070999f02fc62bc0eb01d2022c4864c178642212a58fc41709c91b4625b8b1e81bb1764368400581ba001447888fb14df148c47441c78eee159462b40e5897229ba06ec1c7058a037446d80e50176038c0d888d50a6623645b0ca0103d5039605780dd000a071c072803f058a039c0d882a5132e07aa072c8db11ae14bc44540dd800a0374667886a81bb071c162800501ca02cc05f80dd16c2233c0d8829905da352c47c4b61858a34cc5b084b91a7606c43f8829902c6230c1768c169a7712e459687210e4a1cf43ba879b12c2179c3fc85231aa2239a699c2c516c234cc0d88299061a0c5c69d88489a6712e459687210e4a1dd43cd85e71aa22f464778b958a46239a5b0cd411195138e3a1877e81cb071c00280e509c623045b0897c92c7350c1d688f889c70e9c23582c509c623043fe80af02c6125c0d8829905da118447c84b317a103960e3800512c634cc01f8d3f119622f416280e50ff22e544774d3f838e258c69f84b91a83148c4644d3f807e35042f38523058a03944648d6b118634fc3f84d6b91ce17a424a8cc1075935465398351075935063bf87430eee24b416280e51a82353446187f115d2304a6a6c77f0e861dd43ca896114de1ffa6a0c8b712c21fca072c0ad01ca039a699c46b12c7071c162800508ce0a941d384e312c612cc23049638636258c45e8d1d8a5e221a4b1c9630ff2058c24b89790bd223ba4b1cd1d0f3a1d0c29789629a3b29cc297889489c702b42714ccf90de148c4344ccb807205fc0734b9585fe0eb20b9c1731a392e3659689999332179a570c60f188a161c53841398272179a271c0bf058a34cc01980e6838f00140e388f1104214c447d41c7838e21bc00281c710d614c440341c7838e205400288db0a62235a0e3c4e31022138c3d18809101a001440c82bf103e2b844098d3705da0bcc17f82fd100a1f840e3880289c7001427188c10a6222f2574c7750f2a2ba43bf87430972230c4248ccb05fe0bf424287f1105a02b45164ae1800a2e52271c00515c2138c5b0c8f9075a0bfc6a187fc89c712e422582bf018a0ac45c687750e42357c6ae8b2d01662d843ba8795191a138c4774ae1800a2b8400282b1199e354c5ca88d0999f0bb415f8005172a234417f87f3015a333c14c4ae1857e2b844674b95857e2b8605f8ae1172929be1d6849519952546136822a8b170b9453182a2838f10d425c86930e62071c03982a3054e254418d80b301ba162c4f48a6f0e461c843928485122e1cf43cd84df09c211044e483e702b62eca69ec36106c6) (ReplayFast.packedGroup 6 0x1e544968ab2876f17a44bc84b7076e159432989c10bf9121e4bc84b708161dd43c087770efe1e5437789170e862d5c287441982d21a0c0e48881115e23e441d8419140a24940d684970926121c3ba87810efe0bb438187950dde193c3a1861106ce2bfc25e841b00fa036c334c09f19ad159e3e4879f0fba1f6c3e185e9092a179c6a98acf0eea1e043bf855d0f2a1bbc3a1860f02d632d4659857f17a62fcc3ec40f9800a159c33480f90ec2207c6b9881c8ec305a412b8b4b092a0bf44b78aaa86a707b417240f982d21a0c191832501f2207c40e8809101a17a424a85e7159e2ed43ba87810eee1dfc3ca864f122e1d0c40b80e513a6086636884e514ea15ac2b0807f163a1c1207cc1690d060c8c19280f9014e125c01482ff182628b44d2878d115621fc374867f0e7e1c6c4e58bdd04322ddc51d86f70cee29d4000402982d21a0c01488f881f305a43418b4b06a620e419088550ffa239443f88ab02d20c8c19285370ec212542f486630d0e29d439e873f122e24b44e985fd01f215ac2b0847b12e929d63248715092a17a436884e5124625d4213856113170e446bd85fc924715ac5708a7486a712542f4816906460c9418d85e71aa62b3c3ba87810eee1dfc1a987210f2a193c35789170e862c2449889d316ae1b4427283eb02461df4012816715e6076a3bec323064a2bb432486770e2a02e463a84268247157c091476180e61cc22b3c0050c6619a42b386d711f2207c502825712451b5e2f482fd0fd5159e0b486830b12159c24b8d43083223e22c4c81f103a202440685e9092a179c4bc87750f021dfc25b87950dde1d0c28745678ace05a42c486e70dd21bac3768795125a256c3a18a0511f223cc2f484950c1e17f4272857f0aba105c2dd45898ace2cc44af824f04be094c2c486d70f36256c50288f905e6215236bc1690d063594381860f0afe1b5c17988550efa214a36bc1690d0635943818611097a199c36b888111f210641818a0509261dfc3a187608b13257c129825f166205a434185890f321e743cd892d0e86256c58b86d1140a1c0c43f88f9092a17f465984e507d62f344724589859e257c129825f049e2cc40b486831aca1c0c30786110afe12f433386d70606162443f877d10f9162624a86110c1e257c129825f02d21a0c2c488f30bce2b3c3bf85490e8629c41f584e48b1305a4341895f04a6097c6b28611097a199c33c860f0afe2724127877d1316239458284950c2212f425b8d65141a304429e83930e7e1624272498b892a12f4129825f02d2028c05c88e513162c162a4856b14e1262e2fe87930c9e25ae0eb80d88efb12542f38acf0efe15743a18b1f0b811c0e2f4888111f2106424986d88acf05a434186b3103e2074404880d0bd212542f38acf12f21dd43c0877f0ace12dc3ca86ef0e862bfa359c1690d061504130887f11f2257c2f484950dce1ba44bc83b70f2a24b425b8b5b0ca519a63ed87c10b5714ec3ea450f9966361a252c0cb03b510fe2528a568847010408941f9857a2572033c6ed0e8605a40fc8066843705a4515825f0d02086a20dcd6516410f4e05887e0876f098c211896b06cd07e625e8cb312f21cfc48b8a5680cf139436886e70dd21bac3ca89170d022c6c6b280db0892295c58c8385076d00a619281690bce1e043bb877f0c9e245c3a189d3162e138427284b90052029c06a80db017201fc5fc402982d2179c3bf874309c212e42728777122e274c3c0864f064a0c84014807f010a03641a380b906061b4c33a402982d2179c3bf874309c212e42728b170eee245c4e98b570f02193c3be8323064a0c84576866700ce198c33b86d70d6602e41818a3b01b20d1c5f2841b121600a40e583d307ce07e422085d70baa19a220dc541176900a63248715121600a421343b7876e194c2c4441982d20acc2f3877f0e861b443ba87951aca1ddc48b87810dde2d5c272841908362bfa20ec41d0be213fc30884bd0a7210fa20ec49314e21c0a20cc1690566179c3bf87430da21dd43ca8d650eee245c3c0864f0dde2d5c20c8cb309ca05ac053898b1632036c1db858888330acc2f3877f0e8605a427084b909ca32cc3bb891716ae1e04377816b0da20d9c3ba87951aca2494287860f0b562c141198d590cc619dc369841d00521064181854f1b1910762f387750f2a35943bb891716ae16241e985310839143e5ab85d11a821b6221fc50f087e2d321c5c38b070a143c43d4bb182d605a41b384e10972139465986d11aca179c3c087770c9e245c4e98b570b120f9c22085d10c1e08cc6c58642963b19dc58e4b218db22c8448546d98bea17c42f983030db21c2a570c3e707d62ec22c4c4270e1e1c3439486610be216223b0c5e70f02193c3ba86cd0eee183c0b48b17097a199c34586430cee198c25c86d114e22b842a78b8901f61d8414680b917ca03526c6c5e70f021ddc3278b8916391a0e3dc868316352ed61928169056628143c086ef176a1dfc3a18777122e193c27084e513a614fc25c842315da362e33b80b91286036257fc36704c62bfa5e9c56717a5194e30786530c2132865f88ca09b131fd45738bb38942350a1f4c73104fe19aa000c6f3000202e425c898f07d20e52485c90b04c92bfe5da8367176612f457f49879966261c2214653897a2f4a31cc6390ca600aa6c3cb050c1d)))) (q (q (ReplayFast.packedGroup 6 0x179c492878105da1bbc1b382070cd205a43bf87430da21e0437783670c9e1dd43ca80db13d6069c24b84930db22bfc30884bd0835069e3bb891714ae121a0b5c1230002019c0148607069e001407281690d06220445788f90bce24943ba87810f2a1bbc327895f04a6081c0e8825f01b6029c05188e7034e2f9431e86630daa2be4181412380ce181c0b5400180ce0c8442b834f0c0e001401480670246000410cc2bd103d0006303802900ce0d3c002812302d60ab40b48683110222bc47c8001014e028c3ff88e70356069c41d863d19d21cc2000c1690bce1e04327877f0e861ddc48b832506460c8451a8a3b1456036c576866303a21bdc33b86d3068e00040d581a70606125c4c3416b869e00143ee412386420c6c09181670fba086440f41678fba0acc47c4123863603943ee88f912ba179c3c0864f02d2068c51d80d9013e074414c82ed068d039615782b10fb5019e0148067055a09040b4868301ca1b5c09182bd0b11048e24a85e902d225e425e840b055a1fac17986d71aa21a0c3598167024621520b3c4950bd205a44bc8ad1140a1dd43c087770efe1e5437789170e86183c4af816b16ae13942a4825307d629c2091c5e9034621fc41c87fd11ca23cc39881a707d201cc2ae85fd0f261e34377871b076e3562072c24100ce00a40d18321073e0bf417f80e5083a125415682bd103a1f844018ad10aba0fa43a240e58052019c120839f05da0bf417f8321055a0dfc0e4832506460c6c0b48683092a17a40d182e701e210845688a050eea1e043bb877f08321e5423d864f122e1d0c0518b0901ca2d5c272812307d61df40398167016602e45d386751a6a2f940d387f688430c6c41c87fd11ca2afc080853718da23cc2ba83e8883b0af44024419864a0c8c24a85e90eea1e043bb877f0f2a193c48b874301ca28ac51d89d31612082a1cfc32506460ab424a8a8511560af440e8169092a0eb455587930f1a1bbc327871b16e22dcc4e981d106bb082c06c424180ce0ab424a80290c0e0d3c00287c90f9a1f6c5428ad1140a28b43ba87770efe1e5448b8743196a1f5428685610ad619bc2244067892a17a401481a304820d740b48683073e35443f586d705da0a6404f841901b6019c24385e7043702c43fe406784360744033895e8833125433f8a23122e30443bf84490bce0eee28688e4873f068c24a831b073e0bb417f8299013e0a9462780b3147619fc48b8c110a1a11221dbc9d30c790e7e1928323063605a45428aab11561e4c3c882a50dde193c3a180b316e6139406c808503a20eec4a1435d8482125401481a3069e181c00287db150a28b417683b68483125401481a304820acc15780c910fe1ee4455835d103a233c25e84b711ca0e7c20c82fd05e6159c42a441982d212542f48aab0f0e1e4c3c687910f2a1bbc38d87430c1e0d944e984e5046602145d08d790cc50e7e18d82a31592070c0df88ed00e214840178b6111e5090624a834f0c0e001420e87da8053181c1a780288417007463b4029800a00a4156824106360c841ac835104160acc15788ab10fe1ee447c8855103a17a424a80c912d22aac467860b0f0e1e343c88ac9054631843a6871b0e8601c40da81c313a6139403988ed15da18f437d85030a2a0ec41cf420b8fba082c3ed4241883210840b482b3115621fc3dc88f90bd2125417e897913e22aac25e87930f221bbc3a1836504a2096c1204421883200143ee87db05fa082e15883ad04151066156842102d20acc15788ab10fe1ee447c85e9092a25e425b84bd0ace106442a456791f212540b485e912f212f425b8839103a06b43dc887f11560c2c14c809f0ace1ba43cc860f01621ff417f836504661cfc6b0456791f212544d28c1105fe157464783e90ff9108600287dd0fb6125420ec2b106ba12e4105c7d104161f0220cc2f315561e1c3c987910f2a1bbc3a1860f15be0d92105c7d501f3148c29c87d718ca1f2a014c0050c6603e4105831b06420c941918029040610640b486830432125417e8d53155622ac43f8d7510aa1e4c3c882bd15921bbc3a18c6100e233bc039824194ea239210cc8f910ae28143c0864f057a0a940598a3b013e029c0d887ff061a0a62014c321063610740b486830052086441c8855035a0c2c15e8299013e0a944e880b3016203c451d87fd0ef61a3c33f4219892a17a40b48323064a07242f38acf0eea1e043bb877f0f2a193c48b8743161203945ab89d3176a090424a8218848305a427283eb082e1b4448b89d316ae157419183250eb2151c2a5854d0ace01fc21080db01b202e433a86790dea2f9435383950882175c33281bb0a2209044714567922e274c0b48323064a2bb433086770e1a02e421383bb01b100a6190883b0052215c0d68497057a0c2c287c93d0ffd10763ee87db0f861f1451681ad057a0c2c1dbc93d0f7d082e0e483b7083205a436b8683110222bc47c8a05124a1dd43c087770efe1e54377864f0e921d0c6a783670da20974128820b0a1e239c291841c8a1f07245d8853911cd10663ee8d730fb50ede0e4856702d21a0c20c85e9092a121c50288e5076e1cf43a3873f0f2a1bbc496860f06ce17f42bf824f0aba16f464743b7907221fc24a85e912f212dc20581c909ca105c49183b711e609e4329850f0f3224b42fe855d0b89194e2f486e70dd2) (q (ReplayFast.packedGroup 6 0x2074156816103860ede6298a01033710840f24161883a0acc47286d311e60abc40e82ad0db2224c1db841d056623b40b080010da623cc449842d055e207427e80c502ce17a4156883918721e1c3c9878d0f2a1bbc34a871b188a066c30884b308421bd428988cf08c6030422e451382520a6417e84350bb22ea43fe830d10aa0a3414785128deb28042ab81bf03c9155e5008c2500e1144e45587b910fe00dc31e8d550c8605941b2419b856620e417e82af103a0ab418d832106b20a8c42a819b0ffa0c34211c4210531066e05384a1021e2a7407888cf05d62b245cf8a7f1402155c2df4161883a0acc36988f3055e207444982ad076e10740628167056620e417e841d056620e420e80c502ce17a461c87870f2a31143c6871b0f261a54327809f05660abc45587b910fe108c307861108ea144c10d85e918721e1c3ca8c450f261a54377815d09420584089810f008604d40cd4423813e0acc15788ab055a0c6c1928359054a02cc05880d30ffa128421189428db3107415988ed083a0acc30546d3883a0acc3698893018a0abc40e82ad11ca148447681c318ca25c2369c41d056614d447246b3925a121a2d0c183015a03ba296c3a9130502f601f846903ce07ac11e8a01128e02f40764479807203ba20ec41d055a0004303834f08f21acc29685890da61b540e182a318a6146c126894700e200e468c85a107c6136c31886d7912211a454846d580021b4c2c4888f075211a401f898319811b4e47681c30546314c28d824d00e218ce0d88c188a5b18cc20e84790d660ab400085e90da60ac4296880b1032162440984350daa1b440e282a3054e0cfc11f824d016620141798533103610b42df851d0aba0e6c2ff8bdb08a51b5604f80ad0fc20bfc06646d3883a11e435982ad000223b405788930da20714151824d0a351b46234894701d203bc05d8d0e8d670ab433486b3075600042c483a50cd2254c35cc53911c11ace15886a78a72205a334c0011a8a162447688e503860e441518c5311f206c446784350c0e0d3c2f4866f0cd21ff414c830d0d072f2428d467588ca1bfa334c09f015a19a43fe466f89422a042434009801203ba334c2ff18e511e623c8665972a23e20b0c2fb02c21992319c63311f1199612d83648c670ac440f458988ca122223cc41d00ce0ab400084790b1218cc32980010a22148c480888d085a11a401f83cb09120ea2329c89311e61946234803f15ad18ce297860b8a4a23922b0c31719290e3e17f84a10ac20e3a2c4c52d0a46159e293881c8ac30584651452d902e0ac4472451588ca116a23cc5e9055a2b743cc892d090e124c23c85210a071fdc41984b7835a30b2249c2fd188d121e17f894888f31694288852c883b1f6c07287c1055a11e43eb81c308f610743ec447b8a661f5223cc7db0a461f5220ecc5314022ef21dbc03713650e7e2468600871f10d41c78ab486a72afc4a6416b973e038e1f18ab680cf019c07188f9056206c440f40e380ce1f74156831b000223e415883b7103d019e0b5806706a20d5c190831b01c60d4c20e847905ca0e7a23cc1a303da06c440b89ab0ada1ae2210c1b110391076156816b01c62eb21a9c2ad06360d441ab8321056221545d681a311ca26ac2b687930d760d4c10740e3852e038a20dc805061a1f8220cc42d08d20f0a1cfc1b110090ae62b487fa81c70ab418d816b00ce080c1908001069e0ae442a8319056202b4071880485730ab418d816b00ce0004186839f05721ff43f083b7815e038e15282a301c60eda15cc2ad063605ac2f4806706a20d5c19283230002128430087870f1a1c843ca871b161202bc15282a3016602fc15c80e3076e204c40b8419086a15b402084410a16268a20ccd5d1026205c54585230a722a5a071c0bb08d2038c44881bd16c2205a1dbc9bb0072063407742b98f72207415c89bb0d8e01cc333439f855a0c6c2f4835106ae000415887fd094218043c986bb054a0a8c47280bb035615b410781ed05d614f429b8527142e041444988f311da12040e2894715990c0e23c843901f905ae18d82ad01ca1f6c3e087d50a46290c3eb40678642019c3ee816b0932215a033c32100ce081c2f4835106420c6c15680010606215441182b1062e20143f284a10c021e3438d80af054a26ec05f8039031a212c077846912050c0e2f4835106360ab4000830b061a1f8c25086010f1a1c6c41c82b1100628c4417843508820e3415189bb10662c8c0e18039172e23fa103c7c506161f0a033c06702d70ab45d68d31056203e60d881b31005019e156831b06421f143e180e50fb61f0415289d10faa03e4611400180022374000834f0c0e00143e98067040e0c0c1cf816b10620bb443c87b1113e3624186884d11b62a142f3849d091a1e043bb86ef125a2f0c588825119410e7e176881506360c84426830d057a23743fa8ae70bd2128405386010f26193c57e82a482d70c2c0b5832110990c0e3e982b311b5081e10380010c0e0d3c00287d311b60acc2f38777125a258c46e42078002081c46e42418466242a103c00100ce2054303834f106206b446d80050fa60acc5168b5d19ad069e0b2866282d70c5c6c488dc824706cc1f440678002236c00081c90ee500a6328802a8003019c0148607069e0014000812302d6059c0b486830346220445788f9103e) (ReplayFast.packedGroup 6 0x17a415f88ab10fe1ee426e8161149a2ecc25084870cde055c3c387930f1a20743ca86ef0e36183c3088c4511ca161c1c784471126027c368410b8bd20afc00080bf08ca03b4667803b015a0e9c3fe8515090e12cc4e140cd8bd200040b08a4d0832033454b881d04ae326447240cd857e28dc4678419019a1ff41868d6b0b150336243866f0f2619c440e407780ee0c6c30387db057e2aca03bcab50642215400084dd0fb61ee445588f90832033417e87fd061a28ec47281a300ee1082066c31b064221543ed8419057e28dc46788f90bd20bfc24387930dde033454b881d11ca095c6428369021631ca066c7db11f217a418d82bf146e233c526800111da0ea433780cd103919be21a82bf0ca619bc1c888e4819b17a424387930dde0bfc45587b9019a272a20cc839061634c451d40cd8bd229344798001064a19dc24387870e420bfc21a87db019a19bc04c838d15160e7420c8892956b019c156831b0c0e2ace3ed8a3715ed04c6098809b04152a5e15e8a42950f0af45dd4a75857a0a92211c0b1084529ae23183a6949b169409785db0bc2181c1a788ed149a20740e182bd0546314c0d88a6b069a08fc5de4a6b857a070c60c841094b712143b44a4d8b4a04bc2ed894e8d3b03e414c4475886e1a72223c4750c921cec4ba84c3072610d4223496f84a225ba10bc3df042d065e17e819680eb006c03a496f85fa328210bc069042d10fe2f4843e915b0c3c4b741e9858207a22f2c5df1159124e15f8492832f0bfc0cb44558bca11520a5c14b150d087e0e4821e94770afc5d649f38bc6357a4d1c46714b526363148c7e8043008454b495f807a27ca4a9c2ff19391da618b8cd28daf062c5df4631862232aa309c2c91989169e162890114d622422c2c0c100e104be4a9812f11ea158406282bd0b0a23bc0e18bcf11f22344477898d0a7e22522c2c12f0b0a23d22c4c09f196d160e0ae80a701a9081e23482068ac3254c09788f50fba0b2c2b088f90c0e0d3c3188161000216244688583138a1dd43ca860f0c2617d425988570b0a23bc0e18c610822251c36b45858a5223e22c1c57f0b0627e447745618fba23e418d82c51486126629488ee8927126450b412f825e23cc43e88a70f6e254c0e48161092615843ec86d90bce1fec2c082ed05fa336c41b45818bd21dd43ca860f0eee24b43c086ef02c2000426e858106c208cc3b44561825e17a44a982cb0ac2121c3fd80ad0b0a0bb417e8299035a20da2c2c001025e15844a982cb092623cc43e88a70f6e07242c0858911991606555848d093a17a40b085e70eea1e043ca86ef14e6183c1b08363098208cc65080811215158609788f302c21e22249c12f11e60584000832110a628b42f387fb0eee0c34496895f106e0bf44d588e284d309a4038412f82c2124c4d1812f0bce1ddc49685e90eea1e5430785a705da1e043278917161229cc5ad85810b0a1bbc51d8a4d013e15844a98a75187a2a460d68cd68b4f169c4f64a7582c204bc4d185e70f02193c3bb89170bd21dd43ca8b09092629cc4968b5b0c1e16042c286ef1476293404f856112a6072415e80f905320c2c538c53310652936586847516a928ee0b2826306cd268e0b0812f09261b642b08953107229343fe496f98fa0b940fd81fd121225bc636449392a6058419089a3145a179c3bb892d092628ec3f28823149b0af4524c31719c128ee4a989a302c2179c3bb892d092628b418d85290a6628aa517c0b3151528ae15e8a1d148620d250ec30b035a0af4627829893470c6c4c3c2bd1486168647685038a42239223dc7fd061a20e410d8d7682df03c44e88838825f254c0b7812f08f5065e1798a2a825f05842b0800109ba065c09785330a05158617e85608a070b2c281456184ba2874249447b92a605bc0cb800109ba058423d812f8f7222ac3ed85a110aa0bcc0978561092620e22b0c5610ff916863fe830d192a239441c825d1931065e2f4816105fe121c3c387930f2a1bbc30785a906c105be4a9831b06420c8c1928197130e05ba103c03f0b4105be2f48161000213742f387750f021ddc39087950dde24b45848493145e27b451d85ad06d205bc03989a31376081a51dc79f14623572517c2ed134528ae3f28c3d096f0af425b49a38392268c1628a1781f22eb24d1c7bf19b61f0a4c3c953032e25e60b08a2c832f0c8c1908161000221fc3dc88ab0fb6215415e8589119e10d46b582ed06160c3441c87fd04ba124c2b484a10f262e3c35d8d63094217a456280a5021618f44d18197042110fe2f885f30ba210fa4b8c7ff061a2afc580875912df12a4517495392a6325a4afc31b0642214c63e8abf0162257a3a4c7750f021e5437787490c21258e2a0894e92bf0f9425480570d262424093495392a620744aec533102d01ee00d807a92a72b4c4a7c53711c925365b88be31555252624e856b0bf924f65d38c2313a124960b28b5092470afc52441a782b2069a358c89d086a1024206840b129d07de31e863b0d620b6c11b81f68e0705740538703090d240e4fe88948f8b05645a4412f8bd21e1c3c987950dde183c539836106c61614097826302dd1df605780ee8ec306d40ed475998fa22c23a6c4250b611d265b68363025e34f2381ca4d01a91b660ae8bb28da724bc243451387ca12a40934161883a0acc36988f3055e))) (q (q (ReplayFast.packedGroup 6 0x213c2f38a2d0eee24b403b85db0ac2239c3ea82bf07b601ec33b88e085bf019c16f832108461f3c424882d06161062211c07706420c6c21182bf07b601ec24985e190a2141e54b880489270afc03b8493142e28b417a4423884601da16fc07705be108c261c0770636176c0cd82bf00f6179c3bb892d187223bc54b881e884714e43e542df8a72221a16dc84b061a1fca0fbc2bf146d066e291807680cf01dc18d85db0562019c40888bb152e148c45e4123814e2eba065c1b10aad01de46088f900ee239406588db0002048c0cd885505e634bc50d82af1039066e0cd881d05b6272c6a887fc8337066c52688f30bc223b43038af7074601dc2f482af0daa354441c82f504361ff40d982990a3e0fa414d85751305048e0008a4d11e601dc46d849502d217a4190860910aa2f9c5cd89690e7e1ff417e892d107217f42ae81228197230447288f9019607dc0cd84630896230452688f3085a239403b8a0b11da178427e81610db21ff4293881d057a0b6c42a82df149220e216fc2f302c217a445587b910fe01dc4d58c9904a21e1c3c986cd0f2a1bbc53983630986069c246843708ee1db416f8b0685b7207415e842283ef066c23188c1149a23cc21688e50636282c4768527103a0af4564866e819723e43038af702c22934479819b085a01dc065881d057a07dc36c87fd0162141c16d88390b0f0c5c6bb42db90aa0bcc3038af702c201dc36c8a4d11e6233c21a85e911561ee443f834f1356326412887870f261e34127825b0d9a1e54377871b14e6183c1b18b11097e15fc0d3864905b6170c343861701f623b41478d7c8a0f0af42a741f78c0e2bdc0b080770bd2031418d8321054a21540598c230e060b9c06ec30d0ff9032e3038af702c2137452688f3033601dc06586d90d721cbc42a82f30c0e2bdc0b080770db2233c21a85e911561ee443f80dd0dce1ba43ca892d171629cc4a489ed181e12fc38281f70a0e2e2431e40dd8c0e2bdc0b088cf086a01dc2f488ab0f7221fc5b88b6d06c62c4406e81a709fa22b4246849d0b0e25d2397c8390ffa10b44f08731030e09fc018809685b710d416d82df03e62f945a140dd8c0e2bdc0b088cf149a17a445587b910fe066c1d5807716e22db458886490c86008439d876301ba2524607894c81bb1e1c390879515161cbc06e4587981e161c5fa48ad958a1db41468be48197181c57b8161119e10d403b85e903360eac18d8321064a0c8c42a88ad17521f2412b8527135606ac3c387930e421bbc3578b7106d2008454580b3019629824f2c7e1062e200a17ac30d06161f8a079c5f501e612f44f282f4943f005414c44c38bd21fac1b1836102b2059412886670c921cdc51484c3143d29de0518646945315bc2b1870a92f3123421b8ac4833735240cd88db11f225e442a832105e6230450dc5e900ee272c3f5419b91ca13744bc88551a92230452688f303920af45148a1b0bc2066a50dca2908960af44e588f9112601dc1c88b810ffa0bcc5b18321143617a4455887f00ee1b9c37486eb0f2a24b43408a731356252460788390c8206b418b87370532130c04f8b0c94530af44e588f9112601dc1c88b8105e62d8c19087b910fe181c4678af703ee286e1b0824f0a4a23b40e18bbc83ef10d42f486e70dd21b343ca8917125a2e2c539860f131e26ac26080a303ed272e52688f30392181c15681610bc22bdc0cdc8ed0386286c138819a92f335244bc88e493070c3c5608c7d18d925e6449898313960af4630897914370af40e48a87038616142108c189397181c57b88c1057a072447c807702c21b644e1c7fd08470c34211498391260c6c54b89798a4a23b24a3c53d112522b617e82ff0f9320e43fe821b11591e7e24a89688ec331f43ac8c6f14511d26215857516751b5615782fd0ada286a19fc2c506820cfc500894700e200e453b80ec817b11a401f8983058a26bc05e83a88a5b11a4162803f1462290c29646d189520f9235cc257193101de03b88c08d0702bc2ed81610bce0a6434182ed0bd2176c3ba8795161229343d1880908360c842c046839a7200cc6034677815e1454338cd390386301c01c84108cdf06c437a46698d7219462ed86d5103101ee5a085db0b56111c2f4800109ba058403d853b11421ecc427832105e6194203dc4470bb6000426e81610a7622843fb80ad061a0a640d181b3106601ec3c085e680f71abc37782fd04ae348c6b68b6d06360c9403d87610545194e18d8d4a8b57176c2b08161149a1e7c3e687c90fae1f742d587c10386290c629831b1402179c0f28581035a0bf43e146518e92179a1edc07707b614c42ed80010ac21544328858d8a5e148c44645518a46205a2a7c30d196d1456167841b0fc2205c0568c390d39111e2ed8978883306cc51d43db8faa148c03bc60700ee17843ed8af711da02fc37f8467150e352206ec60f0c2216341ed85510a9e130c4f3843501b9042e2538c6c80ef1f6c03b810b057e0004303834f0a2219a444984190546314c3414419857e071420c410b91da1f6c15f8a4d0002042c30586528217207469f88ec819b34fc40e407791f21f6c15f800100ee033419f810b0a2219a44498419815e1b42085c7db000201dc066833f057e23b408587fd015a1b441c7c60b1125042e3ed80cd067e0d040388001128e042c46788ed00e6) (ReplayFast.packedGroup 6 0x2a144f6860f090a123424e82330a922d545bf809f061a049c0298b53021b30e45a8407b859e01ec08681c903421ffc10c8b010a9d06860d080770bb60acc2f38323064a00a43bb892d0f021bbc5428bf11872123424e892517e20da412d8b5083430b3c08680770bb60acc2f387750f2a033c03d8323064a0c6c0148777125a245c3c0864f00020bd40d0815302ca123c542848d093a0f64548809f16aa303c50e43d996a6303c41941a1859e043417a807b0392068404f82bd0d39033e58485e9115d01ee03d80cf02ca0c8c192802900ee176c15985e70eee24b43288a8517e230e4246849d16a106765a0881e819f0c8c192802900ee176c15985e70eee24b43c0864f0dde0da458d8d6d04b6207c4068809150a29144f6407b86360b3c08680770bb60acc2f387750f2a00041f48153091e17a458480770bb60004167810d06360fa40a9848f00520acc542849d090a179c3bb892d13da17a417a87810eea293424f809f0146033c21e805700f6066629d87b280f70d6c19187c5034e1c9c03d40578fc2200c63e8ac1024e015c407407b8d5e01dc15985db00f615c41ec854b0c7a25140ce819903b5127e03b85db00020b3c086831b07d2054c247802905662a1424e848d0bce1ddc49689ed0bd21e04377849f06460c9448b864f0eea1e5426e8af116aa199c60785490e6e183458a898f102e0c8c327807705662bc43e286f70a860e52247c97110750fa603b85db0566179c3c086ef00520b3c086831b093e04bc3ba879506d2093c24785e916120fa224fc07316e210fe3f0873110050fa601480770bb60acc2f38777125a000409782cf021a0c6c3c086ef06d2093c24789ed0aba193c58d8323064a2934485807b10660c6c17a8abf0fee31f41f282e50e620fa42158216834301dc01482b30bb6179c3c086ef06d2093c18d82cf021a04bc3ba8795091e06842f48b08834301dc01482b3150a12742ed85e70eee24b44f687810dde0da432780db00fa245c5898b1b06460c9400084dd149a10fc4858aed146a07440e586f712f22d54607854b0a9a1bcc1ca86150341123e17a87ff10762b040d98760821b00a403b85db0566179c3c0864f0dde0574516858306c602cc18d866900ee176c15985e70f021a543bb89170052057405386ef06c60c943278b1b145a22bc191836901b601f4333868b091e160c6b6810c891f127c1f78303021d043633086590cce1a2c5ce8047091e043404d80fc88330a340f889e68483359458985db087e1cb430840298a0e106417f82fb11ce22bc03b82b30bb6179c3c0864f0b0602cc3bb8917014e2c4c0ae80db16361bbc3ba8795149a0724338836713d609042e885f10be611141f78637072200a2120c0770566176c30782410c2119c60e4831b0cd30864152450788320bfc40f807708320bfc5a044478636274220cc41907b606cc1768507088e194647380770c2f14ec40f450f8a1e072410c45078392111c58085068c1300f404b444788320bcc03b82b306fd106620c84470ffe0bf43f144478832111c473807b1602207c0d882ed0a0d111e05884468b570af437a444785da111c03b82fd0b0320cc2b0c53b1005145629d88328a0f086414c44838162111e0d88cd6883301dc2ed812f05da0acc2f387810c9e1bbc3ba87950002293410184190ffe1fb43fb87a10bd2141c2b985750fde120c08181b304da111c3f08515013e003411181fb00e201cc21982e302a6036c2b08a730c1e0d9c120cb0d048115863f68077064a0c8c29c89428a2b111c3f082ed1521120e2b985750fde01dc159855d15a212142ed85e70eea1e544e8831b14e612cc2414507883201dc2ed812f0a0e1452296c04b00aa01c408187ee8a2b0bb43f08279035a32bc66b45078832111e03b853b0fed106603b85db025e0bb400084190ae615d42238493960222c425381010925111e68280770566157452d8ad0883301dc2ed8419025d08a645881b303fa08a220cc2ed088e0bb403b85db000202c402984190839124e0928121009a0ba2223c0ff083b014c0d98950883305dc08e43db987a0bf44e742df806607aa0cbc7ab0e5102f603387cf05be065c05e8810867f0b2c24942078a6601da05ec8bb040e01dc29c8887036202f2103c077033714cc45f419780ce22ec03dc53b00ed019e10388e7114221ec3d9819b00ee176c20e8a4d00ce01ec20c85e7102e065c2c04207867e066c033841900ee176c2b0841d05be179c3ba87770f2a24b415f807b07b6111c42b87ff103e23bc2fa8675040e070c30783a5186d111e15f8077187219a407c868288330cfc0cd80770bb6107415f83db0f1201ec15f80770bb6158422384190ffe23bc056867088330afc20c8076888f145440f433f83360b7c19f80770bb61584303834f057e01ec1ed844711de207c5438a97017629f41a6433f80ee176c2b082bf00f60f6c223881f11de34e419f8a968337066c3ea44238a761f0220cc6770cd1019e03382df80ee176c303834f000a00043e7406780ee0c6c2ed82df00ce1f5445d85610a5a205c03dc077057e0f6c03d406780ee019c16f84190636108c2918c9309872a5c45e44238756108a249c03f1365108e190831b00ee130c15f83db00f61944249850688331f3c0cdc077033616ac29d82bd0f810b7e03380770642176c16f88e71176)) (q (ReplayFast.packedGroup 6 0x73c05182e5045207b43368914804b00a402c8027004a0cac05180b9132901ee2b48b1b021a0b3c18d822914521b8c1958059026e0b6c06a405f803a0b3c18d802904ba096c12b805f0f0e1e4c3c687910c9e1aec38d895b0e862c6c4fd85e714260c342e685c70b92172c2ee85df026604dc09d81d101b203545f4809f014608a403d849d0ade11041f983b9035218e203dc2e503da01ec2b182091452245433686ab037501ee17281ed04c2154c2c7875d0eb618f432d823880bf0b3c0868bf100be180430285c70ade15b42f3807b0f021c6409b864f070a036404ec7050dee0ee41ca405f97e20434167831b093a01ec02f8133026e04ec1cf849d092a2fc4086821304520b941ee870b03da1aa416d80d50cfa19fc511877f0bce17342e485cb0bba322c04e81bb04121a6c32342db893a1254086809f01460b6a1cfc5df17190b6e5f8820304260b941148a7f05b617fc2b688e90ada2a2446a83538c4e187a16dc5c70bf6179c4d48260845321e44418877045221f2130c7050c6e18f432c8239808a06a2109c2cf061a0b6c40087fb04521fd20d4c2e503da084c0d181a90532065e15e881680f70cac50981970db50076167831b003a029c250807b107208e43c98695021e03c44e842398942029c24389d101e2043c348871b14ad05be250868f02de043a097c3690dd2245c496807d94ae121a03dc2b300f608c41b483470dd2171c359407b8566015c09b84a100520cac01786df06d2090437440578e0617445c1402f8942029c19586df048219fc58d80db00fa199a00ec31b003a0abc159802f1039007618d801d00c208e4118823506d21b9c37486ed0e86015c4968917064a12542728601151a274c3028b5707d6173c2f583bb06a5015e1b486eb12b61ba44968029068e27ec2e38c1d0c02121405885df025e098200ec31b00ae007403d813b064a0c8e4d2873f17cd09960868c0f12ea12742b5860483a317b4246847480f700a418d801d005e207402b82cf004e01ea0e5c97907de25d20ccc4c707a2109a017c21b005d007602b831b0052007409b813b01aa19f433f868114461c8448b892d134a1bac3bf8b2d06d2179c2e58c8b088a16b42848322803b015c1678029003a009c0cc8a12804f2c9c4908b70803b015c167831b00520cac36e86df0dc61cac00e80270cce02c43d0402787a6072c1a383690c96171c2e585dd0dd21bac1c28979158a24b4340849d1916036c3858509004e2f542a241cb80fa036c33f8a23122e24b4120877f1626043424e85e70c8217746078a2a803b1afc0e58667003a006c3d287a3132a303450e41cb80e610fc09783470bce01f4342405785ea0c6c04f80a300ae00bc40e826500be04dc09d832517ce1d1c377836917ce1cfc49684950c0a245c3a3864f0e7a25a42e785eb151a0b9406c8b5703da07440e583f106a704344ed869b12290c963e488da84cb00a402b82cf04ca01ee3dc8a12805f0bd403d847b10721ff413b829318fa0b9433581fd005e08741ff8c6c84cb0c6c02b807300f50906496810d122e18043028a8d16ae17ac1f8864080f70bd441c8d290ff9015e04f831b005201ec02f8059026e04ec12085c70bbe04bc02b83690dd224b460e8601090a098202bc09f048204bc2ef85c705ea099430089690f26193c06c81d7100620541a9805684cb027c0148485092a098602b85410a760c8a097c5dd05ea04ba120c0a300520d1c2f387750f021ddc3bf87210c9e24b43a18b2d01b22f9c120849d03422a341c9832284830904496810d122e0bd41928a8d0c02276c5ab86050bd60f7438282e50d8218f40f682650b4a09843a242658646099428681cb19850c9604f848503ae015a191c8c911d22d944e688d480af0bd43f0843f102a061c02b4241813e0c8c299824086472874419424185ea2a4441e8831106e20bc114c627139901ee167831b005201ec11485dd14261ed454b87b30a761e8a114c07b059e00a42f387810c9e2c6c50941a1893a335203dc0a3059e00a4039807b087e009412f8347132a177c19580b981721914370407b813e0bd418d807b0bba04be5488a97106901ee01483470bce098c3bb892d00f604362f6839e80f704344968917025e2a345ab860507e201ea097c073021a0bd418d8495093a01ec43c887d0fd2209c44189d10c4e03fc30f82e5048e01c2086c92d013e0bd46078a91106501ee16787290db60caa014c10d005201dc2ed82b30bce1e04377812f06c605640ae8361010201ec3ba8795019e1ddc48b86cd000213743dd8857110217d43078611046609043e281a7014618f4343828d136e0b62086c02900ee176c15985e70f021bbc097836302b2054c1b0808100f61dd43ca80cf0eee24b452680c50bd22a144f6860f090a123424e82330a92087c086890b04ca1eac361412f80f60c8403b82b310ae00a4542849d10821e9c19183250636176c2f387750f2a033c3bb892d0f021bbc4278c0f129a201454b852310a101ee03b81a1033a00a403b85db0566179c3c086ef00f60d8c0ae81a10ffe0c343dd815906c202043ba8795025e1ddc48b800109ba0724114883b04a2090404f8219196d08a63ff830d035a2ffc24983e30ae608a20d0c02900ee176c15985e70f021bbc03d836302b205740a9836101021dd43ca80cf0eee24b448b864f0bd2) (ReplayFast.packedGroup 6 0x24c2df40d785ca090c15182bd016b20cc2b0883880f7006c17e82ff05da0c6c01482e5016a237c41e880103fa07ec63e88b5121201ea05ac31b00360bb417282e705fa0bfc06280b50fc61fd40fe81fb064a084c61189c71a060af453187e1057208e205ac2ed05fa0bfc05a883111b62d740d98299057a1dca05ac2ed05ca0bf4062801d03fa07ec398807f809a242463e812e803b0bb417282e7003a112c6118d03048624240d2401d85da02d4172401b863600a400d815302ba05a406b82f505ca01fc18d80290036054c0ae816901ae0bd417282e7003a05940ac82cf018a0754509822d041a112c611822915ce271c68182bd14c61f8415c861f0c4e098215cc59504c315043fd4239942227bc4bb422985ea0b9463e81a503fa1cc44e3804d057a02c409386d10ee5069617380ff05ca20c4681807100b60692106c15302ba05a417a82e5041a2b9c3f187f303fa084e26689cd1422189c3fd859f152e15043f0420d85ea0b9463e80b50e6201341068b5d024e06cc5548beb011a19aa106c2f518fa0b940fe81d10e6102d641880b5105d075617a82e50f4a1e843d881fd0e6231f40e8c04d025f02c428940d7803a006c1ac835b02ca05640ae82cf063600a406b844b0bbe179c3ba87810eee1c8435d892d1aba04345f88061142608b411a812f061a1fa4385865f167215b43fb412f8bbe179c3bb892d00c22fc408687810d7605940ae8029025e220c106412f85ca177c2f38777125a01845f8810d0f021aec101816902ca05740978ae70fd21c2c32f81ff16722af415c412f85ce0b94101815301fe04bc17380ff05ca080c0a981d081af007400d835906b605a40b2815902ba0b3c18d802901ae0c3410987e90f4227ec2b48a130f021ddc11a86bb125a04345f8806103a9035e00e801b06b20d6c0b4816502ba0c6c01482e503da035c44188df04121e043bb86bb125a04345f88061041b1c2c32f8b390ada23a2104c5e714662a5c41085410a862ca206bc31b05ca07b400e801b06b20d6c0b4816502b205740a9802901ae2b9c3f487f313f627343c087770c4e1aec49687fb021a2fc4030856903ab1c2c32f8b3881af0c6c17282e704060b3c07f80d70f5e231c509822d03a329fc03881a59422187c058804909d6049a06bc31b05ce03fc1728203059e035c3d88a13045a04be03881ff16ba12c463c40dd8bce177446b8a970ee5035e1728203016b1334620409d90ee1ebc4ba4061893a018200ec01b02d2057418d801d064901fe46f883d100207f463e88b500f712a43cb40458ada2392013c4350f261e3432786bb0e36084410781ab034a009c017c49d07e61102013c0450cba1bdc31e80a3016a263c5b580d6804b187c53f82e4803b080c00d835b02d205940ac815d059e0c6c014809d0ad2007421a87b9142600940868bf10342322c43f823504761c2c31b86410cbe1c3439b8b39098a1ad435b87210eca11342d883b1005d009611a823b086a15a43c387930f1a1e3c39086bb0e361a8c10885b107da011432c865b0de21c3c013802f16c6263c1d884c5018e113a00ec31b0406037417288fb14fe082200dc2cf063600a400e8025055a0abc1598057014e128403d89a5064619fc39f813b09ca0a9405980d3003601fc509823b046a21fc25080a7134a1cfc272867f01a601fc3918323025e10d452f84b50e3a171c5148a8b0cae0ecc015412f814e00a4097856f0ac607440868bee83a31e4c3c686950e361dec52c8afb16260c0c3468a28825f128405386050e3a1e343c785d10712175421b871b0d3e131c58c897280f700a400e8025055e0acc02b8357055a12840538203063604bc21a8a9d0e3a1c7c2b48695021e03c4175807b11f504ce53f861e825f1284053810904060b3c18d87b9025e15a430287930d2a043c08981330082010c5098133094218143c786a30f1a1c6c053871d08920c0c01381a98e261a2a097c8fb138e0a8c104805b05d6051408284811912188202dc559173d015e15689c2805f016c11d874c804f016c11d85b1076a1092012c0250942029c0978025059e00a41188057026e00ba012c01d004a009c1b486e9125a04345f881d5035215a401483690dd21adc18d80dd05ca07b410882cf10fe1c2c32f86e303a20112104c8db158e233a0eac49d0ade2e3a0e8c05b00b20caa0e7cc89139a233a0d4c01d004e0da43768743004a080c18d802901ba06a45f384b305ca29fc31288fa83530c6c014809c8173131454587330e6e0e1c394849d0481009e00e82570462096c12e802504060b3c01480b9035206ec0868605004e04dc09d8be90e8e1cfc3278917151a03645ab8a290cae0ee401541bb8f261e4432787431636341c5f341a98636027205cc2030636125404ec8fb01ba0b9403dca7f00bd009e086802700c315bc302405f9912187a013c87f0f7225ba012c01d063600a4012806100b608c411a8369068e1ba437585c70b96177c48b892d0d0217fc3008c1d0ad215bc2b6802704520da42a186e9125a0d1c2e385ff0ada15bc5f8810d0d6e28a4382865f0dee01141ca820d0c96069453b402797e2043416d822901b602742224025803a0b3c18d802900be0da41a386e90dd617342e385c90bbe24b4340895b0bfe18040868bf1183a2c6c4fd85690ade0c3403d8025142604dc4ca80d503aa))))) (q (q (q (ReplayFast.packedGroup 6 0x180424e8325107a21642f782f30bfe15743008485170e20040dd836902a6087c4108279035d06ee42c8b87100217bc17985ff0aba220c45987bd049e06bc410825f04ca23a20d7c317035d016603e82b300360c6c1a7805905e617bc18e831f0376074431a8621096607e444f88790f62236416d80dc83f305a43cf41d18b4a17bc17982b3018a07443c087770dde24b45c3810d0c0217fc2428495093a157444f88790f620c94418835706d2054c10f881504f207e21abc7b110f2227c12781f9102a097c13288d483f32d9c41881af0fe9074615985e701ba172c60e8169092a0d643c9878d0f2225a4327871b0e86102c58d844109ca0f9c1da8085148d06ee2f782f3056606ec0e8815d02ca0d5c1c2853307120acc0fc89c515590e160a980c5119a0e142ef84b30bce0e7c3bb80b3018e245c1528a9d057a121410f881a86af07440b2815d02a606ec2f782f305660314266835707090e263bb892d021a2f540d08b50870b229c3db887d0ff619241c285dd0bce1ddc496810d0c0217fc2428a29043e20dc5b48cdb10350e1631288eb0712166c25384a9115107460dd85ef05e60acc06281d106d20d1c37486eb0b9617741c2892d12b6294c26686010bfe27ec24283890a8207e43a2438991d62a5c695881b1212087a0e8c1bb0bde0bcc15981d1070a179c3ba87770e4224b46ae8b87021a18042ff849d0712098c299855f16a10e2608688a710fa1fec4b7883716d2336c40d825f04ca238a1c2c5df1a02233454b8aac83a306ec2f782f3056627340e887810eee193c4968b870c0217fc24e8b1b070a229c29988a0870b15743bb892d005216b4086824f09ba21f43fd896f16d20e1440d825f04ca2d921c2c1af106d074615985e70bba07441abc5410a66205c0fcca97120107464758a97192d06ee2f782f3056603143138351139a188430f8c21096616542c98d010bce1dd43c087770e421bbc48b892d1aba2e1c30085ff090a12742ae832b03760da40a9821f0ede11bc0e887f30fc207e41cf41d182a6043421982b303a20e7c0ea80b3018e0e1c152898f064a0af41c688030e92203a0e8c06907ca204c02781d0865710245db889c837710cc313824f0b89016603e82b300361e9c4228357109a0dfc0b482b300520d64118832b00b204ec0dd8be7183a0d6e653874086b305a41598b73068e1ba44968c1c865712540b482b30052284c19586df04821ba439f8d6f16e50d5e18d807d0566006c1ab835904620dfc5d582b3018a189c1a889cd0c42187c61080690866212c25985950b26177c2f281d510a2241c42383470fca0e7402781531086087c0e8880486af01f4159801b063604dc09d839f10962734313835686b3006c42287a7063600a403e8a1300e60d441abc8530a8214a42f043518c4e188430f84d119e90c961598bf112de2dbc4ba42db85661e043bb86ef125a04345ea81a112ea1dac5b7407d80fa00a447d41cf818a030a03ec01b10aa0c7c18e831b00f903de0538a5e80fb215417980290f7222ac03e87fd02ba029c5c384a10f261e343c886950e361d0c089810f153a03dc0e788db0646139426380790ebd073e0e788ce80fb21542f782f3069e031403e88db02d212544b4860109661e1c3c9878d0c42189439086ef0e3618d42db85b30b7216542cc859305ea207416d8839062e014c49a42f591da0af406682a5119e11b41d48d01016610d42298441073a0e341e1889285b70abc5ba40cd857a345c0d88c5a80fb215401480cd062e01f44a782b9862e041a03ec4dd191223cc310861f1842134403e40cd821222ac3dc887f0bde0bcc01480c51072073c4678435019a15a412e85ff005e1e4c377836904230abc4c3881c819b137464488f30c42187c61085950b32164c26888ed121231b4038842b0952013c27d846f019a07465008608839f137422581cf130e253c40e402f8bde0bcc2ff878d0e361e4c35d8165034e196c0e58211005e2ce20e5c5ef03e607c45f281ca820f20742108cd880fb16642c9890900e231b4254804f020d006e00d88ab0052006c45983d707aa0f3c032806300ba0c6c159807d113e05a458b873f0e8224b44ad85e7183a254c17682fd0fda084c5a9407d805222cc204840b0566075444e83d707aa0f3c032806300ba103420384cd139a189431388a705722d4c0e889d10fda03c40ae82ff014e128408786910c9a1c6c3c8807c83a30c3463e82e705ca03fc123855900e224240e842b985fa09742b485b10eca1d9c116c92d12b6322c2f341d58bbe26645db412f8c42187c03d8a7f05d501ee24089768037006c17e82ff05da0c6c01482e705ca01ec41e880103fa07ec63e80ff116a01c405880530366069447b88fb0a7e075444b407b8636006c17682e505ce01ec26e82fd05fe0d541a8834f025e1f8c0fe81fb0ffa27ec3bf874317ce12cc50886210c6a16cc2dc8229836614b4115412f80f6006c1a882ed063604bc109c20d05ca07f417380ff18fa125426e834f016206cc1f28299034a18d431084b317d21cfc3a0892d12b6179c2e38ad30bfa0af43a2420d85ca07f417380ff18fa02c447281b318da014c39881a511e614d444981d58062360a0d2c575083904be18d801b05da01ec06bc2fd05ce03fc06b807105ca13741a78a7f03fe187c0588049157212c40938635027a) (q (ReplayFast.packedGroup 6 0x21fc45587b90b4a006c0148a670a3616ec2e18911073606d42ae824f012209b4044881d14aa20e4242848d094212740d587fd04360b4408f82ab05a603c43678c86809f072c03586270216029c3fe81bb021623b409b81cb11ca189c265804f0c360822027c1cb014e1ff40c3809f00d213742d2802900be164c63681cf009e12a41528291024d042e47288ed09fa04dc68081cb00d601cc467843510fe1ee4313822f170a188408583430ffa21540ae84a1018217bc52a87170e3e15b42b589450d2a0d42117c8e511da04dc0e58069045e186c0e782a5057a159a117c8e511da072c31382099222159a0b7c169063904de0b788f911ce04dc0b788f911ce08bc46e8169063a17744778595041108be67c825e82df05bc11783230342302a191c01b191e236c0b4849506c60bd64978604845f05bc266822f12022a7c448422f899a05bc47288f3045e0a764768a9f0a6a224a117c16f036f140c479416f889608bc0b781a111aa148c46b8539123a299a0b7c22f020f006c3dc88ab10fe239446d835d02d212543f587fd02de0d8c2e985cf0bd617b42f784b30dce1ba442a8917125a2a341a18a11061a274c30283930a1a0b942ca8107122a07b447681b70d3508be2668cf9045e0c9416d8627139a0d0c5fe8599099a2e1467c8585053a17740dd87f8853b0b6c18e85e702a61ddc495892d090a269c483422f91ca189c2668b8517fa166426b810b0ffa128467c88ed139a08bc231845d053a0a7c53d8566845f029c1d3889308c20e44059835f0891042e4848059021624aa0b7c96d06c503060538c1a809b236c24b816f055e207445587b9014e057400d834f018a059c31a804d0b4a1ba4391867f0e7e0d942728417010a08bc42a8343152e0302117c0a7170e17bc52987870f26175c366869505ae044c0aa822f040a242a060c24f11b6029c0ae8323092e0abc40e82ad189221fc45587b9018a0a9417a80cd01661c6c46780d30f1a12ec01180c1136620e20b7c0a7003605741b186e9070a23cc49688f909422e1c30288550ad20d0c0b743858c4e01321b4c5951402339c2e1435f9296160a1aec8db014e006c47c804d0dd2355a1acc0711232167430f4357871a0f1a16dc15d00360c742e382da86a30a3448d432588c229ac22e431d8036228a16dc6d306c50b5601e83c68247006c3c087770dde24b409141cb92320d420d3c3430545009e65d878a804317bc00d87870f261e3436686ef0e36256c1b183611622179c12885cd0b96069c0e582d6803f15b40d582d102b210d412b892d004e07c40f785270f8a0084352801f05550b4612b85ef00360d7c374892d0c06127416842d382b215b412b85ef034e19244ba865b0ec613fc0f98b390d6a154c293858e85a3095c2f7801b06be1ba435b892d1a4a180a155c7230d5a12942274295926617fa0d0c01b034106ee484892b094e06ea149c61b12220672123cb2b08de13d2091c36306c20564091422d84ba15a41b086e9045a1baa0ddc61d0b260f942548b2e834305a43f583630b8e32ea091c1a1021a1daa06ec6ef125a0d84060c061021a25ba026c8f9134a236a00dc029003623f4062801b02ce0134060801b11f2177c2f38775086a112c176831b018a239c06c885705aa0b444a284fd11de2a5c30b40d985ce308c1ab404d85a6006c468831b069e01343ff80d911ce06ec31a80dd02460d7431241bb8036239c169831b0a6606ea0cfc53111dd048e25984cd12c2237206cc01b0636273431088dd0966258409187410b96329a026c2d30036234406082ed06360d3c0cf88e705b603641ed82470c6a16cc2dc85990b2624d40268d170b0a0a4c19282aa848f14cc67b40d98036239c18d834f05ca275c2ac82470eb201c4027829501b218d214ac5590eb2091c08489090952049c4b8829500b60a8a16dc01b11a20b4c47382098a4614e448188ee833f0b4c00d831b0c3e239c06c81378a6623d206cc01b06b90306060843500360c6c1a782d30bbe03642d289c50eea1e043bb81370d9a193c16d8583073e12cc0cf84dd0c6a18820cfc2630966006c3ff8881115e1eec18d819f041218920cfc01b00520c740cf426382ca098c1a3419f922e198c324872d17ca1cec14684c50bf211dc350819f05b9082642b830d04110b6e05982a50a82086206cc5df0896006c18d80c511ea239c1ac836919ee179c1cf88dd08da1dd43c084b302d21c843278625151603642db85950736008c16d43698c3e0d762ca825e86b3006c473831b01660d5e152853b04310b6e1e588ef073a225212fc52311dd037639f8741122e256c4fd825f01b9030600d831b05a60b6c00d88d1063603040ce432580a608ac1118573144d030647a8a75152e030447781b10b56225429288e685b7150440f8a9709310b4e00d88f884bf2cfc57142098b4a0b942ac82470b3e2a5c2a0881e83f3125c08741d195ca1dda0ddccf7139a23420d7c40b065504de09b813b073d027644e809c81470acc3c986ef0c9e25ac1b4407d9026200c40b85df0ada0b4a02cc909095224aa00dc01b063600a403e82b300b222cc42c82f30bde0c7418f81af0412179c46f85cb0bbe28cc0b4849506b2307454b8ac50f26208405186ef0c9e2f740eb835c835f00a442c85ef05e6220c45987bd056603143c0877705b61bbc49688f7021a) (ReplayFast.packedGroup 6 0x6c3c9878d0dde256c59885e70636177426140598686188430f82a309a6016c0274057857a312400d88c3105a0bf41a780c500ae22dc2ef85e70eee24b402c80cd909217bc010c0210bfd01664e38c23157a07fc3a94057857a31242668d17170a0a146848057063206c414c800719f227340f1829f0171015e0c380591256129c44d40298386342a010c8c30ada22ea00fc3b3084d0076460801b8036007c014801d1962200200ec01b005223f400e80290036007c17682fd107a06cc058829911d20af429d8820803b00a447d801b803e031400d82af0566007417f8166803b015c42a82f302cd006e00f801d0036008442b82f10ffd008617f82f30fc9006e00f801d00420bb400d87ff05f620ec1a189d1019a207c2a088f5033e0d0c2ca8238819b0d0c54b8bd08037008400f82ed00360bfc17e89fb0fc61e043bf86ef0e860d0c3498abf13a203343f080d115ce1fd41b3854117d2093c3fd84b3142218842d9822881a3008400f82ff05da0bf43f180cd0fc2031413083430c4e273430f8595127903361a18a97143a148c3fc401d819a2d3c066801f003a0f6c08482ed035a143a066c01f003a0bcc1bf40c78256082a00ec021003e0bb400e834313ae033456080c701a2207c3ac81a51771034601080cd018e1dcc1a1801f05da084a066c021003e26b4063819d003e0bb41a180d6818f007c176848280ff0954213401d803e0bb400e869300fd007626e8021003e0bb40628343003a00bc17e84cd01b2239a03fc34313ae2b0403f80708173133419240898aae15da026c125010e0482017cc4105c9008600f82ed11f20bfc17e82f30ffa20e442a83430419007e014801f00420acc47d4021804200a400f888311661ef447e802f11ee150409188210bce271451988d30a7e02e2017c01f005223f400f802900420b6c40088e9009a2084063802f011220f404f81ad062e335a063c029003e013441080210a4623c42ef88d30a7202e66328896811300a400f88e9009a208401088b30a4623c416d88010342237c01785e7063a20f43bb8159035a0c5c4968bff021a303c04488d30a72225c54f8c031a19013629d8020805f0084014801f110622cc3de801b0bce0c743c0877702b20372010c02911f6007e00d834f003e0ab415782b311f220740108c8f11e600bc46d863502d2125430287930f221bbc3a1836517d22904127825d0966224c41c8621035a309448c402f803e0acc01088f311f2323c43f88ab0f722394157801b009a10d438e87fd057220e412e80b90686246442a80730bde292c4f887870f261e340ac80d10d9a1aec38d802f07de07bc59c82d71666197205cc01f0566008410888f2809b007c159804d119d013e3a982e5061a0412026c4cd003e0acc01088f311ca0a7429088f28043007c15988ab0f72239447c82af0036169402788db02d2125405c88cf086a008402687fd057220e42b686050f261e343c886ef0e361d0c1b2844117d21394128825b07260e4425d8a468043007c15782b30172233c47c804f11b612540b482ad103a312447280c70686246442a85ef12d212cc30e8595004223b2063c2af056620743108a970966340461d40b9803e0acc15782ad103a312468b8285019a207202fc47119e5013e15682af0566207462488e50c4e072c034802111da070c1b44021855a00842928892804301a4065401f803e04dc01085df009e017c05c801b0bce0c743c0815d0dde2c0447a87ff06c2150412e881f0432161c41d40b98bbe05bc01485230bce0c743ba877702b21c8449681af021a303c04480c701720e7a044c5df0bce1ddc48b843507de28e458987050e521bec39983a1098a075202fc8e70bce1ecc43d88a10246238a027c01f0042177c0b7801b009e017c43c889f0f6223742f3831d0a461e043bb815902ca235c377892d04ca16541b0825313f2205202fc04f003e008409b862700be022447786270b2a187430f8293039502260278523003d017e2ef816f086a00a406285e7063a1dd43bb815302b21c8448b892d035e04346078089073e0754063838707de28e42918a930e09013e00f80210bbe05bc46a8137003e00842ef88e70bce1dd439081af0eee0c740ac815302de00a40628627011207541cd804f14ce2382027c01f0042177c473831d018a00a409b816f0bce1ddc0a981590eea1c840d7862701120e7c063805f009d0226496810d096613141238737090a090202fc6270036007c2ef85e70f021bbc1b0824f026e1ddc48b831d02a6031454e8485048e186c2e184330395013e313801f00421884259839f01660a9429881968043007c09b88d11192008429988cc804304dc43b801f113a1ebc29188cb0342231c31381cb0b2a14e45fd807300d610cc1a9888917320d0c4fa855d109609b42f7882f004217fa00fc8f9003e04dc00d88f3119e239464784350e3a1ff4027805f068621542f78a4b0f261bbc1b08cd104ba0ae441c405f91ca2a5c29b881c809f007c2d088f2803f041c02f80a70c4e013c2ca861f068621542f7861d0966072c219806900e604dc467843511ca21fc45587b914ce146c2dd85c312220e6c1d281b50aba093c136881d075620e400f81ab0c060b44246849d05561adc57a405f8c4e013c2ca861f068621542f7861d0966072c219806900e604dc467843511ca))) (q (q (ReplayFast.packedGroup 6 0x17e288805e81fb144407e4001821a000218ecced00010b761ac8000805300a400042db950e000216bca9700010b4e288858a85a32f8400042b99a260002155ca4300010a7668c8000852f2abc000429399fa0002148cb9900010a164d1800083d307a400042738a22298a135cc65000109962ad800084c7275400041b983720002130c45f0001097e4fa800084bb27f4000425b94ce000212acc030001094656a8000849b26bc000424797f60002120caef000108e65018000846f2ac4000422f8f060002116caa5000107160e280008383070400042298a2e0002113c3a3000108662cb80008427166c00042118b2200020e1c1c30001083628e80008417146c00042098a3e0002102c519000107e6288890083af165400041d58a220ea20e7c511074d072e482800083770c1433d41a5849a168a0d0c32d05c9067e24a89a6833b34840708992833300fc16681ea832f119c547416f87060df413d833082db17b44bc412f8612059c0c28b79066204ba0b3c37d07060a1c19841658c52285468a415989420be4542412f84e60dea04dc497149d02261c1837d066e264203dc71b013500064768001057604bc0ac881911c214e447f888f050630ba02fc2a50b0a2b244c883790322286417280e3020a01ec0ff83df00be0224115412f91da059c47040b9817e307a000c86b0002235c09788bd00361f5c0b280bf0171059643588ed11c222f400d87d70002235c0b6816508d205ba0b2c8bd11da21ac470801b0fae04bc68a816502df14e444741658752257c62a412f91e221ac45e80678036019a000c86b11da137409785db000222f2097c8f110d604bc3eb801b117904be26e812f0ff205b405682bf11da312468a81b102e601a401c8ccb01de02fc23586f5120104be0ac881903620afc0ac88191a2a04240b280af0532267c18c8343025d05660ac88ec82cb059445e40a1814203ac6ab416582da21ac00d87d71a2a00e403482bf1892059447684dd0c6a0a1447082970aae06f40f1416d91da056440c416582ca21aa0b3c1b10a7620620b2c01b0fae0afc476815919ca2062079c32901e5056629d88e0826f00fc0f341358a7221ba099c33903ed04ae25085fd0f22029c49b8448821b165453440fd811a01ac2188c2881371d044ac40238ad20c04302401f82be1284053885f10b60494391867f0e7e13944a080230e3e1c6c34a878d03f2044c5c38c13021a1814300813500f20fb42e385d10bd61c2c394865f0d1a1c3c39980fd098e026c02380d308a615a400f4023814e1284224815f14ae18043c986950226049439f84e500f20e3457185cb0182219458c84170eee19fc062886f0bce03341da885d00462a1c43585290a46109c1ca86f70e21008e05980d300460f3422b83c6824b245c4968ad8824710c42e1411f865e255a088c32905b204d4308410b8ada262a083c1fd04d6089a078c2a314f62462063c32705ae08dc30740a387be0f8c2bd40a182d20acc17f849b01d62a145b9823101421e043bb877f0c9e24b43a18b1b14ca2f2c2728b170276021450940a18142080c15982ff01d62dcc118849b150a05a42f389c50b8e254c5cd87930f22102c09d864f0e862c6c27280850b5e242c33386610a861cdc386819881430acc17f80eb16e608c424d8a8502d2028412d80a30bce27142e685c712a62e6c3c38793081604ec366864f0d2a2c6c3338a130e6e131c23b82dd040a0442051c2b305fe03ac5b980a104b605a4118849b150a1e043bb877f0c9e24b43a18b1b14ca2f2c58b8d0681430acc17f80eb16e608c424d831b02d21e94413882b01421ddc3bf892d0e8612443028601179613941f585eb027632e2050c82b05660bfc0758b73093605a42f389c50bba254c41a87930f22193c3a18a9709ca200c04281d70146031c05080da81d71ba4375892d12b6254c2f340dd90d221c4412883f0ada244a06cc3db10e2209417b883e80fb201440f85ef00f9009e158802681af180430285ef1721034609f80c2819b033440382b50f8d033615982b10f8101661aa816c80af06346908004809f0aec1514021803a181c00d834f018a22643d68875105a230c17e8021009e22e431a8169057a034402b8c4917e222dc23685df138a0d1c3ba878104b6094439086ef16620c6c54b82a5117a0ea405980590bde2c442ff86010cc615bc675405994262f14094845512be01c202bc01d0036230c17e80d1019a0af46248d1700d20d0c54b88bd036216ac68e404f8036007441682fd10ea1eb444c8607069e137431388bf186a15a402788b70bbe17942f38ae904c608b43c0877702b21aec4968bf10bfe18142f685ef0946284c1fb8b92809f006c00e84cd105a22fc2b4834f186a0bf415e8c491a2e01a402b85ff0bde21241a18a11152e167c53f83e3009d015e3c986ef17860c6c54b85291179008600e801b1186008445b85df0bce1ddc49687810dde20b417e80c5057a016445c8057117e15a411685ff063617bc152861f187e212202cc01b105a0bf443a87ad113203145988b73063608c412d82a51846016442485ef162203aa02cc1330ea5008600e801b118620b417e82bd1892345c0348059109217bc06b88b901a2008206bc01b11860af46248d1700d2016442485ef105a0bf41a784cd00ae22fc3108c350ad20c6c65285fe81a3) (ReplayFast.packedGroup 6 0x217c141853b10190a5e06588ab1132102c20483cb044e22742ef8435176e1c8c39289170f3611040678485116610cc21783e9132e0a5c1f2432b913222bc0eb8555065508460658899115e16ec1488211065722cc1f285e90d6210b4113841d08b10a9e45080cb1156226445783fd07fe16ec2e281d7043222cc2f486b10a72221420e832a83bb228415381dd114d0cae217841308650a9e29988aa83bb2284153888511562264457809d0a7620340ee83f304ea1cf43908795035e033c11380291165077645588a1054e221404e853b101a032c44c840b08ae0cac392879b019e22cc11681dd0639115e45588a1054e221429d8474813b22ac1eb83d5079e0194031805d0bb6177c459809d044e096a1e1c227083a0f0a153c539115505a64558899115e125415340cb91560f5c1ea83cf00ca018c02e845b0196123c453853316a1032e22d848d110a22ac4578899092a09d4153873d055a1c843ca81af019e22cc23b885f08ae05a415887cd101a07dc624834b019511de22d88ab113222bc13a873d0f2a033c4598721035e12344428629114e14a42a0847584d6203222dc48d110a22ac45788990816101c2e385db1166116c24a8bc708ea18a44538565114111d622d88ab0bba0f5c02e806500c60f3c1ea85df013a089c2ed88b304b6115a22dc8ab0bba0f5c02e806500c60f3c1ea85df013a089c2ed88b31132107423b833308b611d2248c4250dfd123e455889907b20d9c459885f02c22b2c067448d91560f5c1ea83cf00ca018c02e853916a105a6159816888ef0f5c1ea83cf00ca018c02e85db0bbe11dc459448383ae347c1f2447b836202bc4cd447987e6171223bc3df013911d642f801b0f9911c6581817d032227dc236ca9506f5050e219842f02860644235c07113ee08642e143a98806063c217412d85760ea2063c5f5018d01660968058822317d408840dd81b20372166c2bf142d009e166802683970b340e54179858605e2234c14117ad0e76166839c81130b04044405780d6015a0b0c1a502c1119626e862e88c71374235445f89ba11b20c9c4dd0325065626e819488bb1374255445789ba18d222ac4dd09b1113626e84ac800b13e4002444589e6001221fc4f7000910f627a8004886713c4002442f89f600120c6c18d000906460c8800482ef05dc002417b82f600120bec17d000910b626480048857129c002418f831e0012212c465000910762318004880711a400243f9886600121fbc42f00090fce216800487e313a400243ef899e00121f6c4d100090fa6265800487bf133400243dd885600121edc4a900090f6631380048307060c0024187830e00121e9c4e700090e9e276800486cf18b4002435b89de0012199c62b000906260c48004854f179c2718b5882d30d6c0b44277844e082213ac49516b105a60b48b1684d31394270808517b1074648c8622838f0c4416487a881bf09f41648629054d001646d8773000a236a037c27704d1001600281d111a9009e69081bf01be264a002c1c7074e01bc1568027000a07a60d68d1504ee0e8a0e8c1e9038d072e1b381ca838f236c3e9806f004e0acc4338631000e009c03787d305662684433406f91b6302c01381ad038e219c163833300d607440e388670c5201bc013827506222d14100c08704010cce0e881c710ce18a401389bf05d309d4188892883d3148c29c81e91115074646e88df00de213417487f511b6056445c406f838e219c013830705d21fd413a88dd035a18c416388db013e22e408f88d5094201bc03483d307060de4199862f0aae222c1c881d113c50f4e0e38867004e09d418382c7023e01bc04589a085d3009c0e38867016218c2026c04d05d204820e3c8dd07b223641e987d3004e12dc6bf88db11721fd41d384a111aa071c2f343d987a61f4c01388dd096e35fc19f88db11721fd444583a70942235464185e6874f17742ef88c7017e0b6a013c0270fa60e9c43383d3803622e21e8c2b3077730e41dccd810f190e9e46d88d50a4634ec1d383b3838606c460043b198f601c21d4c52903860b5c60c8a94873b062c23c42a7931a0dec0c589be84bf30c412389f704bd009e46d839d004e237c2ed8004804f236c1ce8867057e20c41d482a7034e0a8c05f884d0636231c2ef83b1004e20521d8c2bf07520a8c31989188753236c1d381c30a4623521d3c77311b50e8e01c81ea873b0afc46e839d01760e8c1d385ef0bd2213446f832d060a069c0b5c16b03410e9e41888dd07461fd418088db073a02fc46380bb1172235425084350a6615b430188d90f1a1c6c220839111160e9c2d58770874f235446d81b10ee10e8e46d861303621dca1cec8d511b6148c46d82db0ee507a601f81e887130b14014829d007e0e921c3c1c3058229ec54a82aa870b075c30f43698942331c060417986d205e44fb437f83ae187204ac61f012a24621b4c35d06f60cd46904367855600e454a435f952a0e021aec2c306b30df41c1828715290d561668373055226421a9c37905ce03fc4c84351858a0aaa09bc2c5038604da197c37d047a04fc0488070864f080c2bc406f866201c4037837885c312543bc42178e0e22fa08ac30f07f2100402980ff022a2944201822b05c207ec10b8070864b12f458584e085ab10c416a43238ba6175c52a41a58bb601da086c5110349)) (q (ReplayFast.packedGroup 6 0x10fc21e83f308dd048616480ad06fa0e0c090814713ed0f5e1f9842e8777100c56143b987e616ea1d9c28306f109be1378d20871325fc3e382c70f81020e04184e086c307cc0f783ce8107020c26f432186ce063c1c0430f85820a0c187836706f50c3e1b3808085d30b040e18c6684f709ec025822a830f061c3ef82e900362312174c87305d223a429988fa85d323dc47d82e9112e14bc1d942e991f629bc1c3429d8ada1812149c78902b909461b38b7c846f0b1c0d88cdc84670fcc1e6421d832e02fc02b890c830f061c44b803f11f623a416585330a4606b447b41cb838226e20d6c1c318a60a720c3c8fb0a7223a2097c1c304a104160c3807081430fa41bf404d820a0284026882d118604bc43188c1043a072c46281d71176324c29c8021110e1f3c0d680a3046608dc122c37f048e115211bc28504aa0ffc2bd4233859600fc1f9840313d2170a0e5c8c1077622ea097c8c311762304026882d039608cc462812f077226aa097c04d105a041446182bb025d08ce05088c1020a22ec026823305061162119c1d7046e0fec149857a825f0c0417b87f1025e21220e5cc93020a230405082330f9e0a0c0e54233856a0ecc408421d855a0ac415988110f9e02f4462821793620b6c05f8388840f05f41f7800481e30af407842018506103a0aec2f71225028645d85231181020654a8191011101364618081009a028410b815d192502860508862835b075c04a40a18102028410b41a587fa12ba050c0a1192605be0d682bd038609e40f240a19182347405088c102de081a0cdc31f174505be040855d009a06b410b82790b5608942de806d127d028646083170fe205bc45f819b034a08041f980a10f9e14c419f8810840305bc45f88c10102157410082078a622042100c2790b89069668e88c0833705bc45f88c105620acc40887cf067e34720b7c707010323040408165117d02060b788630102324440881a505661f3c19f8887033602f4462419b8a5e066a0d2cc911022013442488c30bde05bc43182f30bfe02041018201034a2312100c86305e60c841eb41a58bfe1e344ad8a070337075c5f9416f82ca22fc1888b030102059445f827d062210540d9822b044a021c0a0824482cb14cc45d408191860204082c8bb0336230204ec1c314410206460830f08e622ec04088c5013a218c08287f1062e14ec66d8810820b013442482f9061e11cc04088c50bde17fc3c986ef19260c3c0d68279020a0acc0b24105820a059610e87ce820b028408283e919e1020645d804d1092020417c89ed0f261bbc29d881102ba218c05e82b3064204120aec279035a0c4458182e9152a0cd41004081809a212410187f102ba218c17980bd05660c84040415d862e0aec0b2404d809a218c028c32d06160aec0b7837b08d22942026c8c306c20144462820704ca01dc05e82b3117606941858c930a7206b413c888702ba1fc40268bff113610ac1198c7c82bb01dc15985e905fe057405084790aba0a5418d82d686c30144462807703fb148c45d410585fe28fa028c05106861882028c051096604140fe88c3088e218c4628077034a0d843cd895b193e02f21b0c1a514e508ce18d80a108d6116c3f841fd820a0c2c50c411782fa0644038410582921204082830b1522324a082c117009a0412028ca690c3606cc18582e709020b940fe889b029207ec0388051020a0134058823307fa2aea119c30b009a10040d9822a810317a443183d713da180459e83f50bd2176c3d6887506c60d840408acb0c1e2c2c2a48233079d0f5e2f485db10c61eb43c387930f2a1bbc307836306c22c2c0408233192216a41eb446b8566229222dc2ed016222ec54884598a7620421e5c3f307950c3e2ba857311350916122807085bf0f7c310421d858a0b7a09eca010b85013618780b1009a27640d9876900a603fc22c813d0456088c1ff81fb1a66087209ec99712ae04f222cc30f11361ce456089970445081e45f820711750136080804c88af0634486442d80762a5451b44298bbe234c3728d5a805b00b40734413856a2814553440d86260624581440b87e610741138a09078501661b3819102fa11aa005c00b00b110260058aea880f002c5144131801604c21ebc00b121501d6005807487ab002c63543cf801625d21e2c00b15e90e66005872886bb002c324432b8016199a153c00b0cc50a5e00586608517002c32142758016284a108c00b12850776005891e835f01b4145417982f20d720b4c3f7078905965e080d186fa0e0c19b8a50819f1f0c00d882480cb0ce403281f88197148c471406580ca112c163862905060e0459a816501a10196294852311920b1c6248d170502238c56d808b124d018e6318a95037e013a02ec3f703220012005c3d707aa0f3c032806300ba2d4400585231155027615d83110e01002e45588a1001614cc453400b914222ac0b4800b01962264457840b081a10a41f982750e7a1c843ca809d035e314412a84831165002e45088ab113222bc00581dd091a221429d880d042222cc2f480cf0d621e741e1874304e90846065822d048e28020eec8a1115602740b4c5391109002e0ee838d001622bc44c840b080e125413a89650e7e172c48b8a8d02d2112417682ad19bd002e1c688a1019622ac44c82a70732002c108832b0b860a5c20187cd0036) (ReplayFast.packedGroup 6 0x5f2047c0cf067220f441c85df0f8620b441387a50a520d7c40182b50bce1dd43ca808f1075062648b882f0f86033c0a28837031206bc41e4189905a033c199883b06fa03040c487e2828b0d9c1be814506f506be41d892d122e20bc3e1882d019e03043f1818906f21f8c2f485a5019e20cc2b28521009e17f416b823d090a06bc1d8400980ca033c201818f0012004c03240ed886a100c035803b01da24ec077408f8bd20c6c54a86110c1e01cc25f84c10c7d019641c882d019e019418d8339065a2a5441e88230bb617d40ef836b06de2d7c41d8b870f0e1e54307857f011e20dc09685411005023e41c85c30862023c41481eb0499077e03282e7019e0ce441e832d10462a540c587c3030a1f8c1978837105a20e441d8159056a077c401432f94e220e2173c0cf00ca0cdc41c832f05ce033c032833910721194419856103bf033c19b85ab03be20a2197c0cf10720cbc1fac36714e220da197c0cf00ca0cdc41c82e7870602244fb88030a8220da0bec9f7070505ae197837a827f04fc038414582fa27da05ac1a116f2090c633406580ca0a640a2883b00ca20cc41680b5105e10d41738a3b0f8502d6067883b00ca20cc41680b5107a20e408482a303ee2b243e1816b104605645c08533056a2c8c41b86f510050b9e4168a5305ce208a05ac839019e1c043148533106d019606780650f86009c05a43cb9a4e0c82032c2a5019e20ec18288230bde20b45af84a105da20e403282d70546200c0e282b5150a20f42a088370c52075c1e58623076e12cc61343cb83ae27dc0a6862280cb033c41c8529106e019414183ee80cb033c41c83cb107a01941f7c53110050f2e41c80cf10760c14411882d16be056415a8a53100614bc21a81eb105220bc01e806281870edc035806d1326018c06141bb819e20e41e581bb10510f2e54a82bb06be31a4291898487330ad4401435f83860d7a1c7c36708f10b9e06788390a76148c173431d819e20e42a085291006070c67142e785d2200a116c3d90459033e067882c8483072407c40cf819e0902140c4030501033e06780f90a2a20e2067c0cf057e209400d80bd107a20cc4d888390a6614ec41b85ab100509362a188028483090440188390a8620a2120c829104a019c41c80cf107a345401c85390a5e261412641df907206ee29c883281ff0b9c17280ff08aa31020a2c0b10fc503de21a84b90481007640e81b1071e207407b801d063a00cc3ed82c1028a233c031806911ca148447985250b56224a0a2c8fb11f217a44608435028a0bb41898ba90ff9051647d88f90bd22304187899b191e0da410d40f7803a23ec40e8399071e0b0418e8033028a233c47c81bb11820eb417680f710aa0cb462f41bb83aa077c47285251126117c6a64145903a0e3c21082c118ba018a00ec3cb003903de17682f90436266a00ec38f103a0ce447c801d05820e640df83a3166a00cc3ed80711a2e04fc0a288cf06f206ec176831310aa23043fe85ef01ed0f2e1c7881d0582108462e43a386660e8a1dbc3670747045c1c0410d8b8617142aa810c873310841cc439d8ada31321ccc38f103a0b0400e81e4836f057c6158c12803b00cc3ed801d103a0c7414181b6871f00cc1bac01d0fb50c7601987db063a007600e886e863b20741b9831d11250dce0e1804f06bf0b0419b8a95132229e218ec8e50a6a0c721aac2c10683070c5de431d903a23cc0e182bd076d00ce40e803311e60d040e1831c8683207401988f30c16224c013886f00ee23ec16289b1084216aa18ec02710de01dc47d82c512723452154c4311a5900ce210881d055200cc12642db80660b143be42a9903a0aa41c742d1802a03ba154c503026d05a6298831d15a503b60388d0f031a05a4076839b145d0a0614f824900e2343c154426f857e315a0a0c2bf1362050403b88fa8283031405e82bf1362231415f80bb054a0afc4d88821068221640a08429056235c447e4141857e26c40a088210176307c2018d5a83c70e645f641e1807e100c1e5401785aa005c2ab41cf9502067a04ec2c503c20b4423381e3039e02720f1c1e1017e11840f181e105a2119c05f858d05b5078e019826f0966078414081e3058a02fc03b88fb138e246442a8d1b0ffa23e42f78b9a85a32f7c0f042a9831a03b2140c1e1084a02fc1628457183d09be51881e083c7078416280bf004e0b6c057886f199e119c2c641e183c6078468a803900d20b1413788cd1402249a137c529119d078e0f08d15007206c412641e1804e219446980c50179009e0d88026833b0eb4473419992fa224a013c199058a009c0ce82808333078c0138199058a00e40f0835e833b078c0df81990339078e0cc802701120b141f7899106d60aa20cec0bb053e2854038402784de009a0ccc19d037e06640578d21058a0e7468880e8833b0b141aa83f483330b140cc803f033a0d540f1419d833200fc0ce82c5037e0b4405d8c5d00e10b461628281815e039a0ccc2c503322a541b9803903c60a7c05786d6833306641628a3708c506660cc82d106ce224c29588f283330674162819905020dd41bc428185020dcc4dd437587462a520ccc37503320b141b78a3706ea118c190889087fb128409242d1858a070c16881b107eb00cc0f143ef858a078c013803906bd05ee0c6817b00e10fa61a18c7c828f)))) (q (q (q (ReplayFast.packedGroup 6 0x1c843c2407f85fe125c21a81630bde2e1c0e78ac517361e1c3c9879109761c84377874315161394059809907ce0a9433c831b0e260cac03f8364812702341a780cd08ce0572048c49707fa1cfc27283b5089102362a882b3011a0ab41a780cd015e333c409815d006a03bc15c818d02fe024c0558091034e201417883cd071a204421a8497039e207a048c34f019a02bc137829f069e033415680af02ba00d407782b902fe02ac0c680930122205c40f881109420bfc29983b7079a02942df8625071a08962ae84b317ee1cfc4b0415d8d4e202a046c0bd030d00061a785330a72148c052880b103e08940c383d900020edc1168805049e05743c986ef060e0ab406682b90806063404682d104f90c1e40f82fd17860c6c183807c87f700d41e6422d87e608b210ec42d0439060e0c180aa87eb10bc2028004830f061c50743b78a4614cc0eb80a486ab0be44d3416786ce059c0a2429d87f632a210bc2fd053902ae05587f083030c141968c67137a08e40e280bb05ca062c07181ff07e90476039824c81571ff44ff81810fce006c3df80ab0ff604743f082cb00ce085c40043318bb617a42bf82190c1e0c6c1db4181823a1f843fd828301560d5208ec7f70a761ff208ac5f70e9d041e15f845a81571ff429187f680a71f6c42a8181088e02ac029811d020204541f283c3020d064669b882081f703ec34382a682cf0cc40c8816688d30c0419743a9822601e421380c70751020e180839c801712542f484b9075a2724270808319020c040054461860a05e20cec19d11d1117e3e5801b110d04e61f18138802f01a400b410d86ce04341db40a58196206a001c0a7014a0adc00186c88873148c299816f03d10b7e21c80a5088501ee03d8a9c8097012c45d420383660a62025c2df10d10026025800881ff080c07f427b84f60022028c051001105be0b780088043080c010445b8f520022037c06f00110346068800881bf037c004426584ca0022012c2030049045608a8008820f041c004411f823e0022051c2030145035e10180d680fb080c03e40d98406036206ec20301b900be101802e88af2a44004405b8406016a19fc33f0011111e6648008887f30b4004443d8d120022214c631001110866578008882b267c00443ff84062e7a1fbca5100110fd63aa800884db09b400443ef957e00221e5c9a1001109fe13f800884430884004405380a60022144c203051107fe10181fe845708ac004431984060c621e1c57300110c2e1858008836706cc004427984f2002218ac31500110c5e18b800886230c44004437183d223ca1afc32d18ce26f4182816a838f071c00441e981962b4c40d41bb866606ea065c0cb06be0f0c1b881e887870ba4436437181960b2c1af802710da22fc03388f706860aaa1afc1f911e5017e1968305053226f46308a19001a017c6114237921e180a0c4c5ef0311032e47980cb058222440fc8370819721b40658d6b03d30d7c3ec40cb857a21b445f806711ee21b400d87d9019607a418c40cb81961f6411b886d06bf006c45f417386be2242065c2cb015a06c404e844b11e60f0c0b98463019604da1e1c8f303060eec4484173917e32f40c0817310da019c62488f68447088c00443b1831e0b24128c25100110ea61ae8714873302f43e3437186be0aaa02cc3f300b10dbe25085ef15050d4e1e6841d03a90c1e1ec83df0c4509f6218803b0799097e1f9827c82e30cac34c8170819f121425087f70626033a112c067192507ee314825e82070fcc2018059068a11f400240558a7633fc11388c880970c1c0d9822b044a0d4c0fd829900aa012c1b88c6d00e2040c4e8435383662d1a1a2c3f307510cbe2f4815f0972305218ec5e90ada180a173c40107c90b7e00d87d485530c0438e402d817e02b401642a189760a8213ec17b000909361a28624847f12542fe423d84fa0022100c49b02c62e3a0f5c5990b8608fc30f411f860e047a085c5e9092a06ac08541df87e60f0a0aec56d02b904e62c98139170904160bb8104816b0b0405a832d06a506ee20e83df05be01744df41af8936293a0a4c481029211520c4c49b150504e630f814f08a9025e0c58287012d04860eb8624819f060c1b3812080cb119c0dc4009819e0aec004882900ca20e42a18539027105f619c83ca82732614401400980121f0c41c80cf004e1602004c139054a019412088030272033c0278839056a02cc0c4882f0bbe04e4004882d019e179c1cf8777097205f441e816b0c522b4a0c4c13900ca20e40c4822705460a940e28585106614cc1548836831320e429880f900c904e641c81bb0b01023e6878196801320e406783f5019e062454a83f7066a045c047841d00121f0c41c805d085e12cc23e81390a5220dc10083ee8273033c19c883d065a208c2fa88390bb60c6c1af8803056a04e20c4c08f019e062441e833305bd0626067818906ce019441c88370a8203e20c4c8390bb600243e18065105a033c41d85e903120bb45af80f909420ad45414189819e0df41bd8117047a013a047c0090f86023c3bb8189105a20bc21a80cf16be0c1441d8a53104506260c48839105e177c0dd83990bcd06260678145063a20da047c82f00121f0c032817d0026023a0bec917105a033c5af80c11075023e496882f0012033c0c48335066e045c047883706ce) (ReplayFast.packedGroup 6 0x140d5856d063a0fd420787930252053412786950d7603a41078259013e07bc0f8817103b9004602a80bf10de07244728537192e00c43ed85271a8e08e4218818b00760a1c3a88011078d015e10c82490419014e02a80bf10de0c4c02a805310aa00c43ed81c911ca14dc64b88c1017e21bc6a3810d01e623e402b83ab030e0bdc08ac3ad119e066437f410d80aa00c43ed80bf10de0724472853702f2325a029c05500621f6c05f886f0392239429b8c970a4e23046a38187059e0c240298309059223e40b385e90ada04542fe878701ef03dc13088ce806301540e48187017e351c47285270a6e325c018810c81b7057c053812b18220e3433f873f01b625540d7403190de0c1446082bb01fe26f46338115038a0494055815f014e01ec46782270b0a10c40188d2d143e0f1a092c86f065a0aec1828c3313ae27da086c0550392239429b8c970a4e230405f886f0f72351c1d5818710aa043408a82bb11f204940558313026204fc18d8a95086205544678c8d0f321e7448b87090e8624c20aac2bb044e02c46968a5c827f0aec0278379054a0714143823d0b0a0bdc60b413196f2061419a80ea824b17d45328a531702057c17c80a70f0e1e4c2eb85cb0a120e4c4b486cd0f2a1a5462584bd0751045624a88f8821b061c02a88550bea07244728537192e149c46080bf10de351c02c840b11f2233c1b382bb1606103412882ed073a02aa042c2c9010903fe15d836708e103f64a788f281ab0bdc42a40c1842a083c021836080af0c5411e8ccd087a2a5202ac5410a7614c42a180bf03922234471886900aa0d9c649840b00ae104c3ea8345020633ec11c40579192239c446805906ce1ddc48b80570faa030420680aa80af232447383f306ce100c06782c9000a0fd454e814d153501560c3853b017e21a402b81c919260ad4502877f0e861ddc48b87810c9e1dd43ca87210a8214ec4718543111a176c29882bb01fa232402a88e70bd21d5c176825d0afe0864306860f18c612cc18d8431050e098c1bc80b302a634b466f80d481fb24c447340578a76239c05f853b10d21f542a088e30a862234298818700ae1e743cd870911760b242ed8495010a08e44648431007610d44f9839b034d015e05f853b10d207243ea82c90a82238c2a1888d030e176c2988085047223246498057050e32340ce831b18b102fe0c380770a7602fa031c2c100c503ce2d2836701263222076c3f30b8503ae15182a5038a04fa069c869017f019c45d40b78a4614c440b40a9831e2a82049c07710dd023604688068057024c015409985ee067a049c7c1011b006c408407d84ee204a001c003102100ae15d8806804b248c4094003800600ac40e881300361f0415f8025091100ae40e800300fe0bb42ef802b13ca0c2c40f836f100900ae40f881d0896000c176807f005602ac186807c8057177c03f85e70eee24b42508217102d000e40e82ed100e0c441898305103e02ac40284a10bde000c0538c711026023404981bb01260eac0468607014e17bc250815f033e2ea4092816d12d21e4c2e5867f0eee1a542f3815502260ab42638041166a1cd405986550056034a049c0a71016024c0af819f13ba0242049c80b011a204c1ef833305760ce459b86230496318c1d182870a7e0292046c0a70bde12840c385db155605645d48b81024a1e1c15685d7071a1e643668111018e02344058391102d02360c38aab0f261a542ed88130756023420e8093014a14a40dc4093883a0d9c1f983cd040e27dc0ef80fd021a170c54a824b009d02360af8113021e0104016c131042206da001c807103e0c14402831301560c4440e82ed005a1544001408582660872001c19f0f0e1e5436687c10942201c3d18809010a204c04681870bb62dec37c80f3056e07dc36386cb04720c6c203807308320cac0018323018d023640981330f8102160cf878d12b61e1c39088070896177c21a85e7032205741d58389166a0adc05986c708a61bf41d0402d87121f04403881f060a201418980ab09420c4440e82ed0f4620244c0802d030e176c55587870f1a1b34390871b12b615442488239102601a421a85e7183603b416f8441056e000c40586c508320ebc3398329016e2a2a017c9f7064100b640e817d0131009606280bd00fe061c04280ab1ace207c0468093005a201420d89c706860fa405f802501fe0e9c017402d902e0b3c291807d005a0ae2049c0f9087d023605682ed05fa1a72042c08505fe207a042c07f010a204c2128a3702c60c6c1b180eb103d0216408807f0f46202410284350bbe112c23189c502c6125c1d587750f021ddc3bf83470afa1c8437789170e860d8c16f84e504620a8460283e7010a1bdc31e826904ea0e54146811480ff2044049834f019a01fc05580ad011a0ab40b081871ace02a4402841b06860b4c1f482cd057203fc024802506b6049a054c34f019a01fc0468093102610d42ef8817103e0acc3d1880905e617bc29c880b0806125452f819f039e1e3428285d9051e0a34054422985e6073a03fc07f10210816201815c80ff15440b0818700fe205c1db8204834f1c6c1ab844081332574052407f811a0d3c06682b3055a1e8c1cd8093102607541d285df0756100c0b1881102c2125c0c382b900e60264402807f103d02661cd89c7034e02cc1148a8b1422)) (q (ReplayFast.packedGroup 6 0x6e615a800301fd052e056814b0531035647c88cf0fb617a4626407d81aa23e2008c01100f906be09b820c835b14ec43741a781b205b20c0c0d90301069601a80ad01dd05960b2817d041a02d41d2401f8602007a0d1c9bb02aa01c2071c3f300e228040d1803d01c60d4a0d1ca0101c60b520cfca7b082104260848318832704240c94195821206520cec109089902ae18b80aa82ef05dc055419b87b602aa0ccc42b015505d60ba80aa8237046c0554049809202aa058c0b1015506160c280aa82ff05fc0554191862602aa056c0ad0155040608080aa82330464055418d8c0e11920c4c6070699061e30384da830318940c3417d8c3a061a0b8c621030d05b630f818682d7188c0c3416987da061a0b3c333030d0596109818682c30cf40c3415d8676061a0aac349030d05361a58186827f0ce40c3413b8b32061a09cc593030d04de0eb81868267186c0c341318c52061a005c5e3001504a60cd83d4819f1254067412785fe0802092c2f90311007e00d801e817b125c05e40018a760002090c40304bd047614d8280822b0af40d641138562348a088c30b0599043615d835e820b0a0c1c7401182d20042081ccff1a8d01fe158807e80cf019c01040fb8042218a07ac105015503c615d804f02d60a92071c3dd1885037e0798344817b029c0af811280530c340554021918222ec22c80c7017a061c014809d0f9e0acc010402982ca07a405e8187089607f40e1802901e20e92063c0c7118103661a18186817b03644618077017a0f4445d40d980ee031e45d853b018310e440840bf87b2061a05ac3df030d024602588e30122205c4728529036204da054c1f71191028614183670151025e0c382c9004e0ce459b89b1102e025c4ce824b1a420e044fb8090812f18a4048c8e30a822392035c5db0bbe061c09988c880d30cb4143806900d60aec0278c3305ca038c1ff81b304f6157420a8acf056a205a02fc0d30faa025407f82bb0c0e22ec3d9887b033a2dec46482b5102e018c03580690122213c19680b505d2038c02f82e503fe0902048c073092a17a4300878d0e36274c3c887430bb61e1c3ca83250d9a00b4055818507660c6c6c280910bae0a342218be5013e0a9c214863b190d024606380fb05b100b62f484950c021e443a185db0f0e1e54192878d0e361e4c34a86cd16f60ad45d480a702be175c048810f018e00b204ac0d3057622ec2f480670bb616943d9887b05da0c4c18883050156213c5c38ba902b21e1c3c985d7086e10d415a86cd0f2a1aec08880c71192205c031807300d20a5c1ae86bd080e099c06081a30dea30642c681c280ab06ac28081f1051a1a6c0e6820e80a70a2c1e7863d03e60a3c07a40318a4e00c46a34033815e015447288f9012a0c5c01980aa8077100c01d4033806614f40298892812b0afc1014059824e02aa02acd3f006500ee01d818d01dd011601982bf008a23940d9843f0156149c029c0310065011647288c112fa10d420184950e3611041c687250066149c29b801111e6075c01880ab057e0ae401d84311a360f1c059839b089e01242598097142221bc06c8031015602b400882bf1ace0ae401d80e70166239401d8073071a100c460849512fa10d4055887f0022072429b85090a160e4c64b860503ae10c421e87870f260f1c12b87210d760e6c22784b3096a28441e288548063004407e825b00a6100c4be88c10942004407e803107560efc02a8095002218a44378163086a12840eb85a50f7221fc03980450b7e157430289670f261e343c787910dde1c6c3a1844105be258424583e70976102421385eb0e221c3437b863d052e0e5428081f504a61a7c11d8364808b01cc008862910de1ee443f824f04fe01140b184a10022181c3028b8f0f261e440e986ef0d761d0c1b2820f12c2122c09d8235018209d202ac1d70b860a44127855d012a0a1c30f886f0636058c4ef4053918203f4018801100a6015411380350791015601880fd11820724008805304fa01540eb805903a2004407e81d7039200c4460805304fa015402c824d10aa12842d28607191218a4532886f0f22058c3a184e5082e0fea04ac2bf057101662d2860700b232243148455028221ba02cc059047221ba02cc34f048a08b41f983ed04da07ac14440558022075c0fd886f04ba015412382dc80ab233c00881d70b4a181c64480551232048202ac163094212cc0a4861909aa25844b480710e7a171c2f7872110aa2edc175839b04860832029c1d70b4a0eac303838d03f621bc1cb805508e60164644805304ba233a029c163094221fc21a8441151a073c38d873f10aa1e344b084e5090e181425985eb07d6014a02cc86f0942075c0508095044a0dfa02ac1fb10de0e340eb8109075606946368255045e233c1de805502720e142e18997085d015621a85470942075c2d2887f0c0e32240b18441151a2d8c0e7871b0e7e21543c6896109ca099403084b300a70474204403180220bb417f830110de037c07e4011817e015443788e50a4e00c43ed8053059200440c08854802301540e488e50a6e325c00888f901e6014c05580310fb623046a383ab030e0be408a4011817e015443780310fb60b2402980ab0392239429b8c970a4e23043dc887f1a8e061c47c84a108c2215417c8011044e233c1d6805907e6094420183450206) (ReplayFast.packedGroup 6 0x9ac4644013803221a409f82a5013e02cc010813111c6003c4728c4f02be004c15a812d102d004e5128058801f004c472800f056a0542007c021018a01643bb892d001e06ca02cc8e50042006443485e7140a1774098813f05ae008e5698816801f00644348023032222ec04c884f0342319c4de8a1907fe090c611810107c2318c22e800f030a0162011c8e5003221a424d8cbf004604c44714021803221a40108305109e0644472806100de0ad40ac88ba80df018401088e5102e01bc16b809503f101be472801910d201bc0fc817280df0254472406180c2006443488e5027e013c037881705ae06fc08b808102d501be00c8869027e01844728ad30a6206e409b811280c300644348021060a213c2f7819105da126c0af8969096605c4025c8e5003221a40c88305109e0bb41888469197e232415a881700c601cc0374021803221a4025802100730cb442740218096239403085db0072008400c8869152a022440b82b5197e0a4c0c2835915110226025801910d22a54039803905ee2394030802101120614234806f805a22ea025c8e500c2176c01c8021003221a41bd837d00de213c02582b5102e0b5c040c28303f101be00c810d10d1018600c804910d1012e092829302ea27dc5444039803221a401c8049827e03c201cc8e50042006443485db01a20434427803905f2049419782b51192205c031808b079500e60688175030a0fdc2364021803221a4078801910d203fc47188e50102150440b401991ca01bc00c82fb069e008402588e7094200e408480d70f1a1c6c4ad82bf0092271460d858900fd012603780190042239c01c84a105f6035c3c986ef069e012c464809d03ee205c03f865280730d3c0258039102e0b2c0698c6101b200a41a880bb036214bc4468557012100e600c802111ce12841a780d3009601bc17d887b04ae0ac415f80d9005207dc05988c9073e177c4e28a83068e1ddc2f685eb02c6055c496806103c500a606c82a480330d3c02588e5069e05b407382cb11ce034c010809d086a038405d81a302fe00e40d88299023a00a4155884f00920064297838d111a0eec24a8228823b0a7c0f340e185960a94137814d01c22e940d140e7902e040c03380e6820f0554151405b80b60a8a073c3ab102e01bc1a788e502820afc03f825702da1ecc56980b7026e041c08e840308ce008446489c50bbe1dd43c087210dde00d407380b3165a2a2c25983a103021bec42782ef0251047615f81a4820f05fc038815501d501be47288e7069e008402580d300de238c08380ab0616128442783550f261e34377895b039a01fc0a089c5119207dc18d8155164a01c405f817b07f2109408e41cd91ca0cfc0b7852f1119041e1a78107009506e605f81c919fe02dc1f981370b8501be1a7804b057e239c0dc884f11ca073403780ab08b501be1a780d3029a0c6c179804b004212841aa87930dde01bc03f8cd1102d01be2d2806f0b4d07361a7804b057e239c0dc884f0bde0bcc01088e503ee23242ef845b015612842948a8306a201fa0dcc34f00960c2c083416d815a012a061c0c302d90386070817f1219061e01d832682db04dc098816c82d704fc0b3838082a306c440b40b9831e02e2099c03b000a170423e81870265047605a8004807700ec01781610237019c43840c7825e2182017c11b007600bc2ae848515a100ee063811d0075044e0b5816913ed00ee0a883f3017e0b9c2e1803b050e27dc061816902d500ee1e1803b017e0f0c08d855d090a05b418d853b11ce21a417e82f5022500ee08d80bf0076205c0bec001100d05460638151017e046c67f803b102d054605f811b0b1a14e467f81370076202a08ec47d02a1046e0dc8161039a23942008c6d0aaa03cc0e7801d0a4e05f40b6820b02d2047408d804c839f040c00e41b9837207360b08092837311f4063815082cb149c00e4161880205941f1816082cb1004654815c82c32a8c0dd414f85920c82063c0c70802155465440c782ba053c019811b018d057618880fe829f053c2aa802f080215740338137172a177424285e70eee24b430282ff03320f920a7c02f0aba1214438886915a2052e291813682371f6c00d886e818705840ae80708147100c01f83bb002a08ca01dc17d02da0fc40a7813c805f00bc1568401029600ec097811b195209e201dc02f03920074051803b0a46030a0a8c0bf02f9030e3ea82b310d100ee051802f055a0c3c0618a9506da0fe401d411b8386079201dc28308020b8c08d803b0441030e14180c2829706c401740a3805e1004051816f025e32a2051c09d0392007422581d503c21632017c1b9005e0ab405140e981761a5a051c36708020ec401d8118805f00bc03f8b0e8077028c551402f83720ab420080f3103a00bc4378093028200cc0518c6d029615544728183015a05b40be815507a601c4074803b053e149c0b2414b88022a8a017c81d005e06e208cc18f032205141c1814b13ed00be07982ad005e0cd408c81211a8d0466017813f066e11f41e986ff030d00be0798179031e100401780bb02320f4c60f411982a2046423f8aa2837307340e880cd103a0abc0e7886e819b06e406641d1839a1f6c06681cf81fe028c1884171827e05c20e6c401154607343ed81bb019907360e6808d037220720e6c2af056a21bc0ddc19101fd))) (q (q (ReplayFast.packedGroup 6 0x2f9c4a384b3044e098c06d81d9016606da019c8c1003a000403b886f032223e42f4800f0ada00ac3ed823f02161e1c3c6879111261c8438d87430a4e24c446782270576086c14c8209005f0714696843118c500ae000807710de003c47c856d0bd2009c40e88c1047e042c3c388930a4e03da014c29d0b790096013881e80470b1c01540018052258c0008061005100064798029004a000409b8d4700460a1c061402980020074014805f026200ca014c001004a04fc16b40258042059400740218a46003a009c1c912fe00fc0cb40018002003c0098021019600a4012805b057a0224291811505ae00f403640258002003c00980210196148c01282cb037a28840374029800200840658013001e0af40448523026a04540e1885d007a314c0384025807e0452010c04b002700a4000c00100d21142000c001001e03ec01a81530026201c40f87c1003a01fc017856d05fa0b842e385df004a0a52009c451004201fc47c800f08a2008403f801304ae0ab401a815301f6000424a82fd042e1e4c37783650a4e0c6c07587db00e6003c0008495042e1e343a58527009e0bf40a982570f261bbc1b281ab0ada1aec107823503da0c6c1c582150f221d0c3c386cd03ee01740bf8855008617bc02a831f0f72233c2458052806b1144024807f103a1144024807f11f20124228807f00b20ab407d87db001e000424a82170f1a351c0578035008a03ba02ec0d903020bac0fb8148809f04dc040404988a203ec000800f0042207c3e0801d057e0504017856d05fa14e4170880b0bba177c4da881300be07dc02b808e805f04444028d710bba177c409853904c2202a010c00f0a76114407d8001001e23e400981ab04ae12542b682fd042e1f6c0938c9b0f261e3415f815b0dde1aec357871b17860854107831b046a07dc15188cf036a28f40ed839300e900060008167005e0b04010816b132205a40b8403b814e12841c88236805f00040b38171005e03140008169016a04fc15d897a8067000c024402f805e003c211800102ce063c019813f0586000c1be403380c200be017800102ce003c40e88f9118200cc01d853d11260aec09f810d009e21542f780830a4e233c0e280b5083a0174631403b8002059c1888048806700c43ed402f8002059c0c88048802700cc3ed4001802600bc00780fb000200ec29c845f057a14cc06580bf07e6148c0e1813718a604f2017c001005e022a048c183015a0eea045c08b0002003c162808902f614cc06580a300df0e942c6806e811700a4000406b9502180a02dc53908bd00be225809c8053072400e40138002003c437806b0122004c0178001001e03ec438886f057a14cc4368029012e280404540298f8e219404185ef107e016c6118028812321bc000800f00d6024204bc14d15910246536886d001e025c05a813510ba0fcc20e80910865025e536886d002600bc000809707e6024404c8a01027a11e409c813b026e038c654409982ee05a40a34091805e06640cd818710c204e42dd401390de000404882c5001e025c299886d002619ba04bcd6910dd025629c885c81230004437806b001d022e05f886f0a4604d409b80ed10b902260df810680df070c0d7402f90de0004007802f00d702fc29980ca805f21bc000800f14da21b44c4802f10ba0fcc0a585c2805f21bc297816e800301bc035806f103e01bc40e8807000203ec007802f017e14cc052402f89420bfc007807f0a6602942918539005e202a037c43b01f6006c037800f0a761f6a040c53706e101be03088f9001e000429d8030805f0fcc09b83b90b861574017824f171e054c03740318062003a036c14d00e1016e0d380d900b60baa009c06d002501be20183d680b321bc01980e48003000402c806b811a1f02034c01b01f50166007853b00020dd201dc01b0fb50006007803b00b2000403480ab015a0afc34e406980b2018629d800e80bf07a4025c533001d00ee02c800f0306017c05f853910ba100c1f9842f0332066c01d804b10c1017e007853310d90166007881d1a9200e4079818308060fcc2178199033600ec636804b82720ee201cc53711e5008e09881230185008609f82c11532045a00cc3f3077200bc0a1401382d20482007c8e711ca004c00787d5003221a4013802280270064434800f0faa004c013881680270064434800f0faa004c0c7836700420b240bc8a95066e0dac1fc804b017200e2025c403020500e6099842e80270064434800f0faa071c00c8869004200e4010831b11ca004c2f4801910d2003c3ea806b05ee012c02c8aab0f0e1e544e480851191016600787d500320164434404b8096040c40b4059819e22ea025c01910d2003c01387d48043004c00787d5003221a4025814f00420bb400787d501520eb445d4021801e1f5400c886900960b241bc818b004e0082025c00f0faa006443480e913ed008600787d511ca006443480b70471004e00787d50032025c434400f803221a415d801910d20084007836711ca006443481f915a622441b98816801f003c009804b0532313c0078013009622ec24a8021031a0314472805f0532027c00c88690bb617a40af830105f201ec42788c9023e01a46314013801e239401080c5003221a409888e300260a641768311060a06441bb8a8911760674154841f043e10d44468529102e) (ReplayFast.packedGroup 5 0x148c1c380cc802f23040058003018a0004008800f0ada004c18080d502ca102a009c00b0376001607d800101260014001800f00360252002c0fb0022000400185e9001e15b4005801b002e00141b4812b10ca0e340ef4005802e000c000800f003606b40468005057a0aac0e1811518a6067c1e08012800b002c0078003003606b40468017003e0064002401f8036066c0cc80c68033002c0078003003606b40468017057a03d413881c1177900160058011001e00040018093003606b40468017057a0fcc2ed844509660aac0e1831b033e29cc4e080dc8007003c00f80270846009c00f8003001e14e429d880a8007003c0088001003e002c013802506ce0b2408c830113561e1c3ca818f0bb617a420183f3000a12cc539860d063615fc0a280190a4e000a013c025004e003c00f85390f96148c1c34027804e009200fc0250fb6002c1648367003e046400880311039007e460800b0056224c050819100220d9c230807d031e00042f4800f0ada0e44250802d003e233a016c42505b500ae06f816102090096007800b0002024c1cc80250a7605f2012c00101260094000800f00ce0252012c2cb002e000400885e9001e15b400580910806078401f830101f6019c1138233094221941c6801f886a01aa00bc0010042024a008c8f903d223e400786170002019c43882c7050619941a0400b805607a4015800b192603ec00785390a460e1c443400b80160004015800f092e005c0af80a70a7201ec008856d0bd20c04609812b055225a46258793072612f434a80bd021e0104016842703520c0a008c00f0056002c00080170a72004444a861702be125c053807b11a20b1c03181b118d1005e005802b0002003c00b83010a7614e41d68523003e1f043e5826b0fa1007e007802b0016005c18080010bb614e429d8011003e11ec69b80851015007e007802b0a7600440138002802f1f7401280118002019c005802b001e14e442e8871060214ec00f83ad0a46201c1cc8865050a0054008401380ae0622008c2cb007e119c00982270396302400b81948017002c01e8c928017000401985e9001e15b401585db159e14ec2918539055a00d40c880b10532002c0648cad1016204c0088227005d002e0158033001e15b400085e90bb6148c29c823f0f0e1e443a187950a7600f43e087a31016002c0328812807b00ac00785230a7200d401bc0b1032232b201ac00100ce2c3c42e8037022900ce5808033032200ac00782bb053206c430b40258056003c29d80248067046c000402b91e600ac3ed88f900660074460849b001e00042f483010a4e26ac3c8874308d2233c0af856d014e)) (q (ReplayFast.packedGroup 4 0x260068005000e125400085e9001e000c3ed8011014e004c00a85a5001214f430083fd0f261cfc34a809b017a01e421387150cbe011a004c003002a08f400687db000e000400880a7092a003c0af807b119e00140e485e905da0be442a82bb00a20cb4633837915920fbc0c981b30012021c2ae85b304462834139839104ba224a00ac00f00720012008c21b0021004e00380010bd2003c2b583931419004615d800316be080a006c0050002019c007800b03590016003800f003a14cc0024007800e0074003800100ce21bc001815d01f9001e007853b001e000c003853302ba0292005c003038d001e00080670006003c0308439100d001600280a5003a004400580130f82008c01084950002003c003881301922b44284857c800f003c29c880b0006089c188823d01f20a640038015001a0f1c11585b504b9004e00181c70021002e005801c802300740008067100e002e0018439001d00160008067103e000c4388429000e0f2a001c0030096000c00785370039000e1b8800f002215b40058001000603140028367002e004c18089ed0a461e1c3c6879512b6281415680cd05060cc40978028802f230400b88930006000400885e9001e15b400983010075005e00780110002005c009830113561e344ad85db000a000c062800b0bce) (ReplayFast.packedGroup 2 0x68001000a002c07d4001800a03ec001804d000e1f3c000800f1186063411e8009056a0302004c009000e126c00280fb00060c44000806115a220442ae842108ad002600280fb0012003600288c08013003c002803708b10016007800d11f200140e4800100ce1144002800f0a760022006c53b0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296181 : (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) p2296181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h44 h52 h58 h64 h66 h90 h91 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3979,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4099 u126 126),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R u101 Z2317 101),Z3434⟩,⟨Z635,Z1520,(R u57 Z2497 57),Z3661⟩,⟨Z796,Z1657,Z2808,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1122,Z2029,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z441,(R Z4120 u114 114),Z441,Z441⟩,(R u91 (R Z1388 u89 89) 91),Z2348,Z3483⟩,⟨Z701,Z1557,(R u52 Z2648 52),Z3716⟩,⟨Z833,Z1788,Z2856,Z3897⟩⟩,⟨⟨⟨Z261,Z4051,Z261,Z261⟩,(R u71 Z1165 71),(R (R Z2138 u44 44) u58 58),Z3324⟩,⟨⟨(R u91 Z538 91),(R (R Z4137 u106 106) u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u91 Z1425 91),Z2401,Z3550⟩,⟨(R u71 Z739 71),(R u91 Z1591 91),(R u52 Z2665 52),Z3760⟩,⟨Z950,Z1853,Z2909,Z3940⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4069,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1200,(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨⟨Z579,(R Z4153 u114 114),Z579,Z579⟩,Z1487,(R (R Z2458 u44 44) u64 64),Z3611⟩,⟨Z772,(R Z1628 u64 64),Z2758,Z3824⟩,⟨Z1002,(R u101 Z1892 101),(R u57 Z3010 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3985,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1089,(R u37 (R u7 Z1971 7) 37),Z3230⟩,⟨⟨(R u71 Z363 71),Z4106,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1229,Z2332,Z3445⟩,⟨Z652,Z1529,(R u52 Z2553 52),Z3668⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),Z2821,Z3874⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z1127,Z2049,Z3299⟩,⟨⟨(R (R Z461 u2 2) u26 26),Z4125,(R (R Z461 u2 2) u26 26),(R (R Z461 u2 2) u26 26)⟩,(R (R u91 Z1392 91) u123 123),Z2370,Z3505⟩,⟨Z705,Z1569,(R u52 Z2652 52),Z3733⟩,⟨Z871,(R (R Z1817 u67 67) u97 97),(R u52 Z2866 52),Z3909⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z4056 u106 106),(R u66 Z284 66),(R u66 Z284 66)⟩,(R u71 Z1172 71),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨⟨Z549,(R Z4141 u114 114),Z549,Z549⟩,(R u90 Z1432 90),Z2409,Z3586⟩,⟨(R u71 Z746 71),(R u91 Z1597 91),(R u37 Z2703 37),Z3776⟩,⟨Z970,(R Z1868 u116 116),(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4073 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,Z2267,Z3388⟩,⟨⟨Z595,(R Z4157 u114 114),Z595,Z595⟩,(R (R Z1498 u89 89) u125 125),Z2463,Z3615⟩,⟨Z777,(R Z1632 u64 64),Z2768,Z3829⟩,⟨(R Z1021 u116 116),(R u37 Z1907 37),(R u57 Z3106 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z3990 u106 106),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1100,(R u101 (R u71 Z1997 71) 101),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4110,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u122 (R u90 Z1327 90) 122),Z2339,Z3454⟩,⟨Z676,(R u90 Z1537 90),Z2594,Z3691⟩,⟨Z804,Z1726,Z2833,Z3878⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4010,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u7 Z1137 7),Z2056,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R Z4129 u126 126),(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,Z1412,(R (R Z2381 u106 106) u126 126),Z3521⟩,⟨(R u7 Z716 7),Z1582,(R u52 Z2656 52),Z3750⟩,⟨(R u90 (R u66 Z904 66) 90),(R u52 Z1824 52),(R Z2883 u64 64),Z3925⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,Z1184,(R Z2193 u44 44),Z3351⟩,⟨⟨Z558,(R Z4145 u126 126),Z558,Z558⟩,Z1448,Z2418,Z3593⟩,⟨Z754,Z1607,(R u37 Z2716 37),Z3801⟩,⟨Z982,(R u37 Z1875 37),(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4077 u126 126),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1215,(R (R Z2275 u106 106) u124 124),Z3417⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1503,Z2482,Z3620⟩,⟨Z783,Z1639,Z2776,Z3837⟩,⟨Z1028,(R u37 Z1911 37),(R u57 Z3116 57),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3994,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1107,Z2022,Z3247⟩,⟨⟨(R u1 Z389 1),(R Z4114 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 (R Z1335 u89 89) 90),Z2343,Z3472⟩,⟨Z688,(R Z1550 u126 126),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3708⟩,⟨(R u1 Z819 1),(R (R (R Z1759 u97 97) u106 106) u114 114),Z2841,Z3882⟩⟩,⟨⟨⟨Z184,(R Z4014 u124 124),Z184,Z184⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z3319⟩,⟨⟨(R Z519 u27 27),(R Z4133 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R Z1418 u26 26) u27 27),Z2388,Z3531⟩,⟨(R u7 Z723 7),(R u91 Z1586 91),(R u52 Z2661 52),Z3756⟩,⟨(R Z938 u27 27),(R u52 Z1834 52),Z2894,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4064,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1194,(R (R Z2217 u105 105) u123 123),Z3372⟩,⟨⟨(R Z571 u44 44),Z4149,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1470,Z2430,Z3604⟩,⟨Z764,Z1612,(R u101 Z2742 101),Z3816⟩,⟨(R u52 Z990 52),(R u37 Z1883 37),(R (R u57 Z2929 57) u58 58),Z3956⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4089,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1221,(R u37 Z2294 37),Z3427⟩,⟨⟨(R Z620 u5 5),(R (R Z4165 u124 124) u126 126),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1510,Z2486,Z3641⟩,⟨Z790,Z1653,(R (R Z2801 u114 114) u126 126),Z3860⟩,⟨(R Z1047 u5 5),(R u101 Z1933 101),(R u57 Z3124 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3980,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1076,(R u101 Z1940 101),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z343 7),Z4101,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1226,(R (R Z2325 u105 105) u125 125),Z3437⟩,⟨Z641,(R Z1525 u26 26),(R u57 Z2503 57),Z3663⟩,⟨Z797,Z1658,Z2811,Z3866⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,Z1123,Z2031,(R Z3262 u123 123)⟩,⟨⟨Z444,(R Z4121 u114 114),Z444,Z444⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2351,Z3486⟩,⟨Z702,Z1562,(R u52 Z2649 52),Z3718⟩,⟨Z864,Z1799,Z2858,Z3899⟩⟩,⟨⟨⟨Z267,Z4053,Z267,Z267⟩,(R u71 Z1167 71),(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z4138 u106 106) u126 126),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u91 Z1426 91),Z2404,Z3551⟩,⟨(R u71 Z740 71),(R u91 Z1592 91),(R u52 Z2667 52),Z3762⟩,⟨(R u91 Z952 91),(R Z1865 u116 116),(R Z2910 u116 116),Z3941⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4070 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1202,Z2254,Z3384⟩,⟨⟨Z581,(R Z4154 u114 114),Z581,Z581⟩,(R Z1494 u89 89),(R (R Z2460 u44 44) u64 64),Z3612⟩,⟨Z774,(R Z1629 u64 64),Z2762,Z3825⟩,⟨Z1017,(R u101 Z1901 101),(R u57 Z3011 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3987,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1091,(R u37 (R u7 Z1973 7) 37),Z3231⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1231,Z2333,Z3446⟩,⟨Z663,(R u90 Z1531 90),(R u52 Z2557 52),Z3670⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),Z2824,Z3875⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4006,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1128,Z2051,Z3300⟩,⟨⟨(R u66 Z477 66),(R Z4126 u124 124),(R u66 Z477 66),(R u66 Z477 66)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2376 u106 106) u126 126),Z3506⟩,⟨(R u7 Z710 7),(R Z1579 u27 27),(R u52 Z2653 52),Z3739⟩,⟨Z877,Z1818,Z2869,Z3911⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4057,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u71 Z1174 71),Z2170,Z3331⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,(R u90 Z1434 90),Z2411,Z3587⟩,⟨(R u71 Z748 71),(R u91 Z1598 91),(R u37 Z2706 37),Z3778⟩,⟨Z976,(R Z1869 u116 116),(R u57 Z2921 57),Z3948⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,(R (R Z2270 u106 106) u124 124),Z3390⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,(R (R Z1499 u89 89) u125 125),Z2464,Z3616⟩,⟨Z778,Z1634,Z2770,Z3830⟩,⟨(R Z1022 u116 116),(R u37 Z1908 37),(R u57 Z3110 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3991,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1101,(R u101 (R u71 Z1999 71) 101),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4111 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u122 (R u90 Z1329 90) 122),Z2340,Z3456⟩,⟨Z678,(R u90 Z1538 90),(R u52 Z2600 52),Z3692⟩,⟨Z806,Z1729,Z2834,Z3879⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4011 u114 114),(R u66 Z181 66),(R u66 Z181 66)⟩,(R u7 Z1139 7),Z2057,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,Z1413,Z2382,Z3524⟩,⟨(R u7 Z719 7),Z1583,(R u52 Z2658 52),Z3752⟩,⟨(R u90 (R u66 Z907 66) 90),Z1825,Z2887,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4061,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1187,(R Z2194 u44 44),Z3352⟩,⟨⟨(R Z568 u44 44),Z4146,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1450,Z2420,Z3599⟩,⟨Z758,Z1608,Z2722,Z3806⟩,⟨(R u52 Z985 52),(R u37 Z1876 37),(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨Z334,Z4078,Z334,Z334⟩,Z1217,Z2276,Z3422⟩,⟨⟨Z602,(R Z4162 u124 124),Z602,Z602⟩,Z1504,Z2483,Z3632⟩,⟨Z785,Z1641,Z2783,Z3854⟩,⟨Z1032,(R u37 Z1912 37),(R u57 Z3117 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1109,Z2025,Z3257⟩,⟨⟨(R u1 Z398 1),(R Z4115 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1372 91),Z2345,Z3477⟩,⟨Z698,Z1553,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3710⟩,⟨(R u1 Z823 1),Z1765,Z2843,Z3883⟩⟩,⟨⟨⟨Z185,(R Z4015 u126 126),Z185,Z185⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z3321⟩,⟨⟨(R u91 Z525 91),(R (R Z4134 u106 106) u114 114),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 (R u90 Z1421 90) 91),Z2389,Z3534⟩,⟨(R u7 Z725 7),Z1588,(R u52 Z2662 52),Z3757⟩,⟨(R Z942 u27 27),(R u52 Z1837 52),(R Z2906 u116 116),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4065,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,(R Z2218 u105 105),Z3373⟩,⟨⟨(R Z572 u44 44),(R Z4150 u124 124),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1471,Z2434,Z3608⟩,⟨Z768,Z1614,(R (R Z2748 u113 113) u125 125),Z3820⟩,⟨Z991,(R u37 Z1885 37),(R u57 Z3000 57),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4091 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2299,Z3428⟩,⟨⟨(R Z621 u5 5),(R Z4166 u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,Z2487,Z3645⟩,⟨Z791,Z1654,(R (R Z2804 u114 114) u126 126),Z3861⟩,⟨Z1051,(R u101 Z1934 101),Z3166,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3983,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1079,Z1957,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1227,Z2329,Z3439⟩,⟨(R (R Z647 u69 69) u73 73),(R u90 Z1527 90),(R u52 Z2544 52),Z3665⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),Z2815,Z3868⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,Z1124,Z2033,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z447,Z4123,Z447,Z447⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2353,Z3501⟩,⟨Z703,Z1563,(R u52 Z2650 52),Z3719⟩,⟨Z865,(R (R Z1813 u67 67) u97 97),Z2859,Z3901⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4054,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u71 Z1169 71),(R (R Z2141 u44 44) u58 58),Z3326⟩,⟨⟨Z546,(R Z4139 u106 106),Z546,Z546⟩,(R u91 Z1428 91),Z2406,Z3581⟩,⟨(R u71 Z742 71),Z1594,(R u52 Z2670 52),Z3763⟩,⟨(R u91 Z961 91),Z1866,(R Z2911 u116 116),Z3944⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1205,Z2256,Z3385⟩,⟨⟨Z591,(R (R Z4155 u114 114) u124 124),Z591,Z591⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z775,(R Z1630 u64 64),Z2764,Z3827⟩,⟨(R Z1018 u116 116),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3013 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3988,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1097,(R u37 (R u7 Z1974 7) 37),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4108 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2335,Z3449⟩,⟨Z673,(R u90 Z1532 90),Z2560,Z3689⟩,⟨Z802,Z1712,Z2829,Z3876⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z4008 u106 106),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1129,Z2054,Z3310⟩,⟨⟨(R u90 Z478 90),(R Z4127 u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1394,(R (R Z2378 u106 106) u126 126),Z3509⟩,⟨(R u7 Z713 7),(R u91 Z1580 91),(R u52 Z2654 52),Z3742⟩,⟨(R u90 Z901 90),Z1819,(R u52 Z2872 52),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u71 Z1175 71),(R Z2191 u44 44),Z3337⟩,⟨⟨Z552,Z4143,Z552,Z552⟩,Z1437,Z2414,Z3589⟩,⟨(R u71 Z749 71),Z1603,(R u37 Z2710 37),Z3784⟩,⟨(R u52 Z977 52),(R Z1870 u116 116),(R u57 Z2922 57),Z3949⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4075,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,(R (R Z2272 u106 106) u124 124),Z3403⟩,⟨⟨Z597,(R Z4159 u124 124),Z597,Z597⟩,Z1500,Z2467,Z3618⟩,⟨Z779,Z1635,Z2771,Z3833⟩,⟨Z1023,(R u37 Z1909 37),(R u57 Z3111 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3992,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1102,(R u101 (R u71 Z2000 71) 101),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4112 u126 126),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u122 (R u90 Z1330 90) 122),Z2341,Z3458⟩,⟨Z682,Z1540,Z2620,Z3696⟩,⟨Z808,(R Z1735 u2 2),Z2837,Z3880⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4012,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u7 Z1143 7),(R u57 Z2067 57),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1414,Z2383,Z3527⟩,⟨(R u7 Z720 7),(R u91 Z1584 91),(R u52 Z2659 52),Z3753⟩,⟨Z917,(R u52 Z1830 52),Z2888,Z3929⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z4062 u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1191,(R Z2195 u44 44),Z3353⟩,⟨⟨(R Z569 u44 44),(R Z4147 u114 114),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1451,Z2424,Z3601⟩,⟨Z759,Z1609,(R u101 Z2729 101),Z3811⟩,⟨(R u52 Z986 52),(R u37 Z1879 37),(R u57 Z2926 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4085 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1219,(R u37 Z2278 37),Z3424⟩,⟨⟨Z605,(R Z4163 u126 126),Z605,Z605⟩,Z1508,Z2484,Z3633⟩,⟨Z787,Z1647,Z2795,Z3858⟩,⟨Z1036,(R u37 Z1913 37),(R u57 Z3118 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3996 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1112,Z2026,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z410,Z4116,Z410,Z410⟩,(R u91 Z1373 91),Z2346,Z3479⟩,⟨Z699,Z1555,(R (R Z2643 u113 113) u116 116),Z3713⟩,⟨(R u1 Z825 1),Z1773,Z2850,Z3885⟩⟩,⟨⟨⟨Z186,Z4016,Z186,Z186⟩,(R u71 Z1161 71),Z2124,Z3322⟩,⟨⟨Z526,(R Z4135 u106 106),Z526,Z526⟩,(R u91 (R u90 Z1422 90) 91),Z2392,Z3545⟩,⟨(R u71 Z733 71),Z1589,(R u52 Z2663 52),Z3758⟩,⟨(R Z943 u27 27),Z1845,(R Z2907 u116 116),Z3937⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1197,(R (R Z2219 u105 105) u123 123),Z3375⟩,⟨⟨Z576,(R Z4151 u126 126),Z576,Z576⟩,Z1472,Z2435,Z3609⟩,⟨Z770,Z1618,Z2753,Z3821⟩,⟨Z997,(R u37 (R Z1888 u5 5) 37),(R u57 Z3001 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4095,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1223,(R u101 Z2304 101),Z3432⟩,⟨⟨(R Z625 u5 5),(R Z4167 u126 126),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1515,(R u57 Z2490 57),Z3647⟩,⟨Z794,Z1655,(R (R Z2805 u114 114) u126 126),Z3862⟩,⟨Z1058,(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),(R Z3977 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3984,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1087,(R u37 (R u7 Z1962 7) 37),Z3211⟩,⟨⟨(R u71 Z362 71),(R Z4105 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1228,Z2330,Z3443⟩,⟨(R (R Z651 u69 69) u73 73),Z1528,Z2547,Z3666⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),Z2817,Z3873⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,Z1126,Z2034,Z3298⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2359,Z3503⟩,⟨Z704,Z1568,(R u52 Z2651 52),Z3722⟩,⟨Z868,(R (R Z1814 u67 67) u97 97),(R u52 Z2860 52),Z3907⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4055,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u71 Z1171 71),(R Z2142 u58 58),Z3327⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,(R u90 Z1431 90),Z2408,Z3585⟩,⟨(R u71 Z745 71),Z1595,Z2700,Z3764⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1867 u116 116),(R u57 Z2919 57),Z3945⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1207,Z2258,Z3386⟩,⟨⟨Z593,(R (R Z4156 u114 114) u126 126),Z593,Z593⟩,(R (R Z1496 u89 89) u125 125),Z2462,Z3614⟩,⟨Z776,(R Z1631 u64 64),Z2767,Z3828⟩,⟨(R Z1020 u116 116),(R u37 Z1906 37),(R (R (R Z3075 u44 44) u58 58) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3989,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1098,(R u101 (R u71 Z1988 71) 101),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1254 57),Z2336,Z3452⟩,⟨Z675,Z1534,(R Z2566 u58 58),Z3690⟩,⟨Z803,Z1723,Z2831,Z3877⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4009,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u7 Z1132 7),Z2055,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R Z4128 u126 126),(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1411,(R (R Z2380 u106 106) u126 126),Z3515⟩,⟨(R u7 Z714 7),Z1581,(R u52 Z2655 52),Z3746⟩,⟨(R u66 Z902 66),(R u52 Z1821 52),(R u52 Z2878 52),Z3923⟩⟩,⟨⟨⟨Z288,(R Z4059 u114 114),Z288,Z288⟩,Z1182,(R Z2192 u44 44),Z3339⟩,⟨⟨Z557,(R Z4144 u124 124),Z557,Z557⟩,Z1447,Z2415,Z3591⟩,⟨(R u71 Z751 71),Z1606,(R u37 Z2712 37),Z3795⟩,⟨(R u52 Z980 52),(R u37 Z1873 37),(R u57 Z2923 57),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4076 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1213,(R (R Z2273 u106 106) u124 124),Z3415⟩,⟨⟨Z598,(R Z4160 u126 126),Z598,Z598⟩,Z1502,Z2473,Z3619⟩,⟨Z780,Z1636,Z2773,Z3835⟩,⟨Z1025,(R u37 Z1910 37),(R u57 Z3112 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z3993 u114 114),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1103,Z2011,Z3246⟩,⟨⟨Z386,Z4113,Z386,Z386⟩,(R u122 (R u90 Z1332 90) 122),Z2342,Z3469⟩,⟨Z685,(R u90 Z1543 90),Z2639,Z3707⟩,⟨(R u1 Z817 1),(R u66 Z1751 66),Z2839,Z3881⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4013,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z3318⟩,⟨⟨(R Z514 u27 27),(R Z4132 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R Z1415 u26 26) u27 27),Z2385,Z3528⟩,⟨(R u7 Z722 7),(R u91 Z1585 91),(R u52 Z2660 52),Z3754⟩,⟨Z921,Z1831,Z2893,Z3931⟩⟩,⟨⟨⟨Z293,(R Z4063 u126 126),Z293,Z293⟩,Z1193,Z2205,Z3359⟩,⟨⟨(R Z570 u44 44),Z4148,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1469,Z2427,Z3602⟩,⟨Z761,Z1611,(R u101 Z2736 101),Z3813⟩,⟨(R u52 Z989 52),(R u37 Z1880 37),(R u57 Z2928 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4087,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1220,(R u37 Z2291 37),Z3425⟩,⟨⟨Z609,Z4164,Z609,Z609⟩,Z1509,Z2485,Z3635⟩,⟨Z788,Z1648,(R (R Z2800 u114 114) u126 126),Z3859⟩,⟨(R Z1046 u5 5),(R u37 Z1914 37),(R u57 Z3123 57),(R Z3974 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3997 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1114,Z2028,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R u91 Z1384 91),Z2347,Z3481⟩,⟨Z700,Z1556,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3715⟩,⟨(R u1 Z830 1),Z1787,Z2855,Z3895⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,(R u71 Z1163 71),Z2135,Z3323⟩,⟨⟨(R u91 Z529 91),(R Z4136 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 (R u90 Z1423 90) 91),Z2394,Z3548⟩,⟨(R u71 Z736 71),(R u91 Z1590 91),(R u52 Z2664 52),Z3759⟩,⟨(R u91 Z948 91),Z1849,(R Z2908 u116 116),Z3939⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4068,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨⟨Z577,Z4152,Z577,Z577⟩,Z1473,(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨Z771,Z1627,Z2755,Z3823⟩,⟨Z999,(R u101 Z1891 101),(R u57 Z3002 57),Z3959⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4097 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,(R u101 Z2311 101),Z3433⟩,⟨Z628,Z1516,(R u57 Z2493 57),Z3651⟩,⟨Z795,Z1656,Z2806,Z3863⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64),(R Z3978 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296181 ok2296181)
