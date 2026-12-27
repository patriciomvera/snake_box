import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2461438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 1351717) (lf 1630403) (lf 109412288176133265261609002)) (node (node (lf 139271) (lf 1695751) (lf 139271) (lf 139271)) (lf 89464347826474012186542088) (lf 1827023) (lf 17248887001)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 4362477609) (lf 6376104027) (lf 3178765)) (node (node (lf 121506840682645) (lf 125357211287616) (lf 121506840682645) (lf 121506840682645)) (lf 4362559517) (lf 12986944728738600452128) (lf 3359035))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 12027736546106338197510) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 46734814781461) (lf 16980476124)) (node (node (lf 47832446984211) (lf 16912842796) (lf 47832446984211) (lf 47832446984211)) (lf 1499317) (lf 12839352759550854397980) (lf 3408153)) (node (node (lf 14966595743) (lf 2064579) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 57731139264549) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3539315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 745539) (lf 69826438291503)) (node (node (lf 1543675923) (lf 16912678936) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907620) (lf 52232641372183) (lf 140754603065534)) (node (node (lf 48929945346069) (lf 102266795671606) (lf 48929945346069) (lf 48929945346069)) (lf 1499191) (lf 8265136760400524181660) (lf 3227943)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 106115691372703) (lf 1892455) (lf 3440973))) (node (node (node (lf 84122371432581) (lf 10469212167) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 7315628109) (lf 1657385143260282928)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 14564384981) (lf 3187075)) (node (node (lf 972865490711134344) (lf 12482895930) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953542185) (lf 122610245099679) (lf 3211569)) (node (node (lf 123708011454617) (lf 126459138850916) (lf 123708011454617) (lf 123708011454617)) (lf 4362543153) (lf 7047274537) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (lf 55528357404707) (lf 11953868503918561476612) (lf 130857723322538)) (node (node (lf 385031) (lf 14362001415) (lf 385031) (lf 385031)) (lf 792726454291169416) (lf 6510223377) (lf 1900760)) (node (node (lf 117110136283269) (lf 100067101294636) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 990879889489084556) (lf 1695811) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362510381) (lf 123709890961569) (lf 3195197))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (lf 125906229436579) (lf 15637995717) (lf 1067481769849749676)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 129205167055019) (lf 12544200349672429731860) (lf 69827243663423)) (node (node (lf 100615582834835) (lf 105565196386356) (lf 100615582834835) (lf 100615582834835)) (lf 1532087) (lf 121510733455517) (lf 3522841)) (node (node (lf 12819095703) (lf 14228774996) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 581639) (lf 3195259) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 1679555) (lf 140203773452463)) (node (node (lf 1220755) (lf 98966515908636) (lf 1220755) (lf 1220755)) (lf 1433647) (lf 103367511432038939215052822) (lf 17249067261)) (node (node (lf 18143619751945) (lf 12214460470) (lf 18143619751945) (lf 18143619751945)) (lf 11437512784544570728486) (lf 1826911) (lf 3408169)) (node (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 11543085063) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 15906513101) (lf 974947)) (node (node (lf 83418980732527781374738436) (lf 98967321215016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 1777879) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511056563710617518104) (lf 1843297) (lf 3391797)) (node (node (lf 8265006124671624741008) (lf 139653412798566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744801) (lf 15638257893) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 15369674949) (lf 7315693645)) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (lf 1044931881915957384) (lf 6107603027) (lf 8523833435)) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318390276241) (lf 122060556427418) (lf 3457297)) (node (node (lf 2214846487) (lf 14362894422) (lf 2214846487) (lf 2214846487)) (lf 1423172670513840156) (lf 9445746397715736690848) (lf 3326269))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 15638077577) (lf 7449960551)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 3288703013) (lf 121510599237781) (lf 69826438225983)) (node (node (lf 118209782210711) (lf 13893009460) (lf 118209782210711) (lf 118209782210711)) (lf 1532051) (lf 139103322218701) (lf 3178785)) (node (node (lf 35736342749209) (lf 15034081376) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 13134568224772871192612) (lf 3227975))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 1925327) (lf 7449976881)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 118761685827734) (lf 17249067201)) (node (node (lf 84628054252196339615170568) (lf 123157516910646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437512784544503480342) (lf 53332690001951) (lf 3522857)) (node (node (lf 106113677910169) (lf 125358687682646) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588751483038) (lf 130857454854342) (lf 3539285))) (node (node (node (lf 1155085) (lf 12214255623) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 99516339626131) (lf 11274838056) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 15101272277) (lf 3416479)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 8254873643) (lf 53332690018385) (lf 3522869)) (node (lf 2886000675) (lf 140750441922720) (lf 1908965) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 125908377182341) (lf 139104127639781)) (node (node (lf 1433735) (lf 2064391) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 1744981) (lf 141304224653533)) (node (node (lf 47830433718291) (lf 117659287601196) (lf 47830433718291) (lf 47830433718291)) (lf 797232803100295312) (lf 53332555767885) (lf 3178773)) (node (node (lf 6375596055) (lf 15302418532) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 7181492323) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 1044953874094915720) (lf 7449927727)) (node (node (lf 14026940553) (lf 117657945423896) (lf 14026940553) (lf 14026940553)) (lf 97318390243469) (lf 118761551593620) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 3557072917) (lf 121510330736797) (lf 3227941)) (node (node (lf 35736342732825) (lf 15436734566) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405487) (lf 129757943210148) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 7315529777)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 53332287348821) (lf 141304224555201)) (node (node (lf 720660063086346376) (lf 139650191573046) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 105785658228184424664121374) (lf 3309867)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 4362592313) (lf 130857387475110) (lf 3473751))) (node (node (node (lf 95118293082253) (lf 12885426183) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 778319) (lf 8523800631)) (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 3288703017) (lf 15101272217) (lf 3547567)) (node (node (lf 6241394717) (lf 13893107776) (lf 6241394717) (lf 6241394717)) (lf 12550758555) (lf 53332555800609) (lf 3473719)) (node (lf 11208532131) (lf 581699) (lf 1925227) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 1613893) (lf 16040960235)) (node (node (lf 253969) (lf 1695879) (lf 253969) (lf 253969)) (lf 89464347826477860678582280) (lf 1958095) (lf 17181769944)) (node (node (lf 99516339626117) (lf 16912810024) (lf 99516339626117) (lf 99516339626117)) (lf 3288670225) (lf 6241869907) (lf 3260685)) (node (node (lf 121506572181645) (lf 126456722931776) (lf 121506572181645) (lf 121506572181645)) (lf 3959857197) (lf 12986944728738332016672) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 15503909063) (lf 130307497500845)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 48933972254741) (lf 140754468831452)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (lf 1532085) (lf 139103322218715) (lf 3424537)) (node (node (lf 10671579287) (lf 17046683715) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 59930162520101) (lf 3522881))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 876635) (lf 110621361574202983892762670)) (node (node (lf 10109185061857406386195) (lf 139648178307096) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1062946280693907596) (lf 103367511432038939215151174) (lf 140754602934462)) (node (node (lf 18143619768329) (lf 105565330604086) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 9298167940976811344028) (lf 3309863)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117047) (lf 57731273482311) (lf 3457357))) (node (node (node (lf 92919001325701) (lf 10470088732) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 100344827939109294114897932) (lf 1657385142991847472)) (node (node (lf 46731190509573) (lf 16912711708) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 14564384981) (lf 3195139)) (node (node (lf 972865490711117960) (lf 13893058618) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953542169) (lf 140202699579551) (lf 3244337)) (node (node (lf 123708011454609) (lf 16913301604) (lf 123708011454609) (lf 123708011454609)) (lf 4362477601) (lf 7047258153) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (lf 55528894275619) (lf 11953940561512599404548) (lf 1941613)) (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (lf 1044931881915957412) (lf 12396644407632502292496) (lf 17181769944)) (node (node (lf 6641530511650192507012) (lf 102266124582956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 14967087323) (lf 3260687)) (node (node (lf 990878240020267148) (lf 14227767363) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362510365) (lf 141302345474209) (lf 3244349))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 14564253833) (lf 1135037413930401964)) (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 12544182333624451366932) (lf 69827243532351)) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (lf 1499299) (lf 139103053766813) (lf 3195163)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 1794253) (lf 1076488969238724782)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 122609976533143) (lf 141304359002337)) (node (node (lf 48930482233353) (lf 13893025846) (lf 48930482233353) (lf 48930482233353)) (lf 11437512784544570728470) (lf 53332690034775) (lf 3424553)) (node (node (lf 87046201075363972919820304) (lf 16913170516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866543) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 11342585993) (lf 11543830572) (lf 11342585993) (lf 11342585993)) (lf 8486322021408760414342) (lf 15906480325) (lf 974931)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 14564384921) (lf 3293443)) (node (node (lf 10404369013426501156891) (lf 125356808634426) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 53332690051161) (lf 3424565)) (node (node (lf 8265006124671490523280) (lf 17047715966) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197630113) (lf 1908967) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 14295801989) (lf 7315693613)) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 1044931881915941000) (lf 5704933395) (lf 8523833403)) (node (node (lf 1237015) (lf 11543371820) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 1810525) (lf 3490065)) (node (node (lf 4228128799) (lf 15033172035) (lf 4228128799) (lf 4228128799)) (lf 1423169371576303644) (lf 6913040483) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 1044953874766020804) (lf 8523735147)) (node (node (lf 11879456909) (lf 10201194520) (lf 11879456909) (lf 11879456909)) (lf 90673421184014633310388236) (lf 121510330671253) (lf 14093884496544902529118)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598329962642) (lf 123709890863261) (lf 3359011)) (node (node (lf 53328528793625) (lf 15301640271) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 13134568226422339960868) (lf 3293511))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 1794243) (lf 7449944145)) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 999917878962077846) (lf 141304358772929)) (node (node (lf 84628054252200188107210760) (lf 125356540198966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465886920854) (lf 69825498701855) (lf 3195179)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588483047582) (lf 130857454854310) (lf 3359063))) (node (node (node (lf 15944059559941) (lf 12214919222) (lf 15944059559941) (lf 15944059559941)) (lf 22542605918217) (lf 1695823) (lf 1666398940256026706)) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (lf 4362477615) (lf 1777877) (lf 3449251)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957843482) (lf 53332690018337) (lf 3359031)) (node (lf 6644097059) (lf 140750441808032) (lf 15638241449) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 8412670172895966150788) (lf 130307900350637)) (node (node (lf 1433759) (lf 2064519) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 48933972369429) (lf 140754468831452)) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (lf 864788446912544912) (lf 53332555767837) (lf 3211543)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 69823350956091) (lf 6913024035) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 1044953874766020744) (lf 8523735087)) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (lf 130304007577765) (lf 120960574849172) (lf 14093884494345342271550)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 1387139475112755220) (lf 139103053717661) (lf 3309861)) (node (node (lf 53328528777241) (lf 2064463) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405471) (lf 127558718357668) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 5436448837) (lf 7047094321)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 48934106603545) (lf 17248821441)) (node (node (lf 7969714099905612644488) (lf 105565599039546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 105785658223678075989245982) (lf 3522861)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 1908841) (lf 3490135))) (node (node (node (lf 95118293049477) (lf 12886007872) (lf 95118293049477) (lf 95118293049477)) (lf 57727112224777) (lf 909391) (lf 7986798679)) (node (node (lf 117108525703317) (lf 117659019165736) (lf 117108525703317) (lf 117108525703317)) (lf 4362477613) (lf 15101272217) (lf 3178761)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (lf 104466155389082) (lf 53332287299617) (lf 3506487)) (node (lf 1351843) (lf 680003) (lf 7449976939) (lf 3473761))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (lf 29139809902627) (lf 55531042086981) (lf 15906726059)) (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 89464347826477860678565896) (lf 1712209) (lf 2097384)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 4362477585) (lf 8255168603) (lf 3162383)) (node (node (lf 720662262378037388) (lf 16913006656) (lf 720662262378037388) (lf 720662262378037388)) (lf 3959857181) (lf 12986944727638820388896) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 2214731785) (lf 94568200896536) (lf 2214731785) (lf 2214731785)) (lf 129204227498147) (lf 51132995510293) (lf 2089087)) (node (node (lf 84023517438318590189256710) (lf 100067638165556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482915) (lf 123709890977949) (lf 3473689)) (node (node (lf 12819095707) (lf 17047249022) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 55531981545509) (lf 3547567))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 1368103) (lf 12175328519692063703106) (lf 131407411994799)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 1062944631225090188) (lf 103367511432038939215151126) (lf 1153061708313116862)) (node (node (lf 48930482233367) (lf 12214362166) (lf 48930482233367) (lf 48930482233367)) (lf 65425170161703) (lf 9298167940976811278492) (lf 3326247)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117039) (lf 56631493189671) (lf 3178833))) (node (node (node (lf 10268778629) (lf 11274616839) (lf 10268778629) (lf 10268778629)) (lf 100617059360931) (lf 14027432133) (lf 1657384043480219696)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 119311441764505) (lf 3227907)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 8265145767599913156766) (lf 3260721)) (node (node (lf 8264866511433774596240) (lf 139653278580836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238511067168) (lf 1621353597059760168) (lf 3277149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 14295867589) (lf 7315742821)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 8560081976655523119240) (lf 1008921229322190992) (lf 17181769944)) (node (node (lf 7822122132367603810436) (lf 105564659515436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 14832853147) (lf 3293455)) (node (node (lf 990879889489035404) (lf 14228676692) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362444829) (lf 9445746397716005191888) (lf 3277117))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 15637995657) (lf 1135037413527748780)) (node (node (lf 5436219409) (lf 105563317338136) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 69826975227967)) (node (node (lf 100615985504407) (lf 13087703092) (lf 100615985504407) (lf 100615985504407)) (lf 1499283) (lf 139103322218709) (lf 3277083)) (node (node (lf 14966841503) (lf 14362992726) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 13134568226422340206628) (lf 3162439))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 1925325) (lf 1144045712696787118)) (node (node (lf 1237139) (lf 102265050841116) (lf 1237139) (lf 1237139)) (lf 4228259887) (lf 122060287959238) (lf 141304359002305)) (node (node (lf 84626873552489231146975240) (lf 116560447045686) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437512781245968597014) (lf 69825498701915) (lf 3457321)) (node (node (lf 88521357631641) (lf 139652204838996) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 108203214755541699262988326) (lf 3473749))) (node (node (node (lf 11342651529) (lf 12080021511) (lf 11342651529) (lf 11342651529)) (lf 8486322024707295297670) (lf 13758931085) (lf 1007715)) (node (node (lf 99516071190675) (lf 102265856147496) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 14564384921) (lf 3326211)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (lf 4228341803) (lf 53332690051153) (lf 3473717)) (node (lf 2617548835) (lf 106115624206496) (lf 15638257833) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 15369543813) (lf 7315497005)) (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 6107619411) (lf 8255135803)) (node (node (lf 17044108140563) (lf 13892943916) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 53332555817045) (lf 3358995)) (node (node (lf 6375612447) (lf 15033983072) (lf 6375612447) (lf 6375612447)) (lf 1423172670111186972) (lf 7181475939) (lf 3326271))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 972891882010476680) (lf 7449960495)) (node (node (lf 10805715081) (lf 13892780056) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 120960776315076) (lf 14093884496544902529086)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 139103322218653) (lf 3391779)) (node (node (lf 53330676293663) (lf 15302516836) (lf 53330676293663) (lf 53330676293663)) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 1925315) (lf 7449944113)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 122060220711062) (lf 17249050849)) (node (node (lf 84628054252200188107194376) (lf 126456051843126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 69825364418591) (lf 3244331)) (node (node (lf 88521223381137) (lf 16913186902) (lf 88521223381137) (lf 88521223381137)) (lf 9371806279240076607646) (lf 127558852591782) (lf 3408215))) (node (node (node (lf 9887652997286160605188) (lf 12482723847) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 31339370061863) (lf 663631) (lf 8523800679)) (node (node (lf 117110136283283) (lf 11274936360) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 14564368537) (lf 3482023)) (node (node (lf 981886983952621714) (lf 13087801408) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 53332689952801) (lf 3408183)) (node (lf 6644129827) (lf 1597507) (lf 15638241449) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 88253503491431971867082756) (lf 1630279) (lf 139104127639725)) (node (node (lf 1695903) (lf 17046683655) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 51132995625029) (lf 17181941996)) (node (node (lf 47830836387863) (lf 125355869110316) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912512144) (lf 53332555702301) (lf 3227927)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 7181459491) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3473779) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1044953874766004360) (lf 69826438324327)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 130304007577741) (lf 990910679573102740) (lf 141304358887615)) (node (node (lf 13745439023113) (lf 16912908340) (lf 13745439023113) (lf 13745439023113)) (lf 12148056213) (lf 139103053652125) (lf 3162407)) (node (node (lf 53328528777233) (lf 2064591) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117051) (lf 129757741613220) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 10200743943) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218610196643) (lf 6241787981) (lf 1657385143260479568)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 53332287348761) (lf 1157564759124213952)) (node (node (lf 972865490711134356) (lf 12482797626) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953558553) (lf 140202833862875) (lf 3457327)) (node (node (lf 123708011454621) (lf 16913268832) (lf 123708011454621) (lf 123708011454621)) (lf 4362592289) (lf 7047274597) (lf 3539287))) (node (node (node (lf 112711552966797) (lf 1105987) (lf 112711552966797) (lf 112711552966797)) (lf 89462576903014139050622984) (lf 1712335) (lf 7986798647)) (node (node (lf 99516071190661) (lf 123156577386536) (lf 99516071190661) (lf 99516071190661)) (lf 3288702993) (lf 1777817) (lf 3211529)) (node (node (lf 121506840682651) (lf 117660629778496) (lf 121506840682651) (lf 121506840682651)) (lf 4362559541) (lf 12986944728738600517712) (lf 3522871)) (node (lf 11476983971) (lf 811075) (lf 7315742763) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 55531042021381) (lf 16040943787)) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 97318121808009) (lf 6510223437) (lf 2097368)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (lf 91880723694654925561987088) (lf 6376087579) (lf 3211535)) (node (node (lf 990879889489084564) (lf 139650862661696) (lf 990879889489084564) (lf 990879889489084564)) (lf 3959791645) (lf 123710025212121) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 14564253893) (lf 1135037413930598572)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (lf 129205167038635) (lf 12544200349672429731908) (lf 69827243663455)) (node (node (lf 84023517546408279781031942) (lf 102266661453876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482899) (lf 139103053766869) (lf 3490073)) (node (node (lf 14966579355) (lf 14227767375) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 57731139018789) (lf 3178821))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 25841275035683) (lf 1695949) (lf 140203773485231)) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (lf 1062946280693858444) (lf 103367511405016791359471638) (lf 140203706269886)) (node (node (lf 48929945346057) (lf 13087719478) (lf 48929945346057) (lf 48929945346057)) (lf 11437260579666835849238) (lf 9298167940976408625308) (lf 3375401)) (node (node (lf 53330676293649) (lf 125358553464916) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117023) (lf 65428391780391) (lf 3375445))) (node (node (node (lf 11342520453) (lf 11275395112) (lf 11342520453) (lf 11342520453)) (lf 6715398561535624495238) (lf 14832771277) (lf 1007735)) (node (node (lf 46732801122309) (lf 94569274638376) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 15101272279) (lf 3252619)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 35737953443865) (lf 9371954918371161129118) (lf 3375413)) (node (node (lf 8265006124671624773784) (lf 16913317990) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 141300197744817) (lf 15638257893) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 15369609413) (lf 59930565189677)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044928033423917192) (lf 5839167571) (lf 8523833451)) (node (node (lf 7822230218758660702340) (lf 11543273516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 14967070875) (lf 3326223)) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (lf 3557138461) (lf 9445746397716005191840) (lf 3309885))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 14564237449) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 10201096216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 12544200349672429617172) (lf 69826975096895)) (node (node (lf 118209782161559) (lf 12080242740) (lf 118209782161559) (lf 118209782161559)) (lf 1532067) (lf 123709890928797) (lf 3326235)) (node (node (lf 1318945) (lf 15033172047) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 13134550210374361710628) (lf 3211591))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 1794255) (lf 7449976913)) (node (node (lf 1269907) (lf 105563585773596) (lf 1269907) (lf 1269907)) (lf 7449485359) (lf 122060287959190) (lf 17249067233)) (node (node (lf 84628054252200188107210772) (lf 117659958689846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407757334) (lf 69825498701911) (lf 3506473)) (node (node (lf 106113677910173) (lf 123159664394326) (lf 106113677910173) (lf 106113677910173)) (lf 7084410014100092207262) (lf 108203214782563847118569510) (lf 3490133))) (node (node (node (lf 6198790635083801870468) (lf 12080701492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 15906611405) (lf 1007699)) (node (node (lf 117108257235091) (lf 105564391079976) (lf 117108257235091) (lf 117108257235091)) (lf 3288719405) (lf 15101272277) (lf 3350935)) (node (node (lf 120407194837147) (lf 16912957498) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 53332690051105) (lf 3506485)) (node (lf 2885984291) (lf 140750441922736) (lf 15638257833) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 117111747289221) (lf 13429720636300764741676)) (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 58827831894059) (lf 5839151123) (lf 13946306040904549089338)) (node (node (lf 30238247673875) (lf 116559775957036) (lf 30238247673875) (lf 30238247673875)) (lf 864788446912544936) (lf 53332555816989) (lf 3391763)) (node (node (lf 4228112407) (lf 15301640259) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 6778806307) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 1044949476048404616) (lf 8523735143)) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 120960776315028) (lf 14093884496544902398014)) (node (node (lf 7896026205551422750854) (lf 123157382692916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639445) (lf 139103053717709) (lf 3178789)) (node (node (lf 18143888220177) (lf 15435874383) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405495) (lf 129757943210180) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (lf 88858040197222780681601030) (lf 1925339) (lf 7449747505)) (node (node (lf 46732801122323) (lf 13892812828) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 1777753) (lf 17249050817)) (node (node (lf 88520954912905) (lf 16912924726) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813353) (lf 105784551419033653416149022) (lf 3260715)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 9887797112474236461060) (lf 12483354682) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241161) (lf 647239) (lf 8523800663)) (node (node (lf 86321931657349) (lf 13892911144) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 1843417) (lf 3514795)) (node (node (lf 1286173) (lf 12885549120) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 53332555800657) (lf 3424567)) (node (lf 10699552938607316860963) (lf 565315) (lf 1908905) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3391851) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 12027664488512300269574) (lf 139104127590605)) (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 51132995624981) (lf 17181941980)) (node (node (lf 47832447000599) (lf 126455380754476) (lf 47832447000599) (lf 47832447000599)) (lf 864788446778294416) (lf 12839366271999406604316) (lf 3375385)) (node (node (lf 12819112095) (lf 2064451) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 1876069) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 745549) (lf 69826438324271)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 1761367) (lf 140754603065566)) (node (node (lf 31337759301653) (lf 139650057355316) (lf 31337759301653) (lf 31337759301653)) (lf 12148048020) (lf 9298167940976811344076) (lf 3211559)) (node (node (lf 53330676293661) (lf 17046683727) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 10201653272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100616656707747) (lf 6241755205) (lf 1657385143260479536)) (node (node (lf 46730922074117) (lf 125354795368476) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 53332287332377) (lf 3162371)) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772715033) (lf 140202833862871) (lf 3178801)) (node (node (lf 106113677861009) (lf 139653010145376) (lf 106113677861009) (lf 106113677861009)) (lf 35738356162593) (lf 57731273498665) (lf 3359067))) (node (node (node (lf 918820095555379332) (lf 1597575) (lf 918820095555379332) (lf 918820095555379332)) (lf 89464347826477860678582308) (lf 1695943) (lf 7986667575)) (node (node (lf 117108257235077) (lf 125355600674856) (lf 117108257235077) (lf 117108257235077)) (lf 35737416572945) (lf 1794139) (lf 3227913)) (node (node (lf 88521223348365) (lf 123158187999296) (lf 88521223348365) (lf 88521223348365)) (lf 4362559533) (lf 12986944728738600517664) (lf 3277113)) (node (lf 1368227) (lf 1614019) (lf 7449960547) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b61aa835d114d 0x27be243851d0b09 0x27c6091839f0695 0x27ce12a86390b95) (w 0x19fc08f84dd098d 0x9441ad834893eb 0x115622a801e93ef 0x1d7e38288470ebd)) (q (w 0x1daa4fcc84d0ed1 0x14b434d476b8de6 0x1b9442187ba93f7 0xf3a4fec00d088a) (w 0x1f221e7c093012a 0x1be43d149ff909a 0x280e41888089403 0x1b9c3724a058eda))) (q (q (w 0x212c38346e5801a 0x1b9e006808f0dc6 0x1dca503c8450f39 0x282e3cc8a0990a2) (w 0x200c506c851101d 0x9442d685cb141f 0x284633e85930422 0x1f3a509c4f50d0d)) (q (w 0x78c05046f78dee 0x7f413641e383a6 0x23c377870e83fb 0xd32387c7b50ddf) (w 0x211c37d47cf8cfa 0x2856047805f0e0a 0x1dba41bc8370ce5 0x21343904a178dee)))) (q (q (q (w 0x1dc637c87709433 0x1a7250dc8510f31 0x21143eb4a1d8c16 0x1dda510c855143f) (w 0x288e42a8777908a 0x216a512c53b0d41 0x153c2bf4a278df2 0x68c06581329453)) (q (w 0xc9c192801e9457 0x204c4228854945b 0x28c61b383e4945f 0x15fa519c851109d) (w 0x1df251ac51b037e 0x2114409477d8df2 0x28de51785ca9027 0x1e8e3d18a270d6d))) (q (q (w 0xf94427ca1b109d 0x289e51988289437 0x1fda51cc65f0d66 0x13d43444a3b909a) (w 0x1ff63ff87fc947b 0x179c3424a3f8f42 0x290e29d869e9483 0x1ee2522c52f096d)) (q (w 0x23c22287071096 0x1dcc428871e948f 0x20a2524c14f0ee7 0x138c3434a4b90a2) (w 0x293e5048746949b 0x29460898a490699 0x1acc529ca330fe9 0x295e2f3868294ab))))) (q (q (q (q (w 0x57a52cc4fd0d19 0x1b5c49e4a5b8202 0x13f452d4a5d9252 0x13e40f0816094b7) (w 0x13e6413875683c3 0x7a3abc5f10d19 0x201a4afc95f10ee 0x26a40504807908a)) (q (w 0x1b5c3464a5f910e 0x1a3636a868c94c3 0x263400f4a6389ee 0x1d4e4258752931b) (w 0x1a22532c9f90f35 0x188434e4a678be2 0x28ee51d87c894d3 0x1752395c84b0e55))) (q (q (w 0x164c4c14a6b8846 0x29be27e8a6694db 0x1a22538c48f0955 0x1bcc3fc4a7389fa) (w 0x10e4232841a8de7 0x17dc3444a758876 0x201253cc4fd14ef 0x29f64158a7b909a)) (q (w 0x298253fc30d0141 0x11fc21d4a6189fa 0x1bd43b64a8188fa 0xb740cf80a09507) (w 0x2a1e1df8352950b 0x20c43e64a8984c2 0xeec05048099012 0xcec50285ae9517)))) (q (q (q (w 0xffc2008438940b 0x1b02547c01f151b 0x10342464a918786 0xa22549c43b0872) (w 0x1dc419d425d84ba 0x2a5e20885ba952b 0x230454cc6d70d09 0x2a7627986889537)) (q (w 0x2a4c53a4a9f8bee 0x2a8621184d09527 0x10e421d840f0919 0x13ec3464aa39502) (w 0x2a9e31085b8954b 0x1b5c3434aa98472 0x219c4798a2c9557 0xcc4197801e955b))) (q (q (w 0x2ac61c48920955f 0x1a0a532ca6507c9 0x285c2554ab38d92 0x203e525880e956b) (w 0x292e14881f90525 0x2ade1e283c70141 0x22b454dc5f71535 0xe241be890a9573)) (q (w 0x2af627b86889577 0x22c45164abf8bee 0x17dc52c4a2d90be 0x2b0e2a786b69583) (w 0x198a1dcc3b91515 0x14ec25b4a8b8c6e 0x1b0a563c0fb158b 0x2b2e3658ac98abe)))))) (q (q (q (q (q (w 0x2b361e583cd0141 0x1a7a567c37f12dd 0x2abc4554ad18d92 0x217c45888a706fa) (w 0x1ee42224aaf945a 0x29e40108aae8f73 0x17dc54c4aaf80aa 0x2b5621184d495a7)) (q (w 0x197256bc6cd0d39 0x10442db4ad98c6e 0x2b76172829095b7 0x15453c8aaf1571) (w 0x2ae630586a0955f 0xe2c46281810cca 0x16bc40286f11056 0x17c448088ff0b26))) (q (q (w 0x58434485db0bd6 0x23ba378c4fd02be 0x1bc627e86f11556 0x240c3788aad11d1) (w 0x9401380530042 0x228c08980a9014e 0x15602b8055155e 0x1bc633c83ab0695)) (q (w 0xa423e5c8450f95 0x1ae2402c2e705be 0x172a35cc6bb0cce 0x131235dc5930cea) (w 0x143c2b34aad891e 0x2941f24aaf834e 0x24c0f54adf814e 0xe844fb41e783ce)))) (q (q (q (w 0x17bc21241eb8cf2 0xc14244866493ef 0x2b8e42586e295c3 0x2b9631b854f0d71) (w 0x2b9e37087b70889 0x2ba605d82df0141 0x16ea575c0ff0971 0x211c38c4aed846a)) (q (w 0x3a600680e90dbe 0x1c660d080bb0141 0x2bbe2f98235051d 0x1e4e38588270f25) (w 0x1c1437087c50915 0x21443e9448b811e 0x1edc42387008dc3 0x121c244844500ee))) (q (q (w 0x177c128827e80ef 0x114023834c8f6f 0x19f412883488f8b 0x108c2f485d48fa7) (w 0x2bce15382c495e3 0x2bd6317841d0bb1 0x16ea57bca070e45 0x1ffc3934af9882a)) (q (w 0x9341d383488e4f 0x2bf603e82c695f7 0x1ba622286e90f79 0x12aa107c20f0509) (w 0x1b5c35147bd81c2 0x2bfe27d86868d47 0x1d5a580c5f10b71 0x13b43434b0389ee))))) (q (q (q (q (w 0x2c1e36a8afe960b 0x1a1a584c4fd0d0d 0x2c364eb8b0b89d2 0x2c3e2d786710955) (w 0x2c462c986130b59 0x53a589c4ed0d11 0x53a58ac4df038a 0x4bc2684b178ade)) (q (w 0x2c6e53d87489633 0x1c923e4ca190f91 0x55458ec74d1062 0x1eee3dd8444963f) (w 0x1d2a590c41d0ba9 0x281e14283e5140e 0x1612591c6d513bd 0x21143a54a3f947e))) (q (q (w 0x2c9636a86868e97 0x57a37ac6f50e99 0x13dc3434b27825e 0x2cae1bf89229653) (w 0x1a0a03ec07d0589 0x164c2e44b2d8bd6 0x2cc627984b4965f 0x261a383c707011d)) (q (w 0x13c43434b3386c6 0x1be637c8728966b 0x1a1a391c8450e45 0x1612394c4f10db6) (w 0x1d7c0474b378376 0xc2c050475f860e 0x17cc2dd4b398626 0x2cf633f834a9677)))) (q (q (q (w 0x9141414b3f823e 0x2d0e27386869683 0x13a42674b458db6 0x1d36541874c968f) (w 0xcea541c6e10e8d 0x85419d47698ed2 0x46c08b86e69693 0x2d3633784a89697)) (q (w 0x10ec2eb80531681 0x16642cd89fc9683 0x2d3e31889fc8b37 0x13f42fb806d0871) (w 0x2d4e3fc858496a3 0x177c3db8b1b0b59 0x28643b44b1b8b26 0x178c142476982aa))) (q (q (w 0x1b743434a19842a 0x11163df844496ab 0x25623dfc30f07dd 0x25625abc9d70cfe) (w 0x1f5a5acc9e90cfa 0x13142bf86f38de6 0x1bfa3ebc11f0376 0x1b414846ff9086)) (q (w 0x38407281c896b7 0x2d7e165834896bb 0x323d5c8430f55 0xa4236fc8470dbe) (w 0xa8c15f4b6180d6 0x8d42dc4b638442 0xaae30382aa96cb 0x44c303c549099d))))))) (q (q (q (q (q (q (w 0x21de43b80a096cf 0x150a5b4c113099d 0x131a2a1c5470896 0x19ac2544547891e) (w 0x2db6097816096d7 0x23fa5b7c31514fd 0x10ca5b8c219041a 0xefc0504b738806)) (q (w 0xec0884b758782 0x2dde20e8b728223 0x2de6241847f0bad 0x133a5bdc48f0951) (w 0x12842d74b7d8256 0x8b416244a18ce2 0x1d3413f4b7f80f6 0x108c266474d8676))) (q (q (w 0x106e1ff841a9703 0x25a44b8854f12cd 0x2e1610a891c9707 0x1c2a5c3c4670919) (w 0x1e4c047470b904e 0x944578891e8f27 0x14c0ad4b89848a 0x2e3657387a69717)) (q (w 0xf525c7c42309a5 0x16fa5c8c0950126 0x211c3984b93845e 0x72604781c90e0a) (w 0x1b023b2c8270ec9 0x85445e4b958c06 0x180c35f4b979146 0x21de4b188769733)))) (q (q (q (w 0x13325cdc50b0d85 0x35c3734b9d8a92 0x20de4288836973f 0x1e02542c0bb1509) (w 0x1e943c3478190a2 0x2e8615682be8f0f 0xed2371c6e30019 0x2b8c38d47938f26)) (q (w 0x1c2c0474ae3801a 0x123c08f84c48e17 0x2e9621185d09747 0x1b4e369855f0b1d) (w 0x18dc5d3c5930b95 0x28ae0268a2a9753 0xaaa557c481155d 0x13c13542ab85c6))) (q (q (w 0xb8e200842484d7 0x1932212c4810ac9 0x12042b345658906 0x9b6027826c8acf) (w 0x192a133c04f04cd 0x13c134464b8906 0x7f617081fc84d3 0x4da099c04d0265)) (q (w 0x13409a4137809a 0x123623e848c826b 0x1c62037c04b00dd 0x120c574464d8902) (w 0x2ba61e486c68e33 0x4925c3c47d170d 0x1140934125808a 0x107e024841e824f))))) (q (q (q (q (w 0x172210c0490841 0x10c02f405d8086 0x10261fb840880bf 0x155a2acc4790ab1) (w 0x11e42ad455788f2 0x190e23d86428ab7 0x962205c3f70815 0x11c12b4259808e)) (q (w 0x96e023825a84af 0x2bca4fbc40113ed 0x13a45504af38c3a 0x27ce33e89f29757) (w 0x28525d1c4db1745 0x177c5084a158086 0x29d65468a749423 0x27c22cdc3fd0b35))) (q (q (w 0x11d403b49f18cfe 0x2d2e0228b4a80ef 0x32546ca8d1525 0x1bac00646ed8dda) (w 0x1bae384808e801b 0x23a382c705011d 0x1c4c057408f8e1a 0x2be38880ae8e13)) (q (w 0x30a386c7170185 0x1cd40fb40c38e2a 0x7de39981f68e23 0x118a16cc75d05b1) (w 0x1f0423147138f86 0x1c563f0850888c7 0x1802284c7df0a11 0x20843004717903e)))) (q (q (q (w 0x180640e86008e67 0x19ca39ac8390ce5 0x2104339475d9076 0x1f0e41f86728f83) (w 0x1a5a339c83d0ce5 0x214406146979092 0x7de42881f68187 0x1802284c8510a11)) (q (w 0x20c440a460190a2 0x1f86418882e8fbf 0xb62057c831015d 0x20c438942d99062) (w 0x1cce41887328e27 0x1c223edc7ff0fb5 0x1ffc38a47098ffe 0x1e0e42687828e2b))) (q (q (w 0x1c42386c84d0e19 0x213438b4711909a 0x1cd642687348e2f 0x1d6a3aec8450eb9) (w 0x1e943a8475b8f4a 0x1e9642387ac8ea3 0x1cf23d6c8470fd1 0x211c382473d908e)) (q (w 0x1e2642587888e0b 0x1b8a3d4c84b0f51 0x212c3dc46e39096 0x1a5e42586968f73) (w 0x1c723d8c8430f61 0x210c39c471d9086 0x1d0642187408e73 0x1c0a3f4c8431035)))))) (q (q (q (q (q (w 0x1fc43d94703904e 0x363f8800c8f67 0x1cba047c7f1011d 0x1e5c3a2472f8f2e) (w 0x1e463cb87908e8b 0x1bb23cac7970f29 0xffc00f46ed8f2e 0x1126224801e87ff)) (q (w 0x7a1fac3f5003d 0x114c00f44018802 0x1e5e488801e88a7 0x7a3f8c8f3003d) (w 0x266400f47ff934a 0x206e469801e902b 0x7a40ec99d003d 0x24b400f481f9322))) (q (q (w 0x209e4ba801e9043 0x7a417c947003d 0x268400f48319162 0x7e4ca801e9073) (w 0x116200dc01b08b1 0x7422c40138026 0x116643f8458803b 0x108220fc3f9083d)) (q (w 0x11dc20f442187f2 0x108623b8420883f 0x7f2171c47f05c5 0x21f41fa41fd809e) (w 0x1006028840087eb 0x27da22cc88308b1 0x21ac3cb483b88fe 0x1fc643387f08f2f)))) (q (q (q (w 0x20523ffc89f0ffd 0x218c40d48159126 0x207644b881c9037 0x263240fc88b103d) (w 0x21bc410483d910e 0x209e43d88269043 0x20c2417c873105d 0x226c41c483190be)) (q (w 0x7e447801e9073 0x2a3241fc67f1745 0x6c41348419546 0x4c4bc82a3054e) (w 0x1fa421c979054e 0x6c41e48458072 0xa8c1538013108f 0xcc422942a39352))) (q (q (w 0x231410a88de9093 0x212619788489097 0xfb2426c9f90ee9 0x22343734851861e) (w 0x82c431c993135e 0x32c09b486b93b2 0x23c4373487d8346 0x19e41a4487f91ea)) (q (w 0x221e0898baa9107 0xc62458c4e91385 0xb741ea88d38126 0x244636b869e91e7) (w 0x24b61c0838d1215 0x24b4463837f1199 0xd6c1ae88a2925b 0x25d62f588e0928f))))) (q (q (q (q (w 0x131a4c6c74b1059 0x2c6a4c8c77b0fb6 0x184c50849958422 0x26765d589829333) (w 0x25fa4d0c2491695 0x27724d2c6d70daa 0x27de4d289850db6 0x24444b74a8d8d0e)) (q (w 0x24444714a9392b6 0x2a8e5498387119e 0x2a8a4d0c24d1341 0xe044854ba3925a) (w 0x24444864bad918e 0x2e8e5d18921175a 0x211a5d6c4e911f5 0xe0446c4847803a))) (q (q (w 0x26844414baf92ca 0x2ec64c989af13be 0xfdc4d08b6b0691 0x146c2c284af08ea) (w 0x53c02c805b1762 0x2a825b5c0db02aa 0x2ece0a78bb18226 0x2ed600e801b1035)) (q (w 0x1bc446d888711c1 0x1e645048b3f0fa6 0x23940e2830107ca 0x1a7c36a86c911ba) (w 0x251c1cc838111c6 0x7400d895e976f 0x2eee21184349773 0x100c02984851706)))) (q (q (q (w 0x5542c2857f12da 0x1c8c3fe81eb095e 0x1e743d08a0913fe 0xc041f287990f36) (w 0x25c426f851b0742 0x1a7c36a86c912d2 0x23344b780db0372 0x22825dbc947176e)) (q (w 0x2efe4558bbd8702 0x236a5dbcbaf176e 0x1e645048b3f09d2 0x23740e2830107ca) (w 0xe6434f86d50702 0x2f0e2748b829783 0xf943d087fd0afe 0x25c428d83a10602))) (q (q (w 0x1a7c36a86c912d2 0x135c5e088cd0372 0x2f1627489d49783 0x2f04471838112dd) (w 0x251c5db8bbf175e 0x1bc44d08348975f 0x2ede1d5867906be 0x7145e0c30107c9)) (q (w 0x2f261bf891b178f 0xdfc48c8bab123d 0x1f4c59f86f10226 0x2abc2694bcb8732) (w 0x2ecc06881871456 0x27a40e284df0846 0x2f2c4e689d713be 0x28243918b3f0fa6)))))))) (q (q (q (q (q (q (q (w 0xe645e487990f3a 0x221c4b34bcd8682 0x7ac4b68b3f0696 0x2f3e1f287991412) (w 0xbd40e286790742 0x2f46485896912e2 0x2f425e9c37f120d 0x1a1c36a86c9179a)) (q (w 0xdfc4554bcd928e 0x1e5a5e6cbcd114a 0x275a5e8c01b003a 0x2cfc5e58bd589d2) (w 0x1b245e487991412 0x251c1cc869f0daa 0xdfc4524bc9979a 0x19e45e74bc99792))) (q (q (w 0x1b244b48971038a 0x2f2e17a869f0daa 0x2f2c1d08ad112e1 0x251c5e4890b1156) (w 0x133c4e74ba39746 0x121c5234bc98daa 0x178c3328ae11797 0x18cc267898f13a2)) (q (w 0x11ec30586210602 0x2f5e2f585d2979b 0x2f242a68bcd0d41 0x1f8435a86b70a92) (w 0x2f263cc879f1466 0x273c5e6cbab13b5 0x44c3e98b3f17b3 0x2f245e383990de2)))) (q (q (q (w 0x1f14089811b049a 0x19e434986f10692 0x2f261cc8b3f0daa 0x121421185eb1681) (w 0x178c32f86650c5e 0x1e7c4f2874b0fc2 0xf9430586210f3a 0x27a40e283010d42)) (q (w 0x1f4c5e489d713be 0x1b2436a8399167e 0x2f6e5e389c49793 0x5242f1840b095d) (w 0x7bc13e827f0296 0xdcc14e80030492 0xe21f85010a0e 0x123c08f8421098d))) (q (q (w 0x1ed4001855709b6 0x1bbc3d387590fde 0x704382808f0e16 0x18dc31983e50362) (w 0xe6444683010c76 0x2f1c23d86930cf2 0x19e434986b50d6e 0x2f1c4ef40038732)) (q (w 0x1e6442a8bdb0006 0x1e0c4ff86f50fb6 0x1de43bd8a090eee 0x1bc2001c3990eea) (w 0xc5e4443f8226 0xe36486d5055e 0x24dc1928327003d 0x13a42e989d28a0f))))) (q (q (q (q (w 0x1e6451986b50c5e 0x19e43498349048a 0xf9459f87d317aa 0x141c0e283990602) (w 0xc041f287991412 0xc3408507038a 0xe36486d50732 0x1c8c5db805b02a9)) (q (w 0xf943cc879d1412 0x24fc0e284df0602 0x24ac4978933126e 0x1ec0c680d10206) (w 0x1b5436480030042 0xe1cc89470d3e 0x20c2283c4210985 0x40c0c64557864e))) (q (q (w 0x229c5168bc780f6 0xc045e740038006 0x25c40e286790742 0x1a7c36a86c912d2) (w 0x2ebc0018a2d9156 0x20e2001c9471746 0x61c0678ba3864a 0x2ebe0788ba2819f)) (q (w 0x238a5e3cbc7019e 0x2f1e5e38bc98702 0x17ac5e7c4e90d05 0x27545edc9e717ab) (w 0x2f7e59f87d317bb 0x24f45e3837f1241 0x28b2001c00312de 0x1a2a516c94706fa)))) (q (q (q (w 0xdf44b74bc789ce 0x22b2001c003145a 0x288c35a4a2d9222 0x19e4126863b0692) (w 0xe543c4870697c3 0x2f8e28c8584872b 0x1bc44be88871305 0x17425f2cb3f0fa6)) (q (w 0x260c5f3c4230bd6 0x18bc31b8be992fa 0x215435b86b50a9e 0x19e43498be50eee) (w 0x1b5c4d286c9130e 0x4c4134be586be 0x25f25f5c01d0036 0x2f9434f4bed9616))) (q (q (w 0x6c009882097cb 0x1b244c34bef803a 0x2fce34f8bf18dae 0x12a25f2cbe50756) (w 0xe0c4864bf58926 0x2f460098bd097ef 0x15a41af81bb16d5 0x139c3694b6b89be)) (q (w 0x2fe627489ce8da7 0x30e24981170185 0x28b25fdc0590501 0x2d2a516c00317ca) (w 0xd7c0aa814f00b6 0x154c2448a4697cb 0x153442a86b50c66 0x27bc2bf85850eee)))))) (q (q (q (q (q (w 0x1c7c3e387f516d6 0xd7c5f084df0cf2 0x5525b5c51b0376 0x291a5fec05b0386) (w 0xdca5ffc54d0aa6 0x1d64396829d02d2 0xcea14ec08f0e16 0x4c5dc4c01909a)) (q (w 0xc5168a929773 0x1adc2a98394945b 0x1c9c5b5885517fa 0x19e43bd8a090eee) (w 0xeac3498be109be 0x221c4f3439586be 0x2cfc3e986f113aa 0x267c44c83951527))) (q (q (w 0x27ac1d5835f1376 0x261436d89dd0da2 0x301627486889807 0x185424386650bb6) (w 0x153c31989d517fe 0x21545fe86b70d6a 0x1dec3bb87e10e4e 0x26ec4cf88990ef2)) (q (w 0x19e46018a9305f2 0x2f8436d89dd09be 0x1b444f583ab0d26 0x63230ac98506be) (w 0x238c0678c03806e 0x33e06880db067e 0x2fd230aca5d0c2a 0x18cc5f2829d0ade)))) (q (q (q (w 0x81410985530a9a 0xcec5fe86b70d6a 0x27fc3938b6b10aa 0x28243bb89f90f06) (w 0x137c33c87750ef6 0xd7c1d5869317c2 0xd7c5494b6b81c2 0xe0c5b54a938756)) (q (w 0x26ec4cf88991526 0x277430a8a9393d6 0x18564c286d10db6 0xe5459f8bc50d0d) (w 0xd7c4dd899f1132 0xfc21cac3ab0d4a 0xe5415783f311e6 0x25bc35289850682))) (q (q (w 0x2eba1cacb2913ba 0x2484551818d0206 0xfc455b83130166 0x27ac44d89bd07e6) (w 0x261449e80cf072a 0x85452b89e2819f 0x1dc43e9833b13ce 0x152435b885b0efa)) (q (w 0x19e41af84f70b1e 0x27721cac3ab0d26 0x38435283951526 0x163e2748756872b) (w 0x23ce41f8b170951 0x163c4ea848f023e 0x1f6c19d821513c6 0x1dec4fc89ff0e4e))))) (q (q (q (q (w 0x137c070835f0eea 0x2a4c1af8bde9527 0x2c5e2c985cc9547 0x279c33e8b6b84a2) (w 0x1d5c4f185e317aa 0x1bac3d8841f09d2 0x1dbc506872717fa 0x26ec44c833b0ece)) (q (w 0x12fc26f80e106be 0x8542c789e2975f 0x1bdc4794baf975e 0x1d9c3b786e10e4e) (w 0x23ce08f848f09be 0x179c2dd84270ba9 0x80410a89e314ae 0x9444f388f30676))) (q (q (w 0x19fc08f834d048a 0xea41d38baf13aa 0x3841af8a931546 0x2c5a549c8c11396) (w 0x2a8e33e82510bbe 0x1082549ca9312dd 0x16c58bc6eb0f62 0x5441d483a704a2)) (q (w 0x1c9c59f834d098e 0x1d9c3b78a090dc2 0xe9e08f867f06be 0x72c2ac87ad0e61) (w 0x20fc280805b032a 0x1f6c2548151029e 0x1dd43bd89ff0e4e 0x47c24784db06be)))) (q (q (q (w 0x279c27b8a568397 0x278c0e5834d04a2 0xe9c19d8385042a 0x19fc26d848f023e) (w 0x2a4c4ee86d313aa 0x33c070839513d6 0x23044b7835f0c2a 0x272c44c89bb130a)) (q (w 0x1ad2001c003145a 0x1a22067c6750c6e 0xe5627481cb8bd6 0x1ee21d3c6771585) (w 0xe5445f45598c66 0x1b4e19088a88c2b 0x22a43d6c321114d 0x1b5c1be88ac945b))) (q (q (w 0x145428c84449527 0x2ebe51084c29587 0x17c43424bdf8d66 0x28b4549869e980f) (w 0x7e42dc4a2d9156 0xb9c2b282670c06 0x2a4e2118af10ba2 0x199431784851681)) (q (w 0xb9c2b24b418cbe 0x2d02604c5d10baa 0x2a4c4a985e31572 0x17ac36484e90846) (w 0x2d041d3894e9683 0x1d2c3f080cf12aa 0x1e643ce879f1466 0x714349839b07ca))))))) (q (q (q (q (q (q (w 0x1b2436a895112b2 0x24da5a0c3670602 0xf940e28c0b8642 0x213c606c3670daa) (w 0x18dc349839b0d6a 0x1b2449f893b0cea 0x17c4602484f8602 0x304634980ce981f)) (q (w 0x213e1ca8321109d 0x19dc2a787a31819 0x24fc49a86930736 0xc8436486d5126e) (w 0x16e23d1c301109e 0x1a4c1d3484f8bce 0x28b43d18b40981b 0x36c28d84a88f47))) (q (q (w 0x1ff44194b4189be 0x4c42b384cc9827 0x305653e865e8263 0x1e8c4a1832114b9) (w 0x1c7a3d1c6d70006 0x2c542628c178dc2 0x2d0260cc48f09be 0x1ff42bf4c1b93fe)) (q (w 0x307e1908926983b 0xc3d18c219282 0x4c00d882e8f47 0x2422611c94b003a) (w 0x6e446e4c2586fe 0x180c3254c27838a 0x30ae10885ac9853 0xe9a5f7c93117dd)))) (q (q (q (w 0x1992616c6930736 0x18645f74c2f8c22 0x1e8c34f4c318c3e 0x164c2ef85ac8f47) (w 0x30d631086a09867 0x2c7e1b28b1f1431 0x10f44b684851515 0x2c3c08984031756)) (q (w 0x1bdc50187e1162a 0xcec3b7876d0e4e 0x85427485e306ca 0x71426f8b1f00a6) (w 0x1baa61bc0e10602 0x25aa61cc3a3074a 0x2aec61b8c3b986a 0x30f63ef876c986f))) (q (q (w 0x1ec420f833b0b92 0x31064fc833a987f 0x30e4621c3e50f36 0x164c31b8675187e) (w 0x2c7c02d85eb12da 0x176c2f8896b042a 0x3841b284bf186e 0x7144b088750602)) (q (w 0x1b842834c3789be 0xcec3a687670496 0x1ae2283c7b10dca 0x18ec622c7991466) (w 0x141c61c86eb07ca 0x178c58f805900b6 0x7141808365042a 0x46408e8c3b0cee))))) (q (q (q (q (w 0x259c33b8c19091e 0x137c55d8c371706 0x25744b0896912e2 0x3841b2837d10ea) (w 0x260a283c6c90daa 0x30d45fb4b1f872a 0x174261bc6d717ef 0x311e20e8c3b8c5e)) (q (w 0x108c2428a8b1305 0x2a2e2748439087a 0xebc2ca8515148d 0x303441b84a9075a) (w 0x2a2c4be848f0cee 0x2c3c0298403080a 0x280c3f08bfd1432 0x28cc39386f70dea))) (q (q (w 0xcec3b3876f0eda 0x30dc4c082150bc6 0x25cc43c80e106ca 0x269426f86d712ee) (w 0x2ffa545cbf10d26 0x30de2d686b30c1a 0x164c31b8675049e 0x2c3c20285eb1306)) (q (w 0x1c9c37b8a0317fa 0x1d9c3b7876d1466 0x260410a833b0e9a 0xd9454585db0be2) (w 0x25dc4b9887901c2 0x1a4c4d284df0dae 0x19d461f4a8b97e2 0x1b9a61fc5930c6e)))) (q (q (q (w 0x20dc1d781190b2e 0x19dc2a78c0d098a 0x101c602897d091e 0x28cc37b8a03161e) (w 0x1d9c3b7876d0dc2 0x260410a85e30676 0x21e40708365186a 0x269426f897712e6)) (q (w 0xc0c1788bf10d26 0x1b5c54582f9121a 0x4c609884d09893 0x164c31b8675186d) (w 0x2c3c20285eb1306 0x1db451986f71406 0x85419d87670ede 0x31242ed85f11302))) (q (q (w 0x1a4c54582f10606 0x25cc4bb895b09be 0x141c4d28bf110f2 0x1a7c36b80e106ca) (w 0x11402181508a0f 0x2e161068b849517 0x2d025dac0131769 0x182c34d4c37891e)) (q (w 0x17ac4c14c498b5a 0x2fae4bc8bea9897 0x24244a98b1112a9 0x276c61b89d29623) (w 0x141e2838a2c986f 0xfcc1f883c11671 0x313654a880c945b 0x141e00185070f45)))))) (q (q (q (q (q (w 0x270c3d1c3951391 0x2e365c68408989f 0x25ea628c3951385 0x211a629c6d706fa) (w 0x314c34f48478026 0x25944a683211266 0x1a82283c0030a0e 0x289c32f4c538c32)) (q (w 0x9fc12285d298ab 0x178431b8a3898af 0x31661d786b69473 0x316e319860d0cbd) (w 0x317633185750d71 0x317e24885150951 0x318630685950b59 0x160c631c6570d71))) (q (q (w 0x18dc33a86b298cb 0x18ec3a0825a98cf 0x10143dd85930b2e 0x2c3c63085ad0cbe) (w 0x1bdc50187e118be 0xcec3a6876f0eda 0x291a634c2150bc6 0xebc1d685190bfe)) (q (w 0x153c25487c10d66 0x1a4c2478677181a 0x303c4ea45ff98be 0x1bdc5fe87c18bfe) (w 0x1dbc3b88a330e4e 0x26ec4cf88990ece 0x31ae26f80e106ca 0x31c0b78013021d)))) (q (q (q (w 0xaf459c818d0312 0x31c008810e82df 0x6340c48c6d855a 0xefc5ba8079057e) (w 0x188c30d816f07da 0xe14490820111c6 0x278c63583830676 0x26ec4cf860b18d2)) (q (w 0x3841b2889b137a 0x137c4ab896f127a 0x279a0b7c9cb1182 0x275461f84e90396) (w 0x2ff462f85ff0f76 0x1dc451987270dee 0x184430687670ede 0x8542f18c690676))) (q (q (w 0xd944dd899f1132 0x1b6c4ee84df01c2 0xcec1008b0098d3 0x5bc63489e318d6) (w 0x23044e580e106ca 0x1b6c4ee896f127a 0x279c0d98bb282df 0x11142748c3f0dde)) (q (w 0x31844ea84050f76 0x280c2ff8c5f161e 0x1dc451987270dee 0xcec3b3876f0eda) (w 0x267c44c82150bc6 0x137c07083651376 0x1bdc3e045ff93ba 0x1d9c3b787711466))))) (q (q (q (q (w 0x3844dd899f1132 0x186c63647c189be 0xb1c15f818d0312 0x238c1df8b7500f2) (w 0xcec1c2820107da 0x24842ff89e30f82 0xbb417c82f10606 0x26f436d89dd02de)) (q (w 0x3841b289571136 0x25bc49e88c11396 0x17fe1be898482df 0x5be49e896f02de) (w 0x5bc4f586d10bfd 0x24820b7c93d12de 0x226c4de8383145a 0x2ece27b8b2c8f83))) (q (q (w 0x24f40b787c10bfd 0x27520b7c95712de 0x30fe4f387c1872a 0x279c634c4f70395) (w 0x31b639a885298d7 0x123c637c54f0d66 0x304e609866298e3 0x5ba639c5f113c5)) (q (w 0xc28389570642 0x1a4c31b8bde8007 0xe6c608416f8cf6 0x7400d87f08a0f) (w 0x18443dd4c758026 0x47c2a78c1898ef 0x8dc19f4c198cf2 0x1fc463dc10318f3)))) (q (q (q (w 0x31f64738325064e 0x2c5263fc8c506fe 0x174a640c6f10ee6 0xe0463f4c838c5e) (w 0x1b5c477837d11d2 0x31d263fc8ed0d3e 0xdfc4734c7591ee 0xc63f8902990b)) (q (w 0x16cc20287b88007 0x101c3714c7f98c2 0xeb431d86b4990f 0x121c2ac4c898d26) (w 0x31622acc6650cbe 0x1c2262cc6930aa6 0x1c2602d83030912 0x322e1fd83fd106d))) (q (q (w 0x12a4255845f0815 0x1c1c3d386e30926 0x2b8c0934c8d8e0a 0x1422571c48f0926) (w 0x142624885150a9a 0x12a2384c1c30e11 0x2792280c4910a02 0x552647c923186a)) (q (w 0x17a45494c918e4e 0xfec1fb84aa9527 0x32561cb80ce9927 0x325e37487e50a3d) (w 0x117e254845f0955 0x326624385190af9 0x326e23a84790b05 0x197a3c7c00d0f1d))))))))) (q (q (q (q (q (q (q (q (w 0xb4c16b827f0b52 0x116c2574c9d85e2 0x11ec3314c9f88ba 0x10c0a94ca188ea) (w 0x14542bf4ca3808a 0x3c40818830994b 0x12a422f8c96994f 0x12243834c978a02)) (q (w 0x16b22acc6650ab2 0xec43834ca9840e 0xc044864cab8766 0xe5c3604cad85f2) (w 0x16c0db8154995f 0x211e4d488469963 0x20e2659c5490d6d 0x26f400e80130036))) (q (q (w 0x199416a848a996b 0x354255448b8cbe 0x16a422286ed0926 0x1ee265bc6110c1a) (w 0x31fe6308c7f0c22 0x197a1d4c3a90695 0x7b414146358c6a 0x1ec0204cb9850a)) (q (w 0x16410b82849977 0x32fe1268348997b 0x26861a489a10695 0x80e101824904fd) (w 0x80c3728059041d 0x18c631885c8841f 0x33065458c93148d 0x1972654c5971951)))) (q (q (q (w 0x129a661c47508f6 0x20ba662c3fb07ee 0x7d41b94cc7864e 0x40c00f41f5906e) (w 0x1ad2664c8dd01e2 0x85c5874ccb8756 0x2c3e53d89ff080e 0x1ec45238555083d)) (q (w 0x165c37245558f76 0xbc431a4ccd8f76 0xea608d83a88c6b 0x1cd2321c6430cc5) (w 0x165c39a4ccf8926 0x40c078883c99a3 0x6440cc857e99a7 0xfcc1898ab68323))) (q (q (w 0x1654615419987e2 0x335e24984aa99ab 0x336647080f11039 0xeac3e98a231821) (w 0x33762f5893a99b7 0x1a1266fcb7507e1 0x288c59f4ce18da2 0x2dea671c3ab181a)) (q (w 0xd9c4a14ce589b6 0x1b3c5814ce786be 0x29c626d8a7099d3 0x33ae4658103105d) (w 0x3366470810319b1 0x274a676c3270f2d 0x1e5a677c9db168a 0xc9c1928239047a))))) (q (q (q (q (w 0x29542be4239867e 0x33c6513866294ab 0x1dea679c6db1605 0x17c455e4cf58fb6) (w 0x1744173826699ef 0xd7c6714cf98baa 0x130c62386b299f7 0x33f633b86e11466)) (q (w 0x33fe33b854f0d65 0x1fe2680c32712bd 0x32bc1a44d038e46 0x19f412885cb0c5e) (w 0x191c3604caf86be 0x1acc513865c9a0b 0xbe43098b1a944f 0x4643734d078422))) (q (q (w 0xcb41ff4d09823a 0x183c66a4d0b8656 0x335606681368c1f 0x2f12686c7df0ef1) (w 0x17dc4814d0f99ca 0x2f12689c35f1a23 0x1be40dd814f023e 0x24f25e2c4df0fa2)) (q (w 0x345e1b28d158642 0x1f443b88b491a29 0x345c2f889e31a1e 0x146c06d85f71206) (w 0x2f146874d1593ba 0x34441af851b01b6 0x2f164ee8d1512ae 0x46c687c70f083d)))) (q (q (q (w 0x17340a78cb1023e 0x1f4450686f913e6 0x32c6128867d0f8e 0x15242e68c1d102d) (w 0x164c26884cf083a 0x275452882510cfa 0x19f41288cb119ca 0x240c2f589e70b26)) (q (w 0x176c4dd88990bee 0x146c5e28d1309be 0x31cc06d89dd0376 0x53c5b3857e94a3) (w 0x2d3a60ec7270ffa 0x2d3e2e685c90496 0x1ebc371820718fd 0x101c2028b4f083e))) (q (q (w 0x18344fe4b4f8b26 0x16ac10b82070c22 0x205c4058b4f0b5e 0x124c24789d5183a) (w 0x267c44c866b0922 0x2d3e2c984df1376 0x16ac139864f0b95 0xb8a327c5930b5e)) (q (w 0x193c2018435099e 0x2752327c48500a6 0x226c327867b099e 0x1f3450187c7141a) (w 0x53c089858502aa 0x15fc2a487d10df2 0x2d3c5a087cb0ff2 0x6ec26f851b01b6)))))) (q (q (q (q (q (w 0x17c44f185eb13ce 0x34442ed89dd178a 0x17241278d0e8c9f 0x345c4814b4f8b96) (w 0x193c52889570bee 0x294610a8a048c9f 0x2f1620f87b10f75 0xcea639cb290c9d)) (q (w 0x29443388d0f956a 0x255a528c365042a 0x1f7c3cf4d138642 0x345e1f285cb1a2b) (w 0x345a68acd1507c9 0x345e33a82510742 0x344a68cc4030869 0xc042c986371a2e))) (q (q (w 0x24f20dcc3670372 0x278c0dc8d1b8716 0x27ac2f585f113ce 0x31cc36d86cf130a) (w 0xd2a0dcc64f0bb6 0x6e4688464f8742 0x31ce67a883e8373 0xcbc41c4cf5967e)) (q (w 0x9c6874d118662 0x86c19d4d0f804a 0xcec01687bc9a3b 0x55439089f913fe) (w 0x107a68fc0dd1a1e 0xb9c3604d218f5e 0x138c2664d2385ca 0x349e50483489a4b)))) (q (q (q (w 0x34a6190837d1279 0xcfa695c7e10f3d 0x14dc5dc4d2d8466 0x34c620884b89a5f) (w 0x2ee2699c4f30971 0x34d64b186190c3e 0x34de113823b08a9 0x1a1a69cc6c90d0d)) (q (w 0x2c740a94d3b89e6 0x1b243604b1d850a 0x34fe2f8896a9a7b 0x345a6a0c6c90d09) (w 0x345e2f083010c6e 0x350e3e98a0b07c9 0x53a598c4111661 0x149c6974d458376))) (q (q (w 0x34342e54d2f92c6 0x94431b8d47869a 0x305c0a74d498bc2 0x18746974d4b898a) (w 0x197a697c69d0d3e 0xec2df4d4d9a56 0x1b545944d4f8832 0x354e41b87669aa3)) (q (w 0x25b2528c0e114a1 0x20242534d558bd6 0xbd44ca48098b56 0x355e174864a932b) (w 0x1a2a6acc6c30d7e 0x1b545094d5b89e2 0x357e3ed876e9abb 0x2d226b0c52b1771))))) (q (q (q (q (w 0x1f526b1c0e111e6 0x123c25484c313fe 0x13d44554d658a36 0x5426b4c9651acf) (w 0xe426b5c34d0ee6 0x19442d6478f8f1e 0x35be36b8b0a9adb 0x1a7c2958d350d39)) (q (w 0x35ce0708c1e9ae3 0x35d60ed831507e5 0x2dd40e78a7f07dd 0x23b253fcd7519be) (w 0x19bc67f4cdf8bee 0x35e631786be9aef 0x2aaa6bdc3c50c95 0xc844a04d7d89fa))) (q (q (w 0x18942858bb89aff 0x25c456b86bf0c3a 0x1a7c4b1862f0c6e 0xd7c683890b1a8e) (w 0xc844a08251023e 0x259c33d88ab0bb6 0x35f42f5896d0b26 0x25ac54c86d71ade)) (q (w 0x360654a87d09a8f 0x360e6be88ab01c2 0x33946c2c5130d3d 0x8540708d831b0f) (w 0x25ac6a3892706ca 0x22ac6b789670dae 0x2a642f889651afa 0x17226a3ca9919be)))) (q (q (q (w 0x13cc555480f901e 0x28c26a3cd471b07 0x2c244554a31838a 0x16b410a8c1e9b13) (w 0x20ac6c5ca7b183f 0x28c46c5879a9b1b 0x18dc4b886c1072e 0x164c6c6865f0c5e)) (q (w 0x17c42f5896b12da 0x256c1808d5112d2 0x28743428d891a8e 0x362e2748c1c9b13) (w 0x1a126c7c9ff0951 0x27d26c4cd890bb6 0x123c455827f1506 0x259c27e841d048a))) (q (q (w 0x2f5434185d10ba6 0x844683896d0bd6 0x25a4301861d1216 0x25041ad83011aa2) (w 0x178c6a3895b1b12 0x2a0e237869e93eb 0x1a744b589f50c52 0x1a7c3128d609b23)) (q (w 0x25ac4fa8d9112c6 0x24b44fac69d1ae2 0x2c526b0cd4712b6 0x47c06d8b410f92) (w 0x259c2478a591156 0x25c26b8c35b179e 0x25b42c98d171ab2 0x2ee42858d710bd6))))))) (q (q (q (q (q (q (w 0x188430e862512d6 0x23340df8d610d3e 0x25a44b1869d13ea 0x36244a0835b1aa2) (w 0x2cb24facd4712b6 0x341c4b68bb989e6 0x1a7a6acc90b06b6 0x25ac69a8d618a4e)) (q (w 0x2594697869d1ab2 0x25046a3895b13ea 0x184c32f49f59b12 0xf94505834a9a5f) (w 0x356640786629a6b 0x1a126b8c5ed0d09 0x27d44768d898bee 0x7e60fc8cf893eb))) (q (q (w 0xe9a6c8c41d0991 0x30ca6c9c4c50cde 0x19c42d84c33842a 0x94451b8ae49b2b) (w 0x28de31b86770742 0x365e1f2857b0cc5 0x2baa5e5c4891795 0xcac4af8aeb8826)) (q (w 0x164c51b8941065a 0x17dc4b5896d11da 0x259445585f10bd6 0x25a44b384d909ba) (w 0x28de2ed84d712e2 0x25946ccc4130969 0x257c455850b09be 0xcac0978131099a)))) (q (q (q (w 0x10741228353065a 0x135c4b48d590b96 0x22aa333c66d0cce 0x3494097896509be) (w 0x25aa6cdc4d709a6 0x10742e485f10b26 0x337a6cec96d0bb6 0x1a445e586670602)) (q (w 0x366c2a486b30d1e 0x25845068a331b3a 0xe942ed887512ba 0x17ac4b686750746) (w 0x25a41cb83a11282 0x2154359466792e2 0x2f2c5a786911026 0xc043318c5b0912))) (q (q (w 0x17dc4b588ed0b26 0x25846cd85490be2 0x12fc2ed887512ba 0x1a443594d9f8cea) (w 0x316c2b88bcb1b43 0x21542c983011ab2 0x17dc409896b11da 0x367c20e8d9d0be2)) (q (w 0x25744b086671052 0xe8c1d285db10ea 0x25042f5896d0cea 0x18dc4b889690742) (w 0x199e4b885eb12da 0xc041f2857b1ab1 0x25ac4768a010b26 0x36742f885f71032))))) (q (q (q (q (w 0x367e4b685db083a 0x28043f083011b2d 0x17dc42d885711da 0x367c6cd85490d72) (w 0x176c4b686370cea 0x366e29384b69b2f 0x25c44b485eb1b2d 0x135c3448a370cce)) (q (w 0x351c4ad89f50d92 0xcc0af46679aa2 0x72a51bc0ff0972 0x20a43314d9789ae) (w 0x345c2e5857b141a 0x23b42c9830104a2 0x176c2f885f712d6 0x365c4b686370cf2))) (q (q (w 0x135c34486671282 0x27d4364897112d2 0x199e6a88d4712b6 0x17cc3be81eb11d9) (w 0x164c067896b10b6 0xa2268bc3a10cda 0x1f4a6cbc05305da 0x9442e588190efa)) (q (w 0x18dc68b85f711da 0x19e434485db12da 0x25c46a3895b0742 0x291a68bc9f50d92) (w 0x1e241c94d9f8c22 0x17ac68b4da38e0e 0x18dc6aa4d178d12 0x16bc0298d189aab)))) (q (q (q (w 0x249c6ce82151432 0x25b419086750b26 0x355433184850bd6 0x1d4453d87df0fc2) (w 0x176c42d885310ae 0x34545a74d198602 0x345618084890aea 0x28045a781c707c9)) (q (w 0x198c4148835141a 0x25b433a85931a2a 0x176c43a89610bd6 0x1ae42a9854f0602) (w 0x291a68ac97112d2 0x355468a4d9d8d22 0x354434489711a32 0x27d468b89410d92))) (q (q (w 0x1a2469f8d4712b6 0x1ae43478bfe9a2b 0x337a68cc637019e 0x198a66fc6891a2a) (w 0x1ff43f0858307be 0x160a1efc85910ae 0x12240e383051826 0x1a446cf8c1e9827)) (q (w 0x20ac3598a7b0d1e 0x25744b0866307be 0x25c41d183a510ea 0x27d460983010d92) (w 0x35444b48d4712b6 0x2d3c24a873487bf 0x1acc42988570fbe 0x28e260fc6750d22)))))) (q (q (q (q (q (w 0x307c5e5868f0c1a 0x25744b08c1307be 0x176c333896910ea 0xe8c1d28d171282) (w 0x17c44b5859319be 0x17ac4b686750c6e 0x17dc476830112e2 0x27d43648d510d12)) (q (w 0x2f2a1efcd4712b6 0x107c4148d5918b6 0x30e45a787b1141a 0x18dc2c983a3074a) (w 0x31da609c3010cea 0x107c6c687b10c1a 0x304c2448d590cc6 0xc041ef854f0a9a))) (q (q (w 0x23b42c986370cea 0x17ac2fb896b12da 0x345c4a08cdf0be2 0x25744b086890bb6) (w 0x1b244b8896910ea 0x35446a3895b13ea 0xe8c17983e487bf 0x31de117884e983f)) (q (w 0xf7c6a886c91785 0x1aec4b54cdf93ea 0x914131822f12da 0x55235dc2910526) (w 0x13cc45589651ae6 0x242c35d805309fa 0xc0417d894111da 0x1ae433183a105da)))) (q (q (q (w 0x1be43fa8a33141a 0x160c40087fb0fc2 0x19e41d083488d77 0x91413189411a2b) (w 0x34fe24784c29a2f 0x13cc4b389650cee 0x175c20e8d5589d2 0x249c10a896a9ae7)) (q (w 0x182c4a08321109e 0xf9433282010742 0x345c476830104fe 0x18dc4b68d73048a) (w 0x1d443f086bb0c5e 0x1fec50486e11402 0x1aee2c187f51002 0x1bbc61c863b0d71))) (q (q (w 0x367268bc7b50f62 0x33fc1d18d738d1e 0x345c210863715ca 0x28cc6aa8aad023a) (w 0x21d44ae89610dc2 0x13f445584870912 0x259c33b84f312ca 0x1a3c5234d8d89d2)) (q (w 0x18dc5728cff074a 0x36962cc875c9b3b 0x2ab408e8a470d1e 0x367442c88550fb6) (w 0x19dc43a895d12c2 0x4743874d9d891e 0x25846aa8aad0842 0x259427e88ab10ea))))) (q (q (q (q (w 0x13a44b3867709e6 0x1a3c3198bde8e1f 0x19dc68b8a470842 0xe9463183e49b4f) (w 0x1c3c50f88551b4e 0x307c2bf85151b3a 0x123c6c687990fea 0x13cc455896712ca)) (q (w 0x122424384fd09d2 0x21d44ae89610d76 0xbcc67886b88d77 0x22aa387c3a30c76) (w 0x337c35d81c509fa 0x256c364897112d2 0x1a043338d511a8e 0x198235dc9f507be))) (q (q (w 0x31da631c3e51a56 0x12243754c778c42 0x1ff43d88c1f0b06 0x216c42c84211402) (w 0x1a3c3198cff17be 0x2f2c2c14cdf8cee 0x1b8450087f5183e 0x10846aa8cf18fba)) (q (w 0x258466f87bb0f62 0x22ac0e2887512ba 0x13a44b3848f09fa 0x307a66fc4f312ca) (w 0x25846c68bcb0f32 0x185a6aac87512ba 0xc1449386610712 0x1f8460f87070642)))) (q (q (q (w 0x160c40087fb1402 0x33c441f89411aaa 0x258457387b91046 0x18dc0e2887512ba) (w 0x1a3c2cc8c6e90eb 0x337c31b85dd10ea 0x2e0c4b28677091e 0x13a427988ab12ce)) (q (w 0x1b244b8896909fa 0x35446a3895b13ea 0x21d635d83df0cce 0x22ac4b281c51949) (w 0x36343fa84fd09e6 0x33f44b6495d8a9a 0x1a445198cff0c6e 0x35a224ac4950a9a))) (q (q (w 0x160c2be81c50a2a 0x125427489669707 0x15344ae8b830fea 0x256c364897112d2) (w 0x1a043338d511a8e 0x308224ac9f507be 0x13f4455883f01c2 0x13a44b3848f08be)) (q (w 0x1fd437083df0cce 0x25924aec7f713fe 0x25761ef895d09e6 0x160c4b281c51acd) (w 0x351c4ad895d1932 0x25a424383df0cce 0x35443648bc31aa2 0xf924aec9f507be)))))))) (q (q (q (q (q (q (q (w 0x28cc50086b90caa 0xf924b3c7f51002 0x160c32d8d8d0f32 0xe942a981b512ce) (w 0x1aec24a895d10ea 0x35444b4866707be 0x1b244b88d4712b6 0xd746bf43df93ea)) (q (w 0x13f44558363124e 0x199e27482e2892b 0x256a35dca3b0afd 0x1a241ef8d47092a) (w 0xd841ad8c20892b 0x351c4ad85f711da 0x364a1efc49507be 0x1dec3bb87db10aa))) (q (q (w 0x2f2c230857c892b 0x18cc3488a470ab2 0xe9c0da81c70c76 0x20b442a83e50d72) (w 0x319243ac79d0ff2 0x1b8450f87f510aa 0x2f2c34786b492bb 0x19b42e449f58cae)) (q (w 0x15d43314a3b819e 0x6ac06281329707 0xd2a5e1c4d1099a 0x2ce41f74a499492) (w 0x337e36886869843 0x25ba678c35f1ac5 0x17745d443df87be 0x19d431b8b2e9753)))) (q (q (q (w 0x28bc2e74b2f8bba 0x35562748a769a8f 0xf426b1cd8f0fed 0x175a1e8c6bd05d2) (w 0x17742d646bd8bda 0x35a627984b69acf 0x291a6bfc5ed0ba5 0x9fa6c6c63b0c66)) (q (w 0x30826c7c5e3042a 0x30860ed81cf16ea 0x291a6c9c1a10d85 0x284a6cec5510a96) (w 0x179c3444da78da2 0x36ae3678afe9b53 0x3156067863718a9 0x36b606a80df0dc5))) (q (q (w 0x36be1418a4f069d 0x36c64298a7b0b55 0x12dc6d9c50b0acd 0x34942688bc30356) (w 0x294c2bf4db589c6 0xc946804a538d6e 0x157e2af84cc9a03 0x36de089841d09a1)) (q (w 0x2824506834d0b9a 0x100c02984389b73 0x36f60d581329b77 0x1b9a6dfc27302a1) (w 0x1a2a6e0c24d0492 0x1b3c3434dc38db6 0xfc432686c29b8b 0xc5418686d1156e))))) (q (q (q (q (w 0x3726504834a9b8f 0x372e2fb84f71b85 0xa4a6e6c4e3096d 0x1b446c44dcf8bee) (w 0x2a405285829ba3 0x2e6c6bd86be9ba7 0x364c38c4d7b8a16 0x364e1e183f107de)) (q (w 0x375605380a90cc9 0x375e0ed81cf0141 0x172a6ecc20b0dc9 0x57a6edc2cf0596) (w 0x5826eec163033a 0x1e9c2044ddf825a 0x34419d4de18dbe 0x13426f2c4b71bc7))) (q (q (w 0xd4a272c12f09ca 0x2dd40508de7825a 0x33326f4c315061a 0x15342bf4ccd8b2a) (w 0x124425545178a2e 0x16aa2d4c5a9196e 0xcea6f5c4ab0ce2 0xd326f6c21501a6)) (q (w 0x104c25c4dbf9b7e 0xcce00d83329bdf 0x37c6484820d11d5 0xf52199c01d0665) (w 0x14421eac09d013e 0x175a6f9c66f1966 0x1aca6fac5ef0846 0x17b43444df78cde)))) (q (q (q (w 0x235e46b8bb49bf3 0x2ed613185ed0ba9 0xc6a6bfc2631afd 0x10041e8822d0126) (w 0xf46195832907ce 0xa426fdc38b1309 0x1754215828f07a2 0x35fc6b8826305d2)) (q (w 0x22da1e8c5ed0d12 0x29726fec0e501b2 0xf5c36b88e3070a 0x4d411680930636) (w 0x13f41478291100a 0x175420083df0856 0xf441a9832b0652 0xc841ca832d1afe))) (q (q (w 0x98c2f68d710d12 0xc6e1958400851f 0x23e447e84d911f5 0xd841ab894287a3) (w 0x23bc1aa88ea900b 0xd944564dff900a 0xd8c4514e0186c2 0x582700ce0111de)) (q (w 0x1b0a701c15d005e 0x68c09a4e058aba 0x2f2c32b86009c0f 0x382603582928c03) (w 0x382e2fb806d0525 0x2422706c4d714ed 0x27b44924e0f85f6 0x24a41ac88ac9c23)))))) (q (q (q (q (q (w 0x22ec26c88b89c27 0x136c4e74e15916e 0x13744e14e1789be 0x385670a8e17138a) (w 0x22b470bc4db12f9 0x135c70a8dc312f6 0x164c2ee85ca9b87 0xd461d583509c33)) (q (w 0x1f6c42a8d770989 0x18dc70c88171026 0x146c3eb4d778a9e 0x120c24086be8faf) (w 0x20841b188269c37 0x387e12f8e1d865a 0x250a708c3631c21 0x387c710ce111c26))) (q (q (w 0x388e19388269c3f 0x1b4470f83e103fe 0xbb414980670516 0xc844ac4e258bee) (w 0x7fc19387fe9c4f 0x97c19687fe9c53 0x38a449f835912b2 0x19c1458d891c4a)) (q (w 0x38962fb82ed0526 0x97c714c32d1071 0x38ae49e835912ae 0x7fc716c3271071) (w 0x38be2fb8a991c56 0x19dc08f8d771039 0x207c40a882f1812 0xc9c2dd801f08aa)))) (q (q (q (w 0x13c122832103fe 0xa2a718c42b0d4a 0xbb414980671c5e 0xd8c49a4e2f8bee) (w 0x19c70f4e3392fa 0x38bc176828b0526 0x35547184e1f8bee 0x1a2421784f71c3e)) (q (w 0xa4c033828b1c4a 0x387e70685f705da 0x22e2599cb33127d 0x19d45d44e259aaa) (w 0x38c631085be9c5f 0xf8670f83e11159 0x387c1f086d71181 0x15fa1f0c5f70d0a))) (q (q (w 0xcb44184d639ac6 0xbec452822d0442 0xf8446086d7115a 0x8ac4524e1f9b12) (w 0x1b5c45689ed05f6 0x359e2c98d669c6b 0x32ac38385530d6d 0x38d44604e378cf2)) (q (w 0xf846c48e1f1152 0x38d61b1897a9c3f 0xa4271cc6e11559 0xf7a027c04b009e) (w 0xd744ac4e3b8646 0xd747074e3d930e 0x38fe4d289dc9c1f 0x8c411186d71c45))))) (q (q (q (q (w 0x8c41118e2c9c83 0x387c7078e419c82 0x383e1f0822b1b12 0x12dc25a80f507fd) (w 0x390e193883c81eb 0x25ec722c6d71395 0x39261ac89569c8f 0x383c6c48e210dae)) (q (w 0x36247088a5d1c3e 0x24d2707ce1f1c1e 0xcb44104e119aaa 0xbec483822d0442) (w 0x35547194e4b94ba 0x204453d8d669c9b 0x289a727ce190c26 0x248424285dd0c26))) (q (q (w 0x1a4c21b854f13c6 0xfc0338235045a 0x20e41ef866713aa 0xcb419486891aaa) (w 0x19d42e085f70656 0x13e2fb804f0c6e 0xa44018832b1c51 0x38fc02789e704c6)) (q (w 0x13e2fb86d70db6 0x98c148842b1769 0x289e2fb842b8d12 0xcac5dac32d104d) (w 0x393c4864e298062 0x80411a822d1302 0xa445258245176a 0x289c4c186371c52)))) (q (q (q (w 0x13c6aa8e330cee 0x27aa027c3630bee 0x13c5f889850da2 0xca41ef404f86c6) (w 0x392c176804e9c53 0x383c6c48e1f07c2 0x2484364892287c3 0xf841908e0e9c3f)) (q (w 0x2ab409f8ce487c3 0x1fd43fb86e113fe 0x35544a7413f8afe 0x146c09f4e0f86ba) (w 0x392e118833e827f 0xc9c192882f19d6 0x136c1ae813f1c9f 0x4fe33b854f038a))) (q (q (w 0x394640a80f111bd 0x38f209fc321027d 0x4fe1eb813f0642 0x13dc71ec32112a1) (w 0x4fe1ae813f14ee 0x4fc34286c91a25 0x383a09fc35d0bee 0x253209fc13f0642)) (q (w 0xd7409f8a9f0642 0x383e54c8956827f 0x1f5a729c5f71286 0x40c41347d7891e) (w 0x233c19f8327064a 0x2a644be854f0fae 0x40c19f4e558cf2 0xc9c19288e31072))))))) (q (q (q (q (q (q (w 0x27542a787d71caf 0x13dc71f8e411caa 0x1a1453b8dc31c8e 0x17dc7298679153e) (w 0x392a6e1c13f1aaa 0xc9400f4e418206 0x388a729c3271c82 0x261272ac2230462)) (q (w 0x27aa72cc9871a82 0x396472dcce11532 0xc8409f85f71b86 0x1a1436488c0827f) (w 0x396609f8dc38bee 0xcfc11182310aad 0x6fc28d8d629cbb 0x22dc70a88ad091e))) (q (q (w 0x329c4508a9f1532 0x153c72e80d1064a 0x230c4608a631176 0x4fc45c85f71cb2) (w 0x11a4246413f9aaa 0x27b454d8e129ac7 0x2b9a54dc13f13db 0x369620587a71b4a)) (q (w 0x38a2709c60b0cc1 0x10545764e598d26 0x22a4195832d1062 0x1ad254dc5f71536) (w 0x190633a83a30c82 0x22a212bc1f104ad 0x22e24f6c13f13da 0x164c31b8d5518e2)))) (q (q (q (w 0x2bb654f88b70cea 0x397e33b8b2117bd 0x38542a7848f1906 0x15a42fb8d551172) (w 0x22fc1318a9f116e 0x27b472c88bd15da 0x27b66e188c31536 0x17dc4f68abd1175)) (q (w 0x2a6e54c89dc93db 0x24dc2fb836312fe 0x2af64f6813f157e 0x2bb649d83631305) (w 0x381a641ce351265 0x2a6471540cb8196 0x2a7c4e54dc38bee 0x38ae6aa881e9c0f))) (q (q (w 0xc3c49e83831241 0x39862fb8a991c6b 0xa4c731c04f1279 0xa2a732c5f700ce) (w 0x17dc54c8dc31cc6 0x2a647148e611cca 0x36244f6813f0bee 0x97c0338bb49b87)) (q (w 0xd8c027828b0526 0x38c449c404f8bee 0xa4c122842f1c32 0x88470e425f8516) (w 0x18dc483825f045a 0x289c3ef8aed06fe 0x24a449e8c2d10ae 0x1a247198677009e))))) (q (q (q (q (w 0x13e71485f71aaa 0x117c62f85931b49 0x21544ff87350f7a 0x137c31b8cff10a6) (w 0x886247867701c2 0x98c6bf862f1cbd 0x123c110898304bf 0x17dc6aa8e330a9e)) (q (w 0x25cc54f8c8309be 0x260a110c36312ee 0x19dc41b859319fa 0x1ef42038220944f) (w 0x137c2fb8a270f8e 0x38cc247854f06c6 0x88654f8c831aaa 0x100c32f860b0b6d))) (q (q (w 0x1cd43f087bd0b86 0x33fc429885713fe 0x97c576863702de 0x137c2fb82211302) (w 0x123c2a7867706c6 0x2a7c6418d551c66 0x27b455e8dc31c52 0x97a0b7c3e1027e)) (q (w 0x164c63742218bee 0x88457683e18c6e 0x137c247854f0cee 0x2af454f8dc31906) (w 0x10da110c13f13da 0x10da2e1c067082a 0x170e2e1886f1a16 0x170c143842f0b75)))) (q (q (q (w 0x21643fe8583090a 0x2bb4171863719fe 0x1a24110893904be 0x17dc25f854f091e) (w 0x2a7c641804f09be 0x24a40e2886f1b12 0x2af409f8dc302de 0x4fc6e18e4d13da)) (q (w 0x2a6449e404f93da 0x4fc0278e210bee 0x17dc707416f93da 0x13c710816f06b2) (w 0x13e72c89ed027e 0x4fc2fb8e0f1c41 0x27b41ac804f13da 0x13c54c8e2082df))) (q (q (w 0x4fc2fb816f127a 0x4fc49e404f93da 0x3624368898482df 0x27ac4f6816f06c6) (w 0x1b24599416f809e 0x13c0b78a990d0a 0x13e2fb813f13da 0x109209fc22d0525)) (q (w 0x5be36086bf035a 0x1a72110c80f0cb9 0x1afc174864b0c06 0xf146eb425f8d86) (w 0x3942143c3f307de 0x17222e1c8df0206 0x3924460480f941e 0xe9c33784c293db)))))) (q (q (q (q (q (w 0xf42dd4a0f8a9e 0xd641b288ea944f 0x24941af88e8957b 0xc346eb4abd957a) (w 0x2af2576c3ef07e2 0x369609c8bb5809e 0x370e10c86131acd 0x3392707c139009d)) (q (w 0x23e447d80d90a36 0x308427984e9118a 0x219c36b8a2d0d0e 0x370c473890311ee) (w 0x4e470087c71006 0x1a4c1ef4e1d86ca 0x23ec72c8cfe9c43 0x240c36b868709d2))) (q (q (w 0x4e47008e1d1466 0x240a70ec63706ca 0x23fc2f88e339532 0xd9409c8e011c3a) (w 0x24042f58e329c3b 0x4e470083651c3a 0xd9c52e86869c3b 0x383c6d28e1d11d2)) (q (w 0xf7c3498c6e9c67 0x24e431b85930652 0x297434285f119ba 0x24cc49a8677091e) (w 0xd9c71984f309d2 0x36947078e1d11d2 0x1a742958c3098df 0x29f456c4da58d3e)))) (q (q (q (w 0x16a253ec6131b86 0x215460845a98416 0x186434e4e1d9026 0x153c2a68bc49c67) (w 0x98c2f78a6a9c93 0x382618a8e089c9b 0x1ffa728c54f19e9 0x396619383251c82)) (q (w 0x180272fc79d07c9 0x6c3ff46018cb2 0x582730c9c1003a 0x398e0498069026e) (w 0x351257bcaf7029d 0x1a72732c11f09ba 0x200c2d74e678c3a 0xa4c16d826c9cd3))) (q (q (w 0x57a577c06315de 0x39ae089805301a2 0xd32736c0c502c1 0x9fa600c0e11802) (w 0x18c2737c5e10602 0x1bb43da8445083e 0x27aa318c4910926 0x3982647c389191e)) (q (w 0xb8a730c9c10026 0x14441d42e380a2 0x11b623688449077 0x3402333c0510ccd) (w 0x24545e848458646 0x329e07c8ca697a3 0x1422669c10719a5 0x19e41a845098d22))))) (q (q (w 0x2d261ab8b4886a3 0x21fa680c3651bd9 0xd7460c487f90ca 0x37b613780029833) (w 0x662571c04515c5 0xfdc6f04e718da2 0x392623c8e489bc3 0x2102600c3591801)) (q (w 0x11e45ff48419502 0x2f7e33b8bde97ff 0x350a640c35d1901 0x19d451c4d4386b6) (w 0x1473 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117522257819062239384),(6,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1008895386771816544),(39,11342643257),(42,12645524643845),(46,1188963496839159812),(47,1188972292932182020),(55,756688309946753156),(59,262472608100405034159400132612),(62,8707786535833684967581),(71,14942214005766452543494),(87,128451320029296518781566984),(97,124824727069415267746611219),(101,117658147291287),(103,1720444884832018494),(116,1703885825068828578298268649308164),(122,66498890031610684440100996),(136,7822230225905956069522),(146,10256777031044749778962),(147,10256777044239291965458),(152,76775054668777454925562039),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(159,8560081978854747472005),(183,9445881514501187780822),(200,12986944727638819987479),(204,77380661222661496774066310),(220,1135035204906491929),(228,1582186419313723367543556622385158),(229,1892568),(240,1013416029299327112),(241,8301962680807086891142),(243,1008911880453062808),(245,11437553339481809412137),(250,8377412629529402403079694978408474),(251,15237451980739866558499),(252,70126220825223338998948005),(254,126456052408487),(257,732891937394538163725098360867),(263,4427100833512065807639236971725778815597821958),(272,292187098716354298092433571910),(284,125906229297196),(299,10846928735012747804711),(300,10847144907794660253730),(301,10847144912193109418018),(302,6494042136800291741832),(303,1153061709319815390),(307,819750800968704162),(308,1035923583082487970),(309,1035927981128999074),(310,1035927981531652258),(323,77380661222661496975368326),(327,127005875314844),(334,1924905700249282630647533445287164345684541810045054222342),(337,65894279507321682803384404),(341,131403183644834),(364,128452426897000134244384806),(369,15436792007),(397,109413689081988),(409,70730204155725629992911028),(424,11437553315291882373142),(458,1892567),(467,14093884496543493054526),(468,93696104717478324525588505),(476,7600927858112328761478),(487,864796144299327633),(488,8265105231901643972648),(490,1144028117624897718),(495,1523770),(496,314473646569880363703126909010),(506,89070240825411),(511,887298196832829572),(512,109412279795844),(516,1459212463857246212),(517,1459221259950268420),(525,1026937276964839556),(527,21878194247),(528,21878325319),(530,1008928926708973726),(533,1044962119425327273),(543,11437661439066603192375),(546,15053020595190753755202),(548,923326993851793540),(553,986377388634980484),(554,1058434982672908420),(556,128657491853447),(559,12544182333624451440660),(561,126941195970631135958433804),(566,108312365498509),(581,500913590795172821426545744416868720050182),(582,123159329734800),(586,6308143859172538758806029157777430),(592,107598235323379625314517013),(626,968391031162069145),(636,3285291),(640,12544213862120780636180),(643,1720444883556638779),(644,15237582615369187237914),(651,106390158035981287140098077),(673,1135030266232471708),(675,103367511405016791560798230),(682,172881056593832654705548042119690953293830),(683,815240603197538328),(684,4103509997918718048664726944687801635594027014),(685,12913288357382577635358),(687,1148541614534877382),(690,139654017663150),(691,1144037465621479582),(711,17181745367),(717,255045572327589054522597621764),(724,31058125321383706399000244611424207302014751784964),(737,8412530538214551486492),(767,138551350485045),(768,37726371492467848492218452397408734933237830500358),(771,118761685434463),(775,13134563722822712401961),(778,118207701368856),(792,267898183850559459647635643346037609508232057520701444),(794,13577290085840837795881),(800,14093884496543895527471),(801,7464832944337646110408701769023534),(805,131407344877742),(806,1004400035360940166),(807,93696437024588977182007318),(819,15436816583),(825,1909593320134033490),(838,139103792013528),(843,14499708363115835637818),(849,139104060408001),(860,1720444884026638398),(861,12581116359116990382112),(862,1071983718196125862),(873,99516003303448),(879,14351864145614343290884),(880,3383639),(881,14499438098204019703812),(882,14647012050793696116740),(883,1582191371073917402547305542893572),(884,14794766178158820032578),(885,14610172612439680614406),(886,15089733908562725355524),(887,15089787958356128956422),(888,11437553315291949621270),(889,2892119),(890,3481897),(891,3514709),(892,3547417),(895,3252489),(897,3285261),(898,14351918195407746891782),(899,14462598659850004201478),(900,15827743286948316454924),(901,14794640053176776130566),(902,15384953866938338148371),(903,4685941420765888389167),(904,15385025933329542971427),(905,128452353245149422426816524),(906,129661795582611912733114394),(907,126035018195834416413818922),(908,1076457628526428294),(910,3252503),(913,3449113),(915,3514649),(916,15101239489),(917,3219739),(919,3350811),(921,128452869835063674763231274),(922,1878068122742440018),(924,3252517),(926,3186983),(928,3252519),(930,3350823),(933,3449129),(934,257508455088404769125328781332),(936,3547433),(937,3219755),(939,17181745368),(941,3547437),(942,1896082521251922002),(943,1582186420220897410657437207363590),(946,3285297),(948,217894373831218552184353488904),(949,3449141),(952,3547445),(953,2547993),(955,3449143),(958,3547447),(960,3383611),(961,3416379),(963,3547451),(964,3219773),(967,1338797507697086627684096847953924),(968,3350845),(969,1582186424452580546205703156662278),(970,3350847),(971,774708206148550700),(977,118211727900756),(978,3187015),(980,3219781),(981,3252549),(982,100615514914840),(984,3252551),(985,3318087),(987,732891636823294734149783724068),(988,14499618272979467206722),(989,14610298737421724516418),(990,102761941677051505598177305),(991,1153027620231028905),(992,16913326166),(993,1927607718643515474),(994,1396180759429439495),(996,2793753),(997,3449173),(999,11437445227251558039574),(1001,11437445230550160171049),(1003,2393564522011522253559765085167641),(1005,3514711),(1007,3481959),(1008,3481969),(1012,3252585),(1016,756693807639068712),(1022,3514721),(1023,1144003375592931454),(1026,864791187838902313),(1027,3449189),(1028,2190757759251544686370865824809028),(1031,107900983327660189825122374),(1033,3449191),(1034,1026909785281298532),(1037,729668911339962396),(1038,1035916984536039526),(1039,963859390498111574),(1040,810737003167514676),(1043,864780198695960640),(1047,819744202422255670),(1048,729666712316706840),(1051,1860053724232958034),(1052,138549337931908),(1053,128107467563177),(1054,954852191243370580),(1055,12617996332616766644249),(1056,70125962651879894840049796),(1057,65893984305373307922112576),(1058,12147785786),(1059,1053962173800874068),(1060,120409073696900),(1061,8412471988114417819676),(1062,2548021),(1063,129757876101284),(1064,869299193298362528),(1073,554626153516774707917492453380),(1077,37887541377321827859103476480848560132),(1082,314292913920654473074605373602376503587357789203595270),(1083,837765198806908986),(1086,117659959255191),(1087,415961757322706005379592093700),(1089,11437553316941217062950),(1091,15503908887),(1112,119311239397460),(1129,797232803100295327),(1131,1053962173263609884),(1145,765076263939606970228950638612),(1160,16980345025),(1174,102266125385793),(1187,756688304644497463),(1198,849265253923635370104394752032),(1199,837758600931737658),(1203,874024055004490868137346400288),(1210,128103574454300),(1222,3023145),(1224,93998336303003415255498774),(1226,267426182052032283734584959017),(1228,4058747622506749075497),(1230,968379483068088384),(1232,421969742677092898114142294717232851320836),(1234,141304223498304),(1270,1135007171856506933),(1271,12986944725439058542621),(1272,11437373174605389684767),(1273,13208337187768711438383),(1274,34894767849224809768431743950386645346544374759430),(1275,17247764544),(1276,3416373),(1277,1153060608667295957),(1278,2150158270771006118228631549427716),(1279,3416405),(1280,3547457),(1281,3481957),(1282,257522057164172480577295122452),(1283,2109531549725297279084583215955976),(1284,3383607),(1285,2629943),(1286,3383655),(1287,7748727257969557943319300948934718),(1288,33249445000048514215288873),(1289,17181614233),(1290,23575750763100529028571140),(1291,2793781),(1292,89464237146016167670128648),(1293,14130498728525914570784),(1294,17181941869),(1295,3449175),(1296,3137879),(1297,3137847),(1298,139104060350621),(1299,1044961018638409861),(1300,106390158035981836896362528),(1301,100065961246871),(1302,77378853383189980524052614),(1303,3137895),(1304,96717644530288697490612249),(1305,3383679),(1306,106389051217824416216391709),(1307,972894627769270405),(1308,38387896264763852340985897),(1309,7748766872050815134043690043490366),(1310,15571001497),(1311,11843246595068828188704),(1312,17181761765),(1313,140754468642973),(1314,1013428677709635732),(1315,2150158270771006118235229424582662),(1316,2393542229418227824032738944663572),(1317,1044931881915932808),(1318,17181630677),(1319,2548009),(1320,257522056795314166893839196185),(1321,2576168112700238546999185020272672),(1322,2576168112700718175857000131002448),(1323,140752992379096),(1324,17181769881),(1325,959366236701114504),(1326,141299324289076),(1327,954858789118541908),(1328,139103791751321),(1329,16980443361),(1330,11400380605616900931616),(1331,1876184),(1332,140754468774061),(1333,127558852731046),(1334,1035933474190286912),(1335,1876121),(1336,12544177830023884120084),(1337,1900697),(1338,70126110225840184721735812),(1339,1769641),(1340,1384601),(1341,3416421),(1342,38387232159458100209164333),(1343,77378853383189980255592582),(1344,127557846032520),(1345,140754468839629),(1346,927846538478362758),(1347,869295345141858454),(1348,869295345141883030),(1349,10330573028832560971783),(1350,14496301120),(1351,70125667260751747770007684),(1352,1153061708312879287),(1353,9371986446866886082728),(1354,1950089428534067220),(1355,127558718496932),(1356,16980443329),(1357,127558382788704),(1358,1900757),(1359,1745065),(1360,127008090284182),(1361,13208332683067693391913),(1362,139103792013465),(1363,1139538264442904740),(1364,1139538264442970285),(1365,16980312257),(1366,103367511432038939215175702),(1367,139653010940059),(1368,138550008356917),(1369,140204712984792),(1370,11400484201054459166740),(1371,9408767325230800699526),(1372,16980344941),(1373,102266124640309),(1374,819754099502686233),(1375,1843369),(1376,17181253785),(1377,123314344747336099095494722),(1378,1139529467276009620),(1379,1139529467276009625),(1380,1153061707440644286),(1381,1148557008301646014),(1382,9408767324131020636294),(1383,138550947881005),(1384,17114833116),(1385,16980123817),(1386,127008492937366),(1387,140204713017537),(1388,13577375654783514107984),(1389,129757943210197),(1390,8560149534498828394632),(1391,11806208975238510813193),(1392,13577290084191100739601),(1393,210474894324485081091476217860),(1394,14093884486098132590654),(1395,14352044320389790793794),(1396,1148548761762881719),(1397,118761551241349),(1398,77378853383193828546289798),(1399,4706088549682977362261074276196485),(1400,127008962699430),(1401,9335110950025413558412),(1402,127004733988935),(1403,97019543903250137147949076),(1404,127558718095493),(1405,93696104717478324525719593),(1406,8707786537483153735837),(1407,17181712537),(1408,15839568036),(1409,17181745377),(1410,17181630617),(1411,16980385945),(1412,2097305),(1413,2097367),(1414,140754535039062),(1415,1032473428561955796012945801221),(1416,881482829618353644214438772772),(1417,15571017881),(1418,693275741587177865995402526740),(1419,30830486412029406969200646),(1420,972895730301067417),(1421,267426182051991750787713015844),(1422,17281748935912820717339926705188552712),(1423,118210385723456),(1424,127558852329543),(1425,1157564759190519904),(1426,16980386008),(1427,7969961814377993765000),(1428,2097377),(1429,1144008871808344123),(1430,17181761752),(1431,1612358492500041798),(1432,15369732309),(1433,9371810779537410039833),(1434,17181712597),(1435,106389051208817216625811481),(1436,7600927850414807957638),(1437,125907236102308),(1438,11437373172956122243094),(1439,11437373172956122243097),(1440,12544222866021097381913),(1441,17181712599),(1442,15101255873),(1443,14899929238),(1444,11363649243207575085076),(1445,1582191373794443236556237485244420),(1446,12544339963460102823956),(1447,3991994022093162792976291258330381132134219782),(1448,108864805871769),(1449,15495701921663319408672),(1450,1144052858851360960),(1451,1144031965311123575),(1452,1144040761404145783),(1453,1044931881915957401),(1454,713079154663467799570886598672),(1455,93696104730989123407847471),(1456,1044931881915957393),(1457,6899875012220888047756),(1458,1062977070777573509),(1459,118761684983831),(1460,122060287959063),(1461,886400735277397602011667947561),(1462,7969961814378463568008),(1463,7600927850414539522182),(1464,1026913077574344741),(1465,1044953874766020677),(1466,7600927858112060326022),(1467,1044953874764980293),(1468,127558852665510),(1469,12544200349672563974164),(1470,999917878961709203),(1471,8707642418996274503813),(1472,127008492945623),(1473,111225234156669794110537761),(1474,1026915276597567525),(1475,123160135082128),(1476,69218936047538590789738535),(1477,7969714099905612644361),(1478,262470492258846274375257702404),(1479,1040453574210543766),(1480,1144019321196298385),(1481,8707908163811694452905),(1482,1153061708246114494),(1483,8412471985915394564120),(1484,1153061708246114526),(1485,1153061707172241598),(1486,118761685827679),(1487,115708966064848249896384116220079342927876),(1488,579412159930207684309101592716),(1489,138550613000324),(1490,130857454854359),(1491,108203214782563847118823462),(1492,13208440778806814089254),(1493,15503909014),(1494,119308286607400),(1495,115759001083088888255889478),(1496,127008090284055),(1497,17181761761),(1498,819754098428944409),(1499,51510160895823749418672850371321397252),(1500,17181761749),(1501,8523368657784785109128),(1502,702645109116067864),(1503,837755302798958616),(1504,11806208975238511009824),(1505,7969961822626277163157),(1506,32039855021073394857205826),(1507,140753059455191),(1508,138548934615099),(1509,2150175605558518093897894350536710),(1510,1008924524098142304),(1511,17181769943),(1512,1053962173263740972),(1513,810742495289237556),(1514,17181761751),(1515,15973802150),(1516,1008888786748964950),(1517,140754401550438),(1518,140754400624726),(1519,314473646274691918979631038534),(1520,38387896057572428341436457),(1521,106389051190801168849281056),(1522,3122224120148755144278218918196238449356472324),(1523,15973802199),(1524,1071962271276253248),(1525,1053962173263904832),(1526,140750373961792),(1527,1053962173263806516),(1528,141304223744064),(1529,139102985896000),(1530,12544200349672429223955),(1531,76473007690308529708032053),(1532,123159865720918),(1533,732891937394475107832152924165),(1534,693275741697817789794676277265),(1535,2576128492272046993798200480104454),(1536,292179540974397115527594188822),(1537,8117310574342186369157),(1538,1900759),(1539,2097381),(1540,1144042963783704774),(1541,123157584019508),(1542,14093884482798926413883),(1543,1876183),(1544,1720444883556614203),(1545,95042183375073150141522956147981792420222926030241798),(1546,1607845547359404080),(1547,2810137),(1548,314466089639728555113471746068),(1549,15385021453372368330777),(1550,71284232806784039183714656296160665620),(1551,11806488200064675471392),(1552,633887566915092320453106311302),(1553,1053962173263822902),(1554,819749694543978550),(1555,1008892082800304153),(1556,131407546204334),(1557,107598382910851810972770345),(1558,14093884482798926438459),(1559,13577272068142183063600),(1560,9335119980317432512564),(1561,13134568225872584024105),(1562,139103590645933),(1563,841868748213791599531883995161),(1564,119688341966159519812812806),(1565,127558852591727),(1566,2941237),(1567,16912269398),(1568,1878031834496139284),(1569,160950945523577515915509760020),(1570,1445725306757038142),(1571,127558851878983),(1572,881490688558689442391795712036),(1573,128105990373440),(1574,1607815856853909524),(1575,116555078352980),(1576,127007820791892),(1577,139103993372892),(1578,38387896264764402700894256),(1579,6004182572265814688314935103266852),(1580,14093884494344469569567),(1581,13577375654233758277680),(1582,7748791630851305666718559866585121),(1583,12544222869320035377172),(1584,1603340298196131876),(1585,272379452591685075323450687520),(1586,7748752016769568874162902570246176),(1587,1720444884832018526),(1588,1892577),(1589,16913277030),(1590,1724945735411843154),(1591,810717758425079833),(1592,314473646569911887251251060821),(1593,11474298200046774444057),(1594,1053962173263708200),(1595,1139537714687090857),(1596,99517413359749),(1597,99517413433477),(1598,815243902067245096),(1599,7971868418978875625020946746196004),(1600,2576106205723455516897699810164756),(1601,7822284277342989131801),(1602,774711499247018024),(1603,973051399391511442648450875398),(1604,1720444884563222575),(1605,227057339383875),(1606,31058024950335131328802304425309513900166809174020),(1607,9371936850638417698869),(1608,129660541032845124864999432),(1609,1531272257522393108),(1610,1720480069539807335),(1611,462801633230767017603034371854347733794836),(1612,12986944728738332057677),(1613,1585320401054588960),(1614,7464659626082869524201589289902121),(1615,12544182333624384331796),(1616,202317119479856),(1617,10330573028833030774791),(1618,106389051217826065685323808),(1619,815240603533221912),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,105564659392553),(1623,59489240992254490302778614926650187801),(1624,255175994774141436199236286180849149689282874195476486),(1625,14094316844858177667134),(1626,138554170360012),(1627,31058125321384038766863754439154514044222273798148),(1628,89464347826477860678557704),(1629,59243748473242993550229637),(1630,732891939054749633958316810245),(1631,93696104730989123407831081),(1632,254443782487278882599412736104065745586019662980874256),(1633,202317388120143),(1634,1531274456747122755),(1635,819754648856461366),(1636,8264956585624875040796),(1637,115457101795695841518247991),(1638,2048768509300306193827614299308036),(1639,15385134061506068652051),(1640,15385134061506269954083),(1641,815240603533221972),(1642,117659959279767),(1643,12544182333623511449619),(1644,8486317514509389709340),(1645,4685936897923196837929),(1646,128105185067060),(1647,17114529985),(1648,17114661057),(1649,38386973832960382882734105),(1650,12544200349122673451028),(1651,864791187838803993),(1652,17114636513),(1653,55012803243485373355442204),(1654,815246101426765868),(1655,1035934024013185110),(1656,250093207596888775321025060889),(1657,15369773249),(1658,28412966877252668013076505),(1659,1876193),(1660,8560329690579020873890),(1661,38386973832960382815510553),(1662,8377209640306520406768162532155474),(1663,14093884496544365551703),(1664,11363649242107258019859),(1665,2892057),(1666,1153061708111528111),(1667,3800484173536548986921),(1668,14456936645532034035208933836733857796),(1669,108314177355908),(1670,2941239),(1671,217903139613411998058107969541),(1672,16912965764),(1673,16912916534),(1674,11437553318590484504614),(1675,7748690119767493852614474787323910),(1676,519972560238955430832119850388857202802694),(1677,138550545227805),(1678,11363649243757330726917),(1679,217903139613411998058913406981),(1680,26307379271),(1681,140754602549415),(1682,122060220833990),(1683,15237542063728738361382),(1684,138550746554427),(1685,3023169),(1686,125906229469332),(1687,13577299091390623776813),(1688,125908578640020),(1689,14295793812),(1690,292173496603566979559190691862),(1691,8671001134076987064454),(1692,17114833112),(1693,2097365),(1694,140204713033918),(1695,103367511432038939215175750),(1696,17114833128),(1697,31132238211059700178690080),(1698,693275741697817783197606526996),(1699,115759001155155279460483110),(1700,314472437090635884122698227734),(1701,19608019702233996458672799008914849812),(1702,1445715960774066224),(1703,8707908163812835106949),(1704,2072801),(1705,1391679362986426450),(1706,1761449),(1707,131407344877759),(1708,292187098568775839153142677552),(1709,140753059455189),(1710,139103322153113),(1711,2810165),(1712,140754468692181),(1713,130307161989264),(1714,2393564522011522253559766091800596),(1715,1603340847884836900),(1716,14765695124),(1717,2393542227604802124557605606162440),(1718,107598493591316253230112804),(1719,16980304065),(1720,17181761705),(1721,2576170576490284032236265043787782),(1722,1153027618821611665),(1723,2576158204646600027863315890094102),(1724,140754602934383),(1725,77380661348782630527262913),(1726,16980123801),(1727,130857387352233),(1728,1535758262815981588),(1729,16980287681),(1730,17181941853),(1731,102768140539667759325454356),(1732,2097321),(1733,8701686063503305048303453151109140),(1734,2576140869556192473976841217114118),(1735,89464237146016167670128678),(1736,103370499912668569821437974),(1737,9445881515048862933126),(1738,13134568224771864559652),(1739,761199607496974345),(1740,120960776315013),(1741,1139531116745236628),(1742,17614238573116594006839822204813836294),(1743,18112881628078557489956792655887335430),(1744,14093884494345342271579),(1745,1582171565847120350799612606545926),(1746,9445872502351177424948),(1747,140202028310681),(1748,15504023768),(1749,17114603673),(1750,118780098020886115820675078),(1751,19608222461947780761275046981909266440),(1752,14130692406402655993924),(1753,1144037465621504158),(1754,76775054655265005635027096),(1755,118761684787223),(1756,68625776815220554741249453833562021926),(1757,1044953874093875209),(1758,1004402782663532690),(1759,421996660355358394354938284537504153649172),(1760,12961311734122568021084135179107221508),(1761,1603338098971156525),(1762,17114603736),(1763,9408767325229861380230),(1764,15237542063728738361366),(1765,15101075625),(1766,120960709206164),(1767,96768365985928),(1768,17114341545),(1769,12986944728738331500553),(1770,1657384043479703561),(1771,7600927848764735201414),(1772,982954919004746136508650536964),(1773,108203214755541699262816303),(1774,972864940955304072),(1775,7969817686545936883848),(1776,25390246427773483714920452),(1777,1387190602604912676),(1778,93095405650613499914002468),(1779,855784545655709849),(1780,510089633608678640147733094534),(1781,7221379650771543236786418746949652),(1782,8117522257818525302825),(1783,118761551200389),(1784,6715389554328785559589),(1785,945852689014476863081846300734),(1786,1071983719336976550),(1787,14093884494345342271571),(1788,15503917225),(1789,138551350435869),(1790,954846687443263509),(1791,864791195288018997),(1792,864783497632882741),(1793,972865490711134341),(1794,1153061707440677054),(1795,16912818260),(1796,1044941227764777105),(1797,96768365985945),(1798,1384537),(1799,11341864985),(1800,98967388602420),(1801,1657454962382864432),(1802,1008923978503487577),(1803,7896071203610115440665),(1804,13208400242012121243686),(1805,17181958351),(1806,1616862092127092795),(1807,141298787926060),(1808,12483289211),(1809,864790645130166336),(1810,92918933798936),(1811,139650124464182),(1812,1499194),(1813,761197407266439254),(1814,138550613131396),(1815,1612358492500041766),(1816,9335097462317819207844),(1817,140754468823269),(1818,9298028306845622673467),(1819,65139919988403118505392991128179048454),(1820,124825944730198607066210326),(1821,1482810),(1822,123157449801782),(1823,141302277341248),(1824,99517144998021),(1825,954862637677576276),(1826,141301472829524),(1827,141301471936576),(1828,38387305919409498479976514),(1829,99517144924293),(1830,127008022913193),(1831,819754649325584412),(1832,314466089639728553464271659033),(1833,1008905833675989088),(1834,864790645600198720),(1835,138550613147676),(1836,1144013822497103998),(1837,15570837630),(1838,815244451488366616),(1839,15495557789980421390368),(1840,1144042962843959422),(1841,534854781218009700555769921681),(1842,693275741660924309344107044884),(1843,140754468823213),(1844,15200585546629831491620),(1845,972861633695227913),(1846,7969714099905545527432),(1847,89464310973526507952324644),(1848,9408767325229592871046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461438,get4 s2461438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3422687c0e71a1d 0x19e46a44d09808a 0x34d61aa8d349a93 0x36726e0c0471b81) (w 0xd645244d9d88f2 0x2f2e23a8bca9493 0x35ea6c6c47b1b19 0x137c3eb4d7b88ae)) (q (w 0x283e33b8a0e8faf 0x32726f9c66b1be5 0x19ec6bb4c9d8bc6 0x26861af89a09aef) (w 0x1552107c35f041d 0xd7c6df455588f2 0x325e23c8c969b7f 0x1802245cca10915))) (q (q (w 0x324c646460188ea 0x32c61af8cb0991b 0x304a43ac54f10e9 0x25418f4c138bc2) (w 0x11343164317862e 0x354061431f8c4e 0x189e1fd8ae28187 0x1f5a316c3f91c91)) (q (w 0xfe42aa47d78cfe 0x2b8e6498c968aab 0x27d2245c0470915 0x178465849f588ea) (w 0x32c60b98510992f 0x1732724c1730315 0x19f41288b49187a 0x19e43274c3d8b26)))) (q (q (q (w 0x30f62ef8c3c8c9f 0xd3e0a98773069d 0x20e2739c3970d85 0x20e273ac225046e) (w 0x39de19383251c82 0x39e610982050dc9 0x39ee4f283a112a5 0x54a73ec2a1057d)) (q (w 0xc946634e7f80b6 0x3a060b98188998f 0x33aa741c62d0b91 0xaca675c33f064a) (w 0x19cc34a837100ee 0x20b433d848f0cca 0x201c501894f0eb6 0x2c442c984e9101a))) (q (q (w 0x184c4a285eb12aa 0x242417c89530bc6 0x1a7c23786290bf2 0x250410089570d3a) (w 0x8dc11e80210646 0x33ac663823111d6 0x1a1c3428177064e 0x1dc36b895680ef)) (q (w 0x69418c83ec80ef 0x14940ba809b0126 0x25440ee818d030a 0x8dc01b823100ee) (w 0x33ac191833d198e 0x1a7a03bc177064e 0x18dc60a42b38a6a 0x331c01f8d3286e3))))) (q (q (q (q (w 0x2534193810719d6 0x96a03bc17700ee 0xbc45ff46958e7e 0x3545fa475b8606) (w 0x2c3e06f8b0e9623 0xcea742c0e10951 0x16a60708d1d0b52 0x3a1e29385371845)) (q (w 0x25fa441c3ab1105 0x1a72744c9870d9e 0x3a2e3648a839506 0x3a3620981050971) (w 0x3a3e47f85dd1201 0x3a3c2f185e113c1 0x3a46067893a9d1f 0x72749c6230039))) (q (q (w 0x230274ac6250c3a 0x186c7494e97838a 0x3a5e74b83e49d27 0x23a274cc30111f9) (w 0x17ac1714e9b8602 0x11c274ec43d086a 0x31741f244718a72 0x1bea62ec79d105a)) (q (w 0x13a45dd4e9f8dbe 0x3a8616f85649777 0x2d225b3cb670d6d 0x10745ce4ea3942e) (w 0x28345198b2f18ce 0x123c08f84c6973b 0x3a9636e8b08898f 0x3a9e2f183711865)))) (q (q (q (w 0x2014494835b1249 0x3aa633b8934900b 0x1ba2755c8530d69 0x85449d4ead98c2) (w 0x293c3db4eaf93c2 0x271c07088bc9d63 0xdc61b88d669d67 0x275275ac197029d)) (q (w 0xee45764eb79aaa 0x177460a4eb99aea 0x362260ac6131b86 0x1b2435f4ebb8d92) (w 0x3af624184811382 0x32c275fc6d50565 0x14ac00e4ec18a56 0x386c1ea4ec38a7a))) (q (q (w 0x34561aa8d1487ab 0x3b1623f84830ba1 0x1f4a540c06d1501 0xd5c1404ec786ae) (w 0xd5c58d4ec9842a 0x3b2e54e89a89637 0x1bba766c3211261 0x1bfc3754ecf838e)) (q (w 0x2940da8ed180ba 0x3b561be89629da7 0x270276bc3231261 0x31744d84e1b9c36) (w 0x1ddc46b8ebf10aa 0x18dc763838b137a 0x113c22884470bc2 0x3b661d083610602)))))) (q (q (q (q (q (w 0x26e4762c5eb1d89 0x386c76cced91db7 0x3b7e2f586849dbb 0x26e2770c6110889) (w 0x34ac3314ee39dbe 0x188461989b49a57 0x38a2772c69d0c16 0x3ba64a58ee78736)) (q (w 0x28cc62e4eeb9dba 0x3b944d88803100e 0x24541c588d71d7e 0x18dc77589bd0712) (w 0x11442238ee30bc2 0x24561b08301089e 0x24544e08ae91da9 0x12042418edd1296))) (q (q (w 0x2ee457289b8922b 0x33d43bb89a910aa 0x38a2574c54f167e 0x30ca76ac9ad181a) (w 0x26e44da89a90b52 0x1a1c2f585f109e6 0x262444084731532 0x29ec4de891512f2)) (q (w 0x216c429877113fe 0x386c574894b1daa 0x26b459489b109ba 0x3b5658488b495d3) (w 0x2ba634384e915d2 0x7da76ec5eb04d1 0x3b741a941f78b2e 0x1a14195832d026a)))) (q (q (q (w 0x9bc04f809d097e 0x27609c8ae9072e 0x27404fc4e91359 0x3846b5409d8d0e) (w 0x135c27982511352 0x19e404f8edb023e 0x8341c8409f9296 0x3843eb88f30676)) (q (w 0x13cc4d689a90a9e 0x16c655878909d2 0xeac4408473013e 0x13dc4d8409f9296) (w 0x2454343809d013e 0x27676a8ae91c36 0x27604e83651da9 0x3e419f409f9d9a))) (q (q (w 0x252c1af8ed48b2f 0x33ec71d4915813e 0x13a44d68e1b15d3 0x252c04e89310d0e) (w 0x26c458488b5013e 0x339259acb351d9b 0x6bc2898593192e 0x16442c689b9136a)) (q (w 0x120427b8c691606 0x252c440847308fa 0x2d0c4d684db013e 0x2cd44d480db1d9a) (w 0xf5223ecb09116a 0x235c0ee83f10646 0x111c04f8ecd08fa 0x274498844f08a2))))) (q (q (q (q (w 0x1e645048b3e813b 0x22d4223ca3107ab 0x252c70d83a109fa 0x25e41808915013e) (w 0x26c458589ad013a 0x26f204ec6871652 0x317204fc09d0dae 0x336c71d444f90aa)) (q (w 0x252c1ad8ec51372 0x1b244e0809f12f2 0x27e190809d137a 0x3dc228c06502c5) (w 0x363c654825a88fb 0x16361be8e288903 0x1b5c4bc809f1262 0x291a48ac9bd013a))) (q (q (w 0x19bc63349a99ba6 0x25e476c89c0936b 0x252c4de86d70d92 0x27404f8931122a) (w 0x27e0eb83ec813b 0xd3248ac2511751 0x1ec0c549319b82 0x98c2f68b789383)) (q (w 0x252c59ac09d11ee 0x23de04e88f69687 0x872217c42f0525 0x23da006c00d0e76) (w 0x1bb43da421d9aaa 0x2de60128a148e77 0x1a3c3488bc5165d 0x2f1675e89bc9753)))) (q (q (q (w 0x1a7264bc5f711ed 0x345476b4e1b8dae 0x3af64a58bc512f2 0x3b164de8c971531) (w 0xf92766ca7b1b85 0x8744d64d2b9a56 0x17dc27e8a80843b 0x288457249ad91ee)) (q (w 0x2a062a783a1107e 0x1ff42bf85130d41 0x153c4de8ae510b2 0x26b445a84d9038a) (w 0x2f147628979043a 0x22d45408ee89dab 0x3b144bc821d135a 0x95c2e54ed7978a))) (q (q (w 0x1d0434785990e66 0x47428a86eb1796 0x160c2bf80ad0cb6 0x1f7c1f28c1f098a) (w 0x182c50087db0ffa 0x3b5442d885910ae 0x13645408ed715ca 0x26244408473091e)) (q (w 0x13c31b854f013a 0x26b445a81c511ee 0x3b144bc8bc5043a 0x27647b85f71d96) (w 0x258a12bc54f0929 0x87412b8ebd06a2 0x11fc24186bd048a 0x2cd44a583a111ee))))))) (q (q (q (q (q (q (w 0x25e45e2809d1372 0x17b451e44739d8a 0x137408f847288ff 0x26e459a894b043a) (w 0x26b445a409d813a 0x298c4de409d813a 0x27604e89b1192e 0x19d433c8b431371)) (q (w 0x197a04ec09d178a 0x1c4413b85af0c2e 0x110c371829f0812 0x49c29081530882) (w 0x1c743f288230eb2 0x1c1404787070f56 0x19e43348c390e16 0x7146518a7b0cee))) (q (q (w 0x11741d283a30d5a 0x27546e689ca843b 0x149c29b88d684ef 0x14a465a44098a76) (w 0x11064e588e30a72 0xd9402c80dd0ed1 0x274431089188887 0x245c61a89c688bb)) (q (w 0x1a84602845c88e7 0x9fc6c785db187e 0x144c093800704b6 0x30e42bf871d0e82) (w 0xf941d183a50d5e 0x328c0a78bfd1936 0x1c9c3fe86f50f3a 0x1dbc3b6876b0712)))) (q (q (q (w 0x19dc33c86750676 0x1e0e2830106ca 0x274427984110979 0x122410e425b9386) (w 0xf94357857f0b06 0x1e74416837d1936 0x1d3c3a587270ffa 0x110c18083650e92)) (q (w 0x34c06c80e1038a 0x37343d1421d800e 0x17ac535425b84b6 0x11766e689c90887) (w 0x91422e8d691385 0x19dc33a825b1b1e 0x1abc1f2425b86ca 0x2a72241c57f08bb))) (q (q (w 0x14ec47084958bd6 0x96c30bcc3f189e 0x34433b8675043a 0xc0400380d901c2) (w 0xca41538908800f 0x2abc2b381ad06f6 0x14ec465421d88ae 0x1a12dc957129a)) (q (w 0x19d430b40078712 0x9e422e46178cee 0x1be43fc81550afe 0x3a143e887cb1402) (w 0x144c1c5861701c2 0x1c0e283650cd6 0x28043fc848288bb 0x19ac74287d10f96))))) (q (q (q (q (w 0x1a8461f4483838a 0x55413d865f0c16 0xe544444617838a 0x19d42448c8d112a) (w 0x185a35ec0e10cee 0x1f443e686f90fc2 0x19d464d85830d7a 0x81410982150cee)) (q (w 0x1ab4070845d000e 0xf9435783a50746 0x323230bc365038a 0x5545fe827b1942) (w 0x1be44ff87e11946 0x185c40087f70ff6 0x8541f283a3074a 0x38400382050426))) (q (q (w 0x18d230bc1c506ca 0x323431f82d90bfa 0x2b9c36f8c39022a 0x9ec13987a70f56) (w 0x5545fe8c9b0816 0x324c3de8ca3029e 0x27fc39187e10ffa 0x1e6c3ce879f0f42)) (q (w 0x120c28c85150c2e 0x81410982150cd6 0x7141b280e1000e 0x37344e444838602) (w 0x14468545fd93a6 0x245c6f88c090832 0x16ec61f86210c32 0x9bc35285e7109e)))) (q (q (q (w 0x254a30bc20d0402 0x19e433a86170b1a 0x120c00382150cee 0x3abc59889c88c2f) (w 0x1c33a83350c2e 0x16ba003c48308ba 0xcec3b68a030bc6 0x19a475789e108bb)) (q (w 0x85422e4483866a 0x344241839513a2 0x2cc425a84b70806 0xd9433b86750cd2) (w 0x4c222ec00709ae 0x238446d84838846 0x120c4f3461784b6 0x96c30b853b13aa))) (q (q (w 0x115c29384408907 0x1a9422e838b0906 0x15a433b86790cea 0x117600384df09ae) (w 0x1174241c1cb1391 0x19d400384d709be 0x19d41ca89da800f 0x11760038677139e)) (q (w 0x1b54341838b12e9 0x110a30bc5350cea 0x8542f1874d048a 0x278a221c0e106ca) (w 0x272c22186359b52 0xc041c588e30a5e 0x117430b89d513ce 0x2752221c6770cea)))))) (q (q (q (q (q (w 0x236a22ec9dd09ce 0x2fe427385350716 0x110c22e80070cee 0x2cb2221c0070cee) (w 0x19dc1ca89cf0daa 0x13dc4e74617800e 0x1c30b84e90cee 0x34407085fc8c2f)) (q (w 0x1ab61be83de8bfb 0xcec3b68a031891 0x176c1b28669042a 0x276c4e986d5178e) (w 0x19dc30b85fd000e 0x2c0c4f045fd8cea 0x185c4ed86d50bfa 0x17f622180070cea))) (q (q (w 0x18d230bc62f1a99 0x38413b4635842a 0x36ec2d746af81a2 0x17ac4f185e31432) (w 0x1bd450184231b52 0x18d4357833b0eda 0x27544f3845d0602 0x19d433484430bfa)) (q (w 0x1e00383650cee 0x3b7a221c5e30b59 0xe544be445d8dae 0x19dc33a85fd9306) (w 0x11743e04007800e 0x279a22ec0070cee 0x11744e986359ade 0x1e33b8675000e)))) (q (q (q (w 0x274a22ec4031409 0x1c1ca88fb1bf2 0x279a357c6750cee 0x35544e946bd8dae) (w 0x1c4600389010cee 0x3022357c6750d5e 0xe40c5473398a6 0x19dc5d64741807a)) (q (w 0x25f2003c6af000e 0x1c2f68a990b1a 0x1e35784e90cee 0x13a43b4c67713a9) (w 0x274a003c0070d5e 0x1c38847a389d2 0x13a44a740078cea 0x1c33c86af0cee))) (q (q (w 0x3841b18b14800f 0x1c461c283de8d5f 0x187446347c1919e 0x1a7475f852311ae) (w 0x238a3f2c69f1506 0x17fc1ef48239bf6 0x220655889848bff 0x22d64ab867f13a9)) (q (w 0x6140c6850d02e9 0x14ac30e8e6082eb 0x250c33f897c8a1b 0x232c33e88e091ef) (w 0x250c33e89829297 0x28604e80a092c7 0x78a1dcc09d0771 0x27455b41e3813a))))) (q (q (q (q (w 0x25e604e8acc92eb 0x2dd24c4c09d1509 0x27400e49ad813a 0x26c604e8b38803b) (w 0x4a00dc09d0035 0x2745164013813a 0x26f604e8e709373 0x375a0ccc09d0331)) (q (w 0x2746e34a05813a 0x28f604e8c20945b 0xcca531c09d14fd 0x2745764333813a) (w 0x29fe04e8de894d7 0x3a4a143c09d050d 0x27474a4a81813a 0x2ade04e8b6e950b))) (q (q (w 0x3b0a566c09d1d71 0x36f4266409d813a 0x2cc6198801e95db 0x239a59ac5130b01) (w 0x279a59ccb71170a 0x19ec4a74b438cf6 0x2d0e5a189d496df 0x2dd64aa867f13a5)) (q (w 0x27825b7c67d16dd 0x273a5d6c9d10cf6 0x23ea5e2c9db0cf6 0x2dd25e3c9010cf6) (w 0x14dc5f54b6f96de 0x278433e895296eb 0x308633e88ea97f3 0x272261fc4031d39)))) (q (q (q (w 0x255a624c94d0cfa 0x2f12627c9e70cfa 0x270a5e2c4e909ee 0x254264bc9c90cf6) (w 0x272a685c9db0cfa 0x17fa6ddc9cd0d92 0x1b243688dbd8652 0x27ac2c68bf09b8f)) (q (w 0x27726e3cdc7000e 0x27aa6ebc6c90d9e 0x275a591cdd71646 0x19f433f89e9072a) (w 0x1e0038dc712b2 0x1b2445a8395189d 0x277a003cdc7000e 0x371e74486db0da2))) (q (q (w 0x37a6295861d18e9 0x211a6f8c0071dbd 0x37ee34f861d0a56 0x3602738c0071a75) (w 0x2f1c07084a9042a 0x13a43358c97175a 0x1a7c289868709ae 0x39c460385f7000e)) (q (w 0x2eb60038df10d0a 0x2f1a64bc5f71209 0x2eb41b2804f09d2 0x37c400386870272) (w 0x1a1c2748b42975b 0x1e5d68df1000e 0x156a5d6ca3d1371 0x364c54847eb8fd6)))))))) (q (q (q (q (q (q (q (w 0x13402884d0978f 0x37c60278e009b27 0x23b2610cc211201 0x30d448648ed86fa) (w 0x14dc30f869a9ce3 0x74009881c9d13 0x741ff4e938036 0x7a74ac4590036)) (q (w 0x3ae600d8013003a 0x4c00d801d103d 0xc6e196831a9d7b 0x3b0e29b85271cc1) (w 0x7a2762c52b0d3d 0x61c0c5819d0162 0x2842b184ce8163 0x126420484409d97))) (q (q (w 0xdcc14a82be9dab 0x14ac29e8c229daf 0x25ec1be89649db3 0x257e1be895e9db7) (w 0x233276ec6cd178d 0x1f063e0838b06fa 0x174e2ec883b0ba5 0x22e241dc6cb0d7d)) (q (w 0x1c4618677072a 0x139451b831a919b 0x28de27e81ca89cb 0x16344c148cd919a) (w 0xdf419489709dc7 0x19d4774c9871dcb 0x2742466c8cd1dc6 0xca44554ee3842a)))) (q (q (q (w 0x14344914eeb86fa 0x1a7c541869d11ca 0x3bb600388c08a1b 0x22a2272c12f09c9) (w 0x253a777c8c30cf2 0x2d5e5ab86790cee 0x17ac0038eef1626 0x19d433c89549627)) (q (w 0x23345898b5996b2 0x35045398eec919b 0x22fa589c5eb119a 0x34e2778c8b90cf6) (w 0x1c7788ef389fa 0x13b469c4b439686 0x2d0c0038eeb1deb 0x3bd46de4eeb9b7a))) (q (q (w 0x2c4c5a18eeb115a 0x2f3a5a1c8cd000e 0x34e47764bcf8bee 0x22a433f88b909d2) (w 0x2acc45a4dbd800e 0x36f427e8b6f0bd6 0x17fc1978cf8916b 0x36f427685eb1566)) (q (w 0x23345a188b50846 0x163c3648c4e9dd7 0x255412486de9ddb 0x1742e386fb1336) (w 0x197c06b80e7008e 0xcec6c7828515c2 0x201c3b88751105a 0x342c2d68301101a))))) (q (q (q (q (w 0x3afc2ed860b1892 0x1b24559869d158e 0x19a41c58c4f1296 0x3bb45fc8215000e) (w 0x22d46de84ed12c6 0x3bac61088cd1bfe 0x187475c45c79686 0x37a447346699236)) (q (w 0x7440a48b5918a 0x282466c0130036 0x6c418494b83aa 0x2c4c6aa8b6e92c7) (w 0x2a9a2e3cb430b8e 0x3dc65d4aa7845e 0x1da63b489ea9627 0x273a5a1c6d10dae))) (q (q (w 0x2d0a5fcc9df0cee 0x279a5a1c5c7072a 0x1b5c5a189eb0cea 0x3bc22e3c5c70da2) (w 0x2c240038edf1616 0x74405040078b8e 0x29fc14845c783be 0x7540ad4a7f84c6)) (q (w 0x258a030c0f700c2 0x24fa4b1c013003a 0x2b125a1c0071d52 0x12145a94ac5820e) (w 0xcc253843b0f96 0x20f2019c66b0806 0x207a5a9c0eb01ee 0x38e2610c0eb01ee)))) (q (q (q (w 0x18cc5614c498226 0x30345108aac989f 0x23b44744cbb8a9e 0x342e2ff893c91db) (w 0x20826dec1b50afd 0x2f4c493495f92be 0x2ac449e4abb9576 0x2f4e03d883c9563)) (q (w 0x1b841fc8a0f131d 0x11dc58b4a0f9466 0x37a62a78d3e962f 0x1ecc3a14e39962e) (w 0x1acc31785d28e87 0x3a22e9c54f04c6 0xca44ad40c18182 0x174c754c6930f67))) (q (q (w 0x2dea2e9c97d1466 0x275276fc51b01ca 0x3bb635c8eeb8a9e 0x61277ac237003d) (w 0x61a77bc175034a 0xe344644ef98a56 0x132277ec9071df7 0x3982264c0450092)) (q (w 0x7340c24eff8a7a 0x263c2a784c29e03 0xa12781c3f907f6 0xf742bf4f059ba6) (w 0x72605581c89e0f 0x172a755c7351d55 0x2ffa784c66d0d4e 0x190635a86410c7a)))))) (q (q (q (q (q (w 0x13563378cb309a9 0x23224a5c1cd1295 0x3592659c38106fa 0x28bc35c4d6581ca) (w 0xc6e18d8b189e17 0x2e2a652c54d1949 0xbdc7824b8b835e 0x3c060b68f0085ef)) (q (w 0x30b64938c2d1269 0x2dd2782c1970989 0x286c7484b758a4e 0x5840d7837d1d36) (w 0xf7c21686930736 0x1a2409783291632 0x24e42c98734885b 0x30b424788530be2))) (q (q (w 0x1a4c1be8933126a 0xe2c46c4a1b87be 0x1a241948a1a9e1b 0x286c2c6893a9437) (w 0x1f7c597442d885a 0x17c442b89391437 0x2c641ef841d0a0e 0x3c3e49d86890652)) (q (w 0xf7c616869318d9 0x17c449c85930652 0x24cc7878935091e 0x1a2421683611276) (w 0x10b627e86890bd6 0x17c442b8a1b11fd 0x2c641ef841d0a0e 0x3c3e48086890652)))) (q (q (q (w 0xf7c3498c6d0a0d 0x17c447f85930652 0x240478788fb091e 0x10b42f588f90d12) (w 0x2162216c4fd0d12 0x28946594f0f8dee 0xf7c3498a390c16 0x24d474d854f0652)) (q (w 0x13942f5858d1276 0x28e62168a7309fa 0x182c32c8b350d41 0x30fe2428c3e966b) (w 0x23b2788c38b1189 0x1b7451c8f138652 0x319a216c42d1426 0x2cbc40988550c0e))) (q (q (w 0x28e60978b19083a 0x164c51c8c7112f9 0x260c31b85f11302 0x1a4c2f584fd0d12) (w 0x10b44bd832912b6 0x1f0251cc4fd0d12 0x29ec6b3860b144a 0x256c3498c6710a6)) (q (w 0x17c44c082150652 0x1a2449488ef1306 0x28e4272897d0a9e 0x1a242f5842d09fa) (w 0x284a216cea509fa 0x136451a4a398dba 0x10b6190842c946b 0x24dc1be832912d1))))) (q (q (q (q (w 0x25a2216c42d12fe 0xc8421649698702 0x26d64da84c4885b 0x10b627e8a770859) (w 0x28cc2e5866d18cd 0x8ec5894b19941a 0x30fc2c24b13882a 0x1b844ff87f5094e)) (q (w 0xdf44b84c3f8faa 0x10b4774893e98e3 0xc943ff442d8642 0x3c561c089709dd3) (w 0x24fa78bc2c90141 0xe6c4a04f199dca 0x8f441749418742 0x3c7650487d29e37))) (q (q (w 0x370278fc4070b5d 0x3c861a4834b0242 0x1752791c5b50d39 0x5cc77c41f983f2) (w 0xf4e0cf83d29df3 0x245a39dc73b0841 0x259441e837f046e 0xc9c19f8323064a)) (q (w 0x15fc0e4857c9e4b 0x11412b87c48393 0x3c6e1148f1a8f8b 0x3c9e0228047068d) (w 0x2f02767c1b51d9d 0x1a4c71d4bc1837e 0x12a42498e789e53 0x2aa2795c0e50676)))) (q (q (q (w 0x18dc35c4aa98bd2 0x3cbe05485849e5b 0x2bd2589c0651625 0x3dc4e04af5848a) (w 0x17ec202862c9383 0x16bc2e685cb1e5a 0x29ec3ef88551866 0x164c3ba87790eee)) (q (w 0xe8412885df0fa6 0x3cc625185ae8bf7 0xd246f48af50d71 0x153c50486e11466) (w 0x8f440e4af589b2 0x44c1a54f338452 0x3cde5b4834a9e6b 0x10e278fc2171e3d))) (q (q (w 0x111279cca75007e 0x1a9c7414f3b9d9e 0x15c05746a78d1e 0x2be2a78a3480af) (w 0x39c2528ccd0b5d 0x28d610a8b4901ae 0x2bca5d3c251174d 0x20bc76c823b00f6)) (q (w 0x188419783310d42 0x24241be83df1d07 0xc9c78d4f3d8712 0x249278dc0f9067e) (w 0x3cf64ab8f1b1e7a 0x3cfe74183891211 0x3cf27a0c3231249 0x6bc2284f3d885a))))))) (q (q (q (q (q (q (w 0x1c1a228c0f70afe 0x18ec0e38c7f036a 0x1adc35c83e50d22 0x1fdc5198a0114f6) (w 0x20ba7a1c7f51002 0x3d1619784510662 0x308c0b989c11091 0x144c35086250c3a)) (q (w 0xc042f18f431e8a 0x8541be890907be 0x25244a288710712 0x8dc6124f4590e6) (w 0xcfc1918cc707be 0x3d144928c2581f2 0x370c2404f4592ae 0x1a82240c5e30c26))) (q (q (w 0xad615382b51db2 0x10742118b2f12a9 0x1aa439a4f47899a 0x14245e58ccd0cc6) (w 0x10415a837b02ca 0x20bc201840500f6 0x1284029832f094e 0x318406880d701ce)) (q (w 0x1f8419d8a191212 0x1d441c489ff14f6 0x20043fb87fb0ee2 0x25144388f070fea) (w 0xcc41d183a51292 0x25042f18301072e 0x31844d442b5842a 0x1d4453d87fd1432)))) (q (q (q (w 0x156441a882b1066 0x146428a86a10c16 0x21c410a82b50a26 0xe8c1d28949128a) (w 0x25047a085e30602 0x3cf44a98f4512ae 0x286215ac4fd085a 0x28043a883e51da6)) (q (w 0x3cc419d46a98602 0x29ec4fc86b70cda 0xf942bd870e9067 0x178c1808a010d52) (w 0xf942028f3a8e1f 0x1a4431d879b0b5e 0x1adc35c88330cda 0x1c3c406885b18c2))) (q (q (w 0x26a601083010bc6 0xcc44a9882f042a 0x24241ef8e83065e 0x21c409c838906fa) (w 0x2502769c949128a 0x1a4441b4f319e7e 0x18443768803088a 0x3a9c12585af0c1a)) (q (w 0x128c1ca89550b26 0x363c19d80d70936 0x251443887710ea2 0x126e2f182151292) (w 0x2abc10e8ed91381 0x8424d88191e8e 0xe24484832f105e 0xcc41808f3112a6))))) (q (q (q (q (w 0x30944928ed31282 0xad45aa84d9129e 0x201210ec4fd085a 0x876216821d184a) (w 0x93c15ac39512a9 0x4e43a886a91b1e 0x126e180894910e2 0x1ebc20f8b2f0569)) (q (w 0x126c406881918fe 0x20bc10a85e30042 0x2424741832f12a6 0x2df44a489450712) (w 0x356224dc6ad129e 0x25542c98c130912 0x178c266841d0846 0x1ac41808f3112a6))) (q (q (w 0x25244a288710936 0x309449285490a9a 0x10b45aa854f129e 0xad224dc4fd043a) (w 0x1a4c484861318aa 0xc041ef8941046e 0xcfc4a98323198e 0x1a242ed80f91e36)) (q (w 0x153c4a7849b100a 0x10b44a688cb043a 0x215435c421d89fa 0xd2415ac6370eee) (w 0xe245498b89123e 0x4a24dc35b0742 0x14f403d823b15e6 0x1f4a5c4cc350a56)))) (q (q (q (w 0x2a4c40e82b5856a 0xe8424d832f1712 0xe5448f449b86b6 0xe2459c891d0bf6) (w 0x288c79b45fb86b6 0xa9c304862f0d72 0x14ac55780130c3a 0x1ec0c681850a7a)) (q (w 0x27e453d8a349447 0x3a0e1ca89e09827 0x189430e81730025 0x114428986a11382) (w 0x3b4e1ca881c88a3 0x20045048cbf0d51 0x3b4c01084510fea 0x4e419783311d06))) (q (q (w 0x3c6e1d0835b056a 0x36ba4dbc395136d 0x10c02388910bc6 0x26dc78d8891808a) (w 0xd6c1d08301056a 0x17ee198849b0bf6 0x10140da81c71b19 0x1e6c2d783e507ee)) (q (w 0x1ae4419866d0d22 0x1c3c406885b0d6e 0x3b4c10a85e30042 0xcbc19881391d06) (w 0xd6c15a89b70602 0xe8418088910742 0xcc424d85fb06b6 0x56c08982568937)))))) (q (q (q (q (q (w 0x8407b80651e42 0x224619787968bf7 0x8fc0c38699109d 0x224400c80eb02e2) (w 0x6bc0da81c70bf6 0x295c57a879907ca 0x246418082b5123e 0xe2419a890f1226)) (q (w 0x20722fdc35b0742 0xad42f8840119f2 0x17ec1978b890662 0x207a2fdc35b0742) (w 0x2464589832f0662 0x126c1c485fb09b2 0x2e7a2fdc42d09fa 0x9341248d0f1ba6))) (q (q (w 0x363c50c8b4913e2 0x21d43a5876b0eee 0xe8418085e31e86 0x2464448c48f06b6) (w 0x243c4348913123a 0x11424dbc3891672 0x207c10a85e31e86 0xd6c1d0898f13a2)) (q (w 0x3c8257ac301065e 0x28044f883e5038e 0x11443fa88011412 0xd6c4cb88150042) (w 0x283c7344997865e 0x178c44883f707fa 0xe8457a8997042a 0x1f1444448918602)))) (q (q (q (w 0x37a451086b88f8b 0x265e23b847b1356 0x1f144cb83311121 0x1f161ad83a1136e) (w 0xcc410a89a9103d 0x22244c789d1065e 0x17ec3e284d91356 0x13f421681390936)) (q (w 0x7aa24dc35b0742 0x18dc35c885b0efa 0xe5449d45fb8742 0x300a448c5fb0f8b) (w 0x16ec34c8d63017a 0x105403285b71d3a 0x16de2f38a5701ee 0x16dc198832f1041))) (q (q (w 0x321c2d949978646 0x178c10886130406 0x10843d787890726 0x201c59e8de90242) (w 0x21d43a58777143e 0x13644cb89390bc6 0x17ec49d8891126a 0x21b4495892f1d36)) (q (w 0x13f41b5849b0646 0x126e10e835b0742 0x5723c4cbab1275 0x136471c489181f2) (w 0x71c4488789126a 0xdf41f281af036a 0x21643ed8a010602 0x44c3e98afb1e4e))))) (q (q (q (q (w 0x1adc42d877d0de2 0xf7c1ad83a10d26 0x126e10e84fd0936 0x18dc2f08777089d) (w 0xc041ad83a10fa6 0xcbc5c4881c889f 0x2e242004891923e 0x2a4c4484997865e)) (q (w 0xd6c1d08f369353 0x2b7c38349b78a92 0x317463f8a190c76 0x29ec37a879910aa) (w 0x1dd43bc8a090eee 0x266c75789b7141f 0x11e474789e1112a 0xe8419a85530a9a))) (q (q (w 0xe54227830106b6 0x13f421683311352 0x2d2244ac44f0712 0x1c6c4fc812501ae) (w 0x20341f28c7f0f36 0x9340ad86a9035e 0x4e432783490226 0x178c10a835b0742)) (q (w 0x178c0328a0f0602 0x845c489d1042a 0xcbc1988c21103e 0x2254444898f1232) (w 0x153423c84fd0602 0xe841c4854f0aa6 0x126c10e86ad06b6 0x178478480ce8d53)))) (q (q (q (w 0x21543bc87df04a2 0x7ac3e2471b8eee 0x1f120f5c323126a 0xc8c49a81eb0e36) (w 0x126c2a7821d0742 0xc420041eb8d52 0xcfc0b18325099a 0x178c61747c581f2)) (q (w 0x21b44958939148e 0x71c2ba86330f8a 0x21541f286b5035e 0x28243bb87e10f32) (w 0x2df460789b70ef2 0x154c2a684790a92 0xe843498be10602 0x274a3e2c3df06b6))) (q (q (w 0xd6c66d87c50396 0x1aa40f583df0a9e 0x7ae10e84fd0936 0xd245a482490181) (w 0x1e643cd8a0913f2 0x288c0d78d3507ca 0xcbc5a9883d0042 0x2a4c4e38389122e)) (q (w 0x262c44281390662 0x24cc15a89c90602 0x3061d0835b0646 0x16dc19783311079) (w 0x6bc5328b488937 0x484124815b01d2 0x4e432783490226 0x1992074c35b0742))))))))) (q (q (q (q (q (q (q (q (w 0x2b7c0da86911b3e 0xf9435b857b049a 0x21d46308d8f050a 0x1bd43f0879910aa) (w 0x1de4504877714f6 0x8403280e90eea 0xcbc1988b53107a 0x126c4e382150bc6)) (q (w 0xad44e480c11386 0xe8427e842d0602 0x269c4c5888506b6 0x8740f583231266) (w 0x113c5c089c88183 0x3042a4854f1386 0x3060f5821d09fa 0xdf449980f91e49))) (q (q (w 0x3060f580c107be 0x3a92074c71b0fa5 0xe5447040c18182 0x17ec0e588e083d7) (w 0x113e060821d09fa 0x7aa24dc0fd18f1 0x236c1ad83a101d2 0x874060844f0a9e)) (q (w 0x18dc62283e48183 0xe0471d41eb8602 0x10b41c58925043b 0x2d3c3368640889f) (w 0x12242438a0d1466 0x154c1f28d2b0f32 0x190631b83010a9e 0x24d2227c44f0181)))) (q (q (q (w 0x44c1ef83230f12 0x1adc057834b0d26 0x1e845048a330ffa 0x6fc18083e50f32) (w 0x17ec1c5835b0742 0x1e6478e84828d53 0xd6c1d086a91782 0xd6c1d080e88907)) (q (w 0x28242a48f368d53 0xe8418083e50f32 0x274a3c4c1bf06b6 0x153c34487890bd6) (w 0x30422784830d52 0x19402040c189fa 0x359c2d582010806 0x1ec47f8e8f0b26))) (q (q (w 0xcc43f880f71712 0xf944768b35065e 0xe2447385c1066a 0x35c5fa444f9bfe) (w 0x4940738b7a8907 0x1bac38e848310fe 0x492354c86511ea 0xcea3c4c48f0926)) (q (w 0x406b8b2f043e 0x1cd2000c125083e 0x37a464c85c51ae6 0x1ce43c4800109b2) (w 0x3b3c37587b50e3a 0x94c22781b5038e 0xe243278d1504aa 0x29ec3ed87fd0fbe))))) (q (q (q (q (w 0x215c50087710efa 0x1ae442d885310b2 0x23c447a81390c6e 0x37fc47583a110ca) (w 0x49606088f9085a 0xcc42d6899711fd 0x239c32883390bae 0xf9425482450c5e)) (q (w 0x29ec68a86b90712 0x28245198a0113fe 0x20043fb896707be 0x19b433786930fea) (w 0x23ac1d08a530afe 0xc1471c444f9bfe 0x17161f28c1f12ba 0x1ae42c184891b19))) (q (q (w 0x1e643d08a330ffa 0x2eac47d81230b8a 0x2194478864f0226 0xf922e2c9010742) (w 0x1e6442a878998ca 0x1dec50487770ffa 0x113c28c85150b8a 0x37fc47583a10bd6)) (q (w 0x221c327444f9202 0x215461d86b88b8b 0x17ac21185c50eee 0x23ac1d0844f07a2) (w 0x240447c842d1bfe 0x3632227c0c1024a 0x1f1635c86b70d22 0x1f6c2538b771bd1)))) (q (q (q (w 0x1f14429885913fe 0x123c64c857d090a 0x37a468b8420910f 0x37a244ac6e11466) (w 0x1f1442c87db1642 0x23ec44a87f51932 0x23d468a85c5048a 0x17ac1d0886511e2)) (q (w 0x32643e248959202 0x1dec3bb87fd10aa 0xe8443288f1112a 0x1c040148074912b) (w 0x101423187050b62 0x1f1431d866d0c22 0x21541c486b90d6e 0x23fc3ba877714f6))) (q (q (w 0x15e42bd8a930b8a 0x6d40e3889507a2 0x37fc0928901089e 0x23e443288f111ea) (w 0x231421688eb0742 0x8dc64240298182 0x4961ef83250fe2 0x3e4191833f064e)) (q (w 0x304462802911d2 0x36346b986b48053 0x61c4800087a3 0x113e47d8b690c9d) (w 0x2e2420f8b2f11fd 0xcbc37587f10f62 0x307c47388ed060a 0x1f7c3cc838907ca)))))) (q (q (q (q (q (w 0x240422787791412 0xcd41d0886511ea 0x37fc5be8553072a 0x23ac2a4854f11f6) (w 0x28343b88000889f 0x1c7439c87c70fa2 0x3b3c37586a90f6a 0x193c68a825504a6)) (q (w 0x153c2a9886511ea 0x62b78573038e 0x23fc74784050d4d 0x129c19787f11712) (w 0x239c336866f07be 0x21541c480cf0a0e 0x1de43bb89ff0fbe 0xe8448080010eea))) (q (q (w 0x113c1ca856f0ae6 0x23ac47c81391bfe 0x15242a788fb16fa 0xc8c092833e8003) (w 0x2df400088e901f2 0xa42a4854f11f6 0x304462842d09fa 0x294a000c4fd16aa)) (q (w 0xa628d81bf1e52 0x41c5821d11d1 0xad458f40018182 0x3064a188ef1bfe) (w 0x2c7a092c2570695 0x250c2a7897d01d2 0x304129cdff11de 0x1ae2060c001085a)))) (q (q (q (w 0x1754317841d175e 0x1ae212ac5eb17ae 0x1f6c42a8de9188e 0x9141a4877b0eee) (w 0x17ac24784d904aa 0x25ec47782b51306 0x3044be89431bfe 0x306000842d04a6)) (q (w 0x184c2f58c551305 0x8f44868cad1302 0x1a2441385db046e 0xc9c4ad83250d26) (w 0x24a407c8323067e 0x23bc27e88cf0182 0x24544c042538002 0x1f7c2f58c0f1306))) (q (q (w 0x256c34986b710ae 0x221a12ac6890646 0x48c0de89810be2 0x1f7c556857f122a) (w 0x216442b87db0ffa 0x21e44b9898315ca 0x25f40e584d90a36 0x6f6216894304aa)) (q (w 0x1f7c269841d0b9d 0x30441a888570226 0x152412886370e36 0xc8c2ed895b163e) (w 0x6f42a7897d0d12 0x13f412980c11252 0x25ec477842d1286 0x3a415a40c18002))))) (q (q (q (q (w 0x94e31b8b18837b 0x7242448f2b0dd5 0x1fd43e387670afa 0x319c20f8d4684ab) (w 0x121c3758d730f62 0x16fa15ac6370912 0x2fc2f88827082a 0x2d241008e791302)) (q (w 0xd4643c89730676 0x1cc41a88b5d1669 0xc0c19786eb0e0a 0xad456c86630c16) (w 0x94c3b387f51052 0x25dc12886370bc2 0x2c7c15ac87912e6 0x23bc40283b10766))) (q (q (w 0xeac4ad83231252 0x25ec060842d1286 0x2d221a8c4bf0002 0x1dc453d844f8942) (w 0x206440887df0ce6 0x260410a89150b26 0xe544c185e1181e 0x24a447783510d56)) (q (w 0x250c1d5895b0646 0x44bd80c1085a 0x182c656855886a3 0x28d44c086a1186a) (w 0x95464c85130a2a 0x1d9c3fa88031052 0x25dc12885e104a6 0x13642a7887912e6)))) (q (q (q (w 0x302430c884e88c7 0x1002250c5e703f2 0x233c19885b7065e 0x24a4250841d1aca) (w 0x25f426c842d0646 0xc0c13f45b192f6 0x37a43a88343162e 0x7243708801155a)) (q (w 0x153c1d883b304aa 0xc0c58b41c989b2 0x1f544158de90ab2 0x1454350860b1826) (w 0x25dc0e485130a32 0x118c26c887912e6 0x178c10a83b30762 0x3947518ede8393))) (q (q (w 0x260c2d889810392 0xecc27e813908c6 0x24a447788050762 0x250c1d5895b0646) (w 0x13642a780c1085a 0x44bd835112fa 0x29ec22787348003 0x177c2c9821513f2)) (q (w 0x13f40008b548183 0x72679a8aa08003 0x232a12ac43f099d 0xfc57943518716) (w 0xcc440d80398072 0xcbc6e684b90812 0x3bc07f881a887f 0x2b1c463832f087e))))))) (q (q (q (q (q (q (w 0x2b1c1c4838b0f82 0xf9221fc4fd0002 0x113e46481bf1d36 0x282478e81c91275) (w 0x24941d0844f0f32 0x13f4563842d087e 0xc941ff443f8002 0x12e419f8327007e)) (q (w 0x10fa231cd930202 0x13f42168463100a 0x2bac40d443f8002 0x2b1c1c5832f0662) (w 0x16c600084fd0d5a 0x1eec372807300ad 0x2f2c2c0851d1b1a 0xc0412481210246))) (q (q (w 0xd2c34786910c76 0x1ff41d386b90692 0x1e840df8a091466 0x113c46487990f3e) (w 0x24bc2a783a1158e 0x24d4492886d1256 0x309446540578646 0xdfc46340738702)) (q (w 0x8dc40d444f8702 0x404192833f064e 0x2b1c22783811192 0x10b42d8805707be) (w 0x15e21f800109fa 0x2014191807307bd 0x15e216805706b6 0x2312039cac71e21)))) (q (q (q (w 0xc8c1ef8381158e 0x427e807311d2 0x15e27e8b5500ae 0x209a039ca390001) (w 0x243425c83310072 0x2b1c467832f071e 0x14dc5f584631252 0xd2a01ccdcd0a4e)) (q (w 0x10fe5048a3316ce 0x24a456380390f81 0x15c27e800108c6 0x209c19787c08073) (w 0x2b1c01c80ef01fe 0x13f400084631252 0xcc4413403980ae 0x209a077c32f15d6))) (q (q (w 0x3bc3e040ff865e 0x15c27e8001158e 0x2b94517891481df 0x12e44c184111302) (w 0xc8c4ad83ab0202 0x24a451b842d1286 0x13f401c897d01de 0x1cc000805711de)) (q (w 0xe607485fa8003 0x33241938ef5067d 0x1ce53d85ae80af 0xe61ad83a10071) (w 0x13f401c81cb13b5 0x25fc47e842d12a2 0xc9c67540018002 0x3be1848e7c81d3))))) (q (q (q (q (w 0x4da227ca770001 0x3dc6ee815f1aaa 0x13f4227451d80c6 0x16c631b8c14889f) (w 0x16de23d84790d71 0x34722fdc0d719ad 0x2b42c2467381ce 0x27d2353c1c707ca)) (q (w 0x285c25746a98596 0x1aae07384070ce6 0xf942c282cf13e9 0x1c062a98dbc8d5b) (w 0x39c2038ab50ce5 0xf9435485848e37 0x1cc60f682588d53 0x270239cc6190b71))) (q (q (w 0x236a3bbc1730a56 0x35544be48879aaa 0x1f2c6ca84a6912b 0xc4403f495d900e) (w 0x18741538af30582 0x265e30c8b6480ff 0x28ea4d4c5f315dd 0x26de31b8a0d1466)) (q (w 0x151a4d4c0111351 0x283e1a182490e76 0xd240da81c71b81 0xd54500877d07ca) (w 0x288628a8a34942f 0x1f4c1a58bb113d1 0x2b7c0ca8dc09447 0x1e64142827f07ca)))) (q (q (q (w 0x288c3bc8a090dea 0x35c50b880108a2 0xd544df89a31692 0x178c18089df0042) (w 0x6565c489e5042a 0xa141f281131715 0x282437a879d0696 0x6543b3876d0ed6)) (q (w 0x178c18080f706aa 0x6565c489e5042a 0x288e3db839513d1 0x30428286970fd5) (w 0x3184228839513d2 0x1d243a78a7b0ffa 0x178c4e6895913be 0x2e244f28905042a))) (q (q (w 0xe7c51184bf12e2 0x256427e8355032a 0x241410a89cd0602 0x3064b88b8913ca) (w 0x1d343a484a300e5 0x27a412885930f6e 0x25641aa80c1072a 0x8544e685e30602)) (q (w 0x25c45c489e5120a 0x30675887d280e7 0x2841648bcb0c85 0x44c0ad8061039a) (w 0x1ebc41284210a8e 0x11442a8854b18fe 0x203441a8c6100ca 0x35c50b87dd1002)))))) (q (q (q (q (q (w 0x26fc4d1889d1692 0x178c07b8021113e 0xc0410a80c109b2 0x1861aa8b8913ca) (w 0xa140908adf1b81 0x1e741a5834913e2 0x1db43b58a090dea 0x26fc4d180610ece)) (q (w 0x178c180802106aa 0x1865c489e5042a 0xd345b584c108a1 0x1d3c5048a0d0ffa) (w 0x65612887b70e8e 0x30fc53d85191441 0x209432144c18faa 0x14162a58c7f1796))) (q (q (w 0x1ff44168c6108a2 0x1d243a7874b14f6 0x283c13f445189b2 0x1940ca84c108a2) (w 0x268c44e8b4901ae 0x8542f18021137e 0x123c26c8b8913ca 0x1414262419593ae)) (q (w 0x9fc3db8c610686 0x1b8437a8a030fc2 0xf740ca87670eda 0x123c030839f073a) (w 0x85403989d709b2 0x147448283010bc6 0x1ffc5c489e509fa 0x248c4b8832f0662)))) (q (q (q (w 0xe2c1c4837d11ca 0x277c4df89a3113a 0x10b44ac898706aa 0x39ba030c44f139a) (w 0x2b1c472407384a2 0x18427a89870716 0x3f43ff4061889e 0x8dc595419581da)) (q (w 0xcfc4b883250ffe 0x10b619380f90646 0x3c52228c23d067d 0x24fc21688e50646) (w 0x27ac227898700c2 0x7142c24061889e 0x10b6202845b116e 0x1a442a68f070d6d))) (q (q (w 0x2214357885c889f 0x1ef4457445b808a 0xfee1fd83f71316 0x20c430e82a716fd) (w 0x14f4295833112c6 0x1ea420544c1865e 0xa8c30e82c28a0b 0x147629e852b108e)) (q (w 0x1ee2321c7010d51 0x169437e88370d1e 0x2d2a34bc7bd00be 0x1ea601286a983da) (w 0x1fae0aa8d9707c9 0x2096337868f15c5 0x17a442c6ad0d69 0x3a7a44fc6e30dfa))))) (q (q (q (q (w 0x307c50a805f022a 0x55458a821b0416 0x71426f836301c2 0x28cc6f98696941f) (w 0xd8c0aa8a0f0f32 0x86c26f80e1038a 0x1e743fc87888d2f 0x1e2638f87231466)) (q (w 0xf941658adf07a1 0x1c9c3ce834902aa 0x1dbc3b58a091466 0xf92507c3a10ece) (w 0x216c500877d16be 0x1a3c1d0863f0d6a 0x1ad431e82588c7f 0x1a3c5048a330692))) (q (q (w 0x288656f81548c7b 0x3a14380866f1109 0x38462f81c506c6 0x2a41028a149447) (w 0x9474285850c4e 0x16c1028c8c8153 0x28be01280e1042a 0x1eac02e8a190815)) (q (w 0x129c3dc87bb0dfa 0x363435a866f0d1e 0x113c3808585090e 0x28cc4ff874b0ffa) (w 0x1e643cd879d0f42 0x16123d5c30107ca 0x310a51ac70113ea 0x20042c24a398602)))) (q (q (q (w 0xc043d58a170912 0xdea3d5c0d701ce 0x1e415b81e9033e 0xade0b98ef90316) (w 0x1a84312861d12c6 0x13043d588a2942f 0x22cc0688a170a26 0xe2c450885d115e)) (q (w 0xf423d5c389114a 0x190c2a98a3b8a32 0x307c1f2830518ca 0x1ff43ce834918be) (w 0x1dac5048a330dee 0x1eac19d87670ede 0x22bc459858d1152 0x1841be83df10ba))) (q (q (w 0x1d2c02e8cb88c87 0x111462e86fd0dda 0x1eae2f18d8d0f72 0x1844332895d1059) (w 0x363a216c42d090e 0x1bb442d82470ea2 0x91e52384450f56 0x113c248871510b1)) (q (w 0x10b412386910a9a 0x178c42e88af1166 0x15d461782468e2b 0x1fec7a185090fc2) (w 0x178c0b287150fea 0x2e2403d88bd030a 0xcc445185f91062 0x144c29e84c112c6)))))))) (q (q (q (q (q (q (w 0x39c06b8a171df2 0x217445788b301a2 0x22841c488a5065e 0x71c0da81af0716) (w 0xcc4418416587c6 0x15d61978b89048f 0x16bc2a686111999 0x28cc53d88330b66)) (q (w 0xf9425187990f36 0x217445788b30c86 0xc0406b80e7066e 0x285c26088a30bc6) (w 0xf7c2ba88bd01a2 0x22841c488a506fa 0x1f1238ac0610716 0x216c2d987ab8c22))) (q (q (w 0x128c2b9870f101a 0x1c540da81c702ca 0x285c26088a30bc6 0x22cc068833701ce) (w 0x15d445e885d115e 0xe24452837d07be 0x39e030838b1142 0x135c51c8a771145)) (q (w 0x59607380610c86 0x113c3e28d8d1705 0x1fdc4158853085a 0x6d442e88af1882) (w 0x91a19bc3e3038e 0x258c0b9818900f6 0xcbc35086250c3a 0x216c3d58664848f)))) (q (q (q (w 0x15cc2bd870f106a 0x20c42f18021066e 0x144c26083311146 0x6d40e383e3048e) (w 0x22bc4598165035e 0x15d445e832f10ba 0xe24452837d07be 0x39c030838b1142)) (q (w 0x59631286a081cf 0x37cc25441b58a7a 0x1e643cd8a3313fe 0x1f2c3fc8a34866f) (w 0x10b627f8df30952 0x1ff424187010dcd 0x10b4429885913fe 0xcdc60f83e5060a))) (q (q (w 0x2d45dd88b8866f 0x22fc21081e91bd2 0x363431b87af031e 0x199432f87b9090a) (w 0x100c2d38ae118b6 0x27fc3f08df30956 0x1e6c3cf86e11466 0x22bc45983e50f32)) (q (w 0x10b627f81af10ba 0x63c0f480b50525 0x346445f85ed07a2 0xbb442e88af1166) (w 0x1c5a227c2f3060a 0x35cc5238d8d0b2a 0x7a405a8dce8947 0x113c42984a3031e))))) (q (q (q (q (w 0xc1417982bf052a 0xcdc28c842d05da 0x229442e88af1166 0x6bc10d820b0402) (w 0x5ec4b18e0d09fe 0x91c305861d02fe 0x2e5c26086a1142e 0x15d445e80e70672)) (q (w 0xdf41ef81b51be2 0xe2c4508389114a 0xca445440b580c2 0xdf41ef80b50742) (w 0x1bb462740b580c2 0x14f4295896281cf 0x91e2a98d8c82f7 0xcde38086270951))) (q (q (w 0x342444883951231 0x197c31d86370662 0xcdc28986a10c16 0x244c48784df0682) (w 0xce44d089088673 0xcec5c2820504f6 0x2c540aa8bfd00b2 0x27fc39187e10ffa)) (q (w 0x1e7c3d08a0913f2 0x28c43cc879b0f3a 0x137c07083630602 0x243c0e2837d07be) (w 0x310219cc3891226 0x2f8a216c0e106c6 0x31942a983d113ea 0x113e60f83e5194a)))) (q (q (q (w 0x243c3cd87f710a6 0x3192260c91310d2 0x307c1f283d10aa6 0xbcc2b68c628ae7) (w 0x33c211891e8aeb 0x137c254866f09aa 0xf442ba87c489ab 0x1d1439845759b1a)) (q (w 0x18cc5048ac30692 0xf9463187990c6e 0x15d404283050912 0x144c28c86a10c16) (w 0x27fc19d8c5f09aa 0x244c434890f13f2 0xd8c72889190236 0x137c0e28a490226))) (q (q (w 0x288426044d581c2 0x71426f879b0e42 0xd2405387a88983 0x15ee60f83e502aa) (w 0x216c50086f90efa 0x13044fc84d50676 0xce42c689091492 0x71426f80e106c6)) (q (w 0xce61c48913121e 0x15d432f811501cd 0x144c28c86a10c16 0x2c540aa833704f6) (w 0x1e8439187e10ffa 0x814518879d0f3e 0x7141b183010426 0x137c0708c5f0b6e)))))) (q (q (q (q (w 0x5cc3c4869681cf 0x1464243858484f7 0x113a26ac5730983 0x2a2227c79b0fee) (w 0x71426f8c9b0e02 0x190e0b986968153 0x39c5188a0b1341 0x84e2db83010426)) (q (w 0x1adc0aa85531429 0x2004337802d0df2 0x38451184a9095e 0xd8c60f85b709be) (w 0x9ec6114697838a 0xf444a9861d0aa6 0x144c28c8c350d42 0x7141b18c1f0d2e))) (q (q (w 0x137c0708c5f0b6e 0x18ec16c427b8426 0x2a40f781ed05e6 0x9426f80e1066e) (w 0x18743218c228153 0x146461a86a112a6 0x554054c0a90a26 0x1e8439187fd162a)) (q (w 0xd8c13d879d0f3e 0x38462f85b7038a 0x1a5a13dc21309be 0x7141b18c1f1476) (w 0x137c0708c5f0b6e 0x7b4012889e85b3 0x2824391834902aa 0x46c16c87990f3a)))) (q (q (q (w 0x84c13d8a49022e 0xd8c4fc89ff0676 0x113c0e284df01c2 0x16dc0e284df06c6) (w 0x5541388a1484f7 0xd2460f83e50676 0x282450087710df2 0x292408d87c70fa2)) (q (w 0xd8c00289451926 0x160e284df01c2 0x9c60228a4910e1 0x714138800504f5) (w 0x162db80e109be 0x82c2d385fb0dc9 0x1eec3f485e50676 0x318c33286370c66))) (q (q (w 0x144c28c86a10c16 0x5545fe858500aa 0x1ff41fd8c5f162a 0x27e44ff87230fc2) (w 0x1e6c3ce879f0f42 0x14182848907ca 0x6d41b180610b6e 0x9c41be83df0672)) (w 0x38426f81c50b1a 0x5816a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76775054551657472173531254),(1,8117522257819062239384),(2,285869540395569140281097465781964251170552600452382773),(3,974901),(6,1338767792904755849467804898082820),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(20,30076359562836554577452125031647133725),(25,315817929674921976922263486432884707467296),(28,4686004476107467186217),(39,11342643257),(42,12645524643845),(43,8264956591673061408796),(46,1188963496839159812),(47,1188972292932182020),(48,1144037463540572278),(55,756688309946753156),(57,89464310973526508891873316),(59,869294795788623926),(62,8707786535833684967581),(63,5132031523204453407833167720841348),(71,14942214005766452543494),(78,1139539363417579677),(79,869299193499590809),(80,95668115996806),(84,1949670944370747875990184337612369101878965482043876350973426529441820920407144389172339541141195379110387718),(87,106390158035979087915786269),(88,554663635604186041877978603668),(90,2832539043191397356921042585392824696288223256),(96,255046175757382102974789394468),(97,15237393441090730926099),(101,117658147291287),(103,1720444884832018494),(115,157162760491875959615878796735968525526166892785752616568455561222),(116,819754648990040092),(119,6899870508621260685452),(122,66498890031610684440100996),(127,864793942591307840),(136,7822230225905956069522),(146,2576158202832731638045163674591254),(147,10256777044239291965458),(152,76775054668777454925562039),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(159,8560081978854747472005),(178,139102986543277),(183,9445881514501187780822),(186,56220954281838906400981132),(189,9335106465116410019864),(200,12986944727638819987479),(202,9371761230047717007486),(204,9445881489758753128582),(218,139101979648157),(220,1135035204906491929),(222,38387748668270721989271593),(228,767592647792980293910054502455),(229,1892568),(240,1013416029299327112),(241,1013416030708703366),(243,1008911880453062808),(245,314467903286622320447419916320),(250,8377412629529402403079694978408474),(251,15237465491538748669987),(252,8560329690579020873893),(254,126456052408487),(257,732891937394538163725098360867),(263,540417582215828345356596821566431277760518),(265,19184907286605952101547704679683657901143382581977274676019206),(270,12147236893),(272,292187098716354298092433571910),(284,125906229297196),(291,2576140871672439910656843154849798),(297,124826276879687122061869094),(298,767589927709886165942012411959),(299,770037092184147794407211909142),(300,10847144907794660253730),(301,995395578844594204),(302,6494042136800291741832),(303,1153061709319815390),(307,819750800968704162),(308,1035923583082487970),(309,1035927981128999074),(310,1035927981531652258),(312,3691690728312531033398631869874183),(315,1135028062309236820),(323,9445881489758954430598),(327,127005875314844),(334,1924905700249282630647533445287164345684541810045054222342),(337,65894279507321682803384404),(341,131403183644834),(345,140754468741277),(346,104087806025233544137828918991015206743023371324337674567618469918),(347,344405138247169364188702636183750532333716),(364,157162760902584764567937010776005528802449451284486433493118746630),(369,15436792007),(379,479166756170136186004127616116083961135121),(395,105564995944616),(397,972895729294188676),(399,138554371768492),(409,8634058123377506697396),(412,344394336910551880926384007545855209283609),(423,19607897943394122334503222880940245000),(424,819740898450915381),(440,38387379737915390433820708),(458,1892567),(467,14093884496543493054526),(468,93696104717478324525588505),(476,869299743993495686),(487,864796144299327633),(488,4259615215969683404606217514387188813565919238),(489,9371810785588483047585),(490,11843201542577732378649),(495,1523770),(496,314473646569880363703126909010),(506,89070240825411),(509,12544740816812287483957),(511,887298196832829572),(512,109412279795844),(516,1139539363417989148),(517,1459221259950268420),(525,1026937276964839556),(527,21878194247),(528,21878325319),(530,1008928926708973726),(533,1044962119425327273),(534,15384967399179777507353),(535,8560266639634079228068),(543,8377170021389559996154041455804471),(544,1135035763789561884),(545,13134568224772870971428),(546,15053020595190753755202),(547,1967609152768379904525398819807257),(548,923326993851793540),(552,125906229297285),(553,986377388634980484),(554,1058434982672908420),(556,128657491853447),(557,84632629477111769116090375),(558,487779811276433495111491682324),(559,12544182333624451440660),(561,972895731307683993),(566,108312365498509),(568,71334482607099957166186636),(569,9335043409769998745644),(574,972865490979594373),(575,127007888580761),(576,484611277894538918147623594982030501584937),(577,12544200349672429494291),(581,7464194160627913785294440037072912),(582,123159329734800),(586,1892565),(589,99517413400709),(592,76776124638487670919970984),(593,38091802667275529839155230196656287907893754331142),(608,12986944725439595782176),(611,846786653429897556466059370521),(612,12618104422856315822087),(618,157163363504351361689290345821093277833413269250490923348465418246),(626,972895731307700377),(636,3285291),(640,12544213862120780636180),(642,1769969634238832644),(643,1720444883556638779),(644,15237582615369187237914),(646,9445877019141319524380),(651,106390158035981287140098077),(654,5131996863301205069927726330249300),(673,1135030266232471708),(675,103367511405016791560798230),(682,2576128491667399616552897576304646),(683,815240603197538328),(684,4103509997918718048664726944687801635594027014),(685,12913288357382577635358),(687,1148541614534877382),(690,139654017663150),(691,1144037465621479582),(697,157163363504351361689290345821093135851594283531656434618109919238),(698,157152063482957049238083788334129961695613945277692600589010206726),(701,131655933514490291572509087638269840200814730963912123259948294164),(710,12281454645),(711,17181745367),(715,99516809453721),(717,255045572327589054522597621764),(724,3791545929739032714090646036776850379340193798),(728,4685936921012739637293),(731,210015244378174),(737,8412530538214551486492),(738,93700274384239558088130615),(739,869290396399902854),(745,68626081048911097480280740300860432448),(765,12544182333623511719955),(766,105559962075200),(767,138551351525429),(768,4605269957576641661647759859619637851299495942),(771,118761685434463),(775,13134563722822712401961),(778,118207701368856),(779,1445786879274057776),(787,25692736069540179337207812),(790,4685950429615417294919),(792,267898183850559459647635643346037609508232057520701444),(794,126458267181158),(798,562195321858393643153910883161212692267042),(799,314472437238061217924671463456),(800,95043462200158909539878455688036800721237415624441862),(805,131407344877742),(806,1004400035360940166),(807,11437553318590484504598),(819,15436816583),(820,76473302856242410617045036),(825,11363649259700450926597),(838,139103792013528),(842,14462706750640181534754),(849,139104060408001),(851,7140200491430376355522193434017809),(852,12961311734124079178390182511727738884),(853,30528771542542449430142981),(854,157163363504351361689446460566053981416380273233400098732896403462),(855,84628386424216047893815318),(860,1720444884026638398),(861,12581116359116990382112),(862,141302680789094),(873,99516003303448),(879,14351864145614343290884),(880,3383639),(881,14499438098204019703812),(882,14647012050793696116740),(884,14794766178158820032578),(885,14610172612439680614406),(886,15089733908562725355524),(887,15089787958356128956422),(888,11437553315291949621270),(889,2892119),(890,3481897),(891,3514709),(892,3547417),(895,3252489),(896,106390158035981836896182303),(897,3285261),(898,14351918195407746891782),(899,14462598659850004201478),(900,15827743286948316454924),(901,14794640053176776130566),(902,15384953866938338148371),(904,12482682909),(905,128452353245149422426816524),(907,126035018195834416413818922),(908,1076457628526428294),(909,30528623955077411604176901),(910,3252503),(913,3449113),(915,3514649),(916,15101239489),(917,3219739),(919,3350811),(920,10847144907794660253733),(921,76776124642992372139655366),(922,1878068122742440018),(924,1139539913912131748),(925,30830228135087779023470596),(926,3186983),(928,990900230454198405),(929,2679079),(933,3449129),(934,257508455088404769125328781332),(936,3547433),(937,3219755),(939,17181745368),(941,2576128492272046993798200681635846),(942,1896082521251922002),(943,1582186420220897410657437207363590),(946,3285297),(948,139654889914487),(949,3449141),(952,3547445),(953,2547993),(955,76472638606797828695203973),(958,3547447),(960,3383611),(961,3416379),(963,3547451),(967,1338797507697086627684096847953924),(968,3350845),(969,1582186424452580546205703156662278),(970,3350847),(971,774708206148550700),(977,126458400653398),(978,3187015),(982,100615514914840),(984,3252551),(985,105565397712954),(987,732891636823294734149783724068),(988,14499618272979467206722),(989,14610298737421724516418),(990,102761941677051505598177305),(991,1153027620231028905),(992,105565599793205),(993,1927607718643515474),(996,2793753),(997,3449173),(999,11437445227251558039574),(1001,11437445230550160171049),(1003,29319919505400515398967321),(1005,3514711),(1007,3481959),(1008,3481969),(1010,1153060607927615516),(1013,3568500376099159850746279547559596369857683476),(1016,756693807639068712),(1022,3514721),(1023,1144003375592931454),(1026,864791196093325353),(1027,3449189),(1028,2190757759251544686370865824809028),(1031,107900983327660189825122374),(1033,3449191),(1034,1026909785281298532),(1037,729668911339962396),(1038,1035916984536039526),(1039,963859390498111574),(1040,810737003167514676),(1041,138551351279669),(1042,6896333739189557586634237987225620),(1043,864780198695960640),(1047,819744202422255670),(1048,729666712316706840),(1051,1860053724232958034),(1052,138549337931908),(1053,1148557009174143198),(1054,954852191243370580),(1055,12617996332616766644249),(1056,70125962651879894840049796),(1057,65893984305373307922112576),(1058,12147785786),(1059,1053962173800874068),(1060,120409073696900),(1061,8412471988114417819676),(1062,2548021),(1063,129757876101284),(1064,869299193298362528),(1073,554626153516774707917492453380),(1077,37887541377321827859103476480848560132),(1082,38365834218829891611042977547306936735398860554246),(1083,837765198806908986),(1086,117659959255191),(1087,415961757322706005379592093700),(1088,138551351410741),(1089,11437553315291949621286),(1090,157163363504351362054899922506974568148296856426425122912150470662),(1091,92919202234396),(1098,105564458369088),(1112,119311239397460),(1114,626469296887594293143093444636),(1126,1053967671761666148),(1129,797232803100295327),(1131,1053962173263609884),(1142,837768498012233768),(1145,765076263939606970228950638612),(1147,963875885588340800),(1160,16980345025),(1162,108203546859985421019308073),(1174,102266125385793),(1176,3456776132010745006495470458885729253035474948),(1184,837769594772398143),(1187,756688304644497463),(1189,783714856385847430),(1199,6862999532423120715841),(1201,1053962173263577112),(1203,874024055004490868137346400288),(1204,1008908577555357725),(1210,1148524020670529670),(1212,1148522920890466438),(1220,105015240040582),(1222,3023145),(1224,93998336303003415255498774),(1226,267426182052032283734584959017),(1227,9335110974768183320709),(1228,4058747622506749075497),(1230,968379483068088384),(1232,51509978354137316664319499288317132804),(1234,141304223498304),(1236,69521684056374988441329797),(1238,869299743725060230),(1240,869292046472691846),(1242,7748727257969557970344197315289110),(1243,124826276879687122061672510),(1244,9445602261084298018950),(1246,1148524019462701190),(1248,8117346601489736605829),(1270,1135007171856506933),(1271,12986944725439058542621),(1272,11437373174605389684767),(1273,13208337187768711438383),(1274,4259615215969825411185515176203802978713583622),(1275,17247764544),(1276,3416373),(1277,1153060608667295957),(1278,2150158270771006118228631549427716),(1279,3416405),(1280,3547457),(1281,3481957),(1282,869290396399935622),(1283,2109531549725297279084583215955976),(1284,3383607),(1286,3383655),(1287,15517774085916939568774903992399373286087362553922092726910982),(1288,33249445000048514215288873),(1289,17181614233),(1290,23575750763100529028571140),(1291,42041379171200835079528178246426460184),(1292,89464237146016167670128648),(1293,1914099667533865030),(1294,17181941869),(1295,3449175),(1297,19184980911510672061362888591835286499896966067331529024151558),(1298,139104060350621),(1299,1044961018638409861),(1300,106390158035981836896362528),(1301,100065961246871),(1302,1148524019731210374),(1303,3791246477267991718799575518083596439070515206),(1304,96717644530288697490612249),(1305,3383679),(1307,1892505),(1308,160950945523577512067219062804),(1310,77378373722802569438535814),(1311,11843246595068828188704),(1312,17181761765),(1313,140754468642973),(1314,1013428677709635732),(1315,2150158270771006118235229424582662),(1316,2393542229418190921537392270819348),(1317,1044931881915932808),(1318,17181630677),(1319,2548009),(1320,257522056795314166893839196185),(1321,2576168112700238546999185020272672),(1322,2576168112700718175857000131002448),(1324,17181769881),(1325,959366236701114504),(1326,141299324289076),(1327,954858789118541908),(1328,139103791751321),(1329,9445602261084029558918),(1331,1876184),(1332,140754468774061),(1333,9445602264932320256134),(1334,1035933474190286912),(1335,1876121),(1336,12544177830023884120084),(1337,1900697),(1338,70126110225840184721735812),(1339,1769641),(1340,1384601),(1341,3416421),(1342,38387232159458100209164333),(1343,574474000815766656490729963654),(1344,1067479020399337635),(1345,17181941965),(1346,1139541012483776675),(1347,869295345141858454),(1348,869295345141883030),(1349,10330573028832560971783),(1350,14496301120),(1351,70125667260751747770007684),(1352,1153061708312879287),(1353,9371986446866886082728),(1354,1950089428534067220),(1355,127558718496932),(1356,16980443329),(1357,127558382788704),(1358,1900757),(1359,1745065),(1360,127008090284182),(1361,13208332683067693391913),(1362,139103792013465),(1363,1139538264442904745),(1364,1139537714687156397),(1365,16980312257),(1366,103367511432038939215175702),(1367,139653010940059),(1368,138550546104385),(1369,140204712984792),(1371,869292046204256390),(1372,16980344941),(1373,102266662387777),(1374,819754099502686233),(1375,1843369),(1376,17181253785),(1377,123314344747336099095494722),(1378,1139529467276206237),(1379,1139529467276009625),(1380,1153061707440644286),(1381,1148557008301646014),(1382,9445602263283052814470),(1383,138550947881005),(1384,17114833116),(1385,16980123817),(1386,127008492937366),(1387,140204713017537),(1388,13577375654783514107984),(1389,129757943210197),(1390,8560149534498828394632),(1391,11806208975238510813193),(1392,13577290084191100739601),(1394,14093884486098132590654),(1395,14352044320389790793794),(1396,54708579247453688683634713),(1398,65289927250954462520598674),(1400,127008962699430),(1401,9335110950025413558412),(1403,97019543903250137147949076),(1404,127558718095493),(1405,93696104717478324525719593),(1406,8707786537483153735837),(1407,17181712537),(1408,15839568036),(1409,17181745377),(1410,17181630617),(1411,16980385945),(1412,2097305),(1413,2097367),(1414,140754535039062),(1415,1032473428561955796012945842181),(1416,12544200349672429264915),(1418,693275741587177865995402526740),(1419,3763455571901072670726),(1421,267426182051987246088574017572),(1422,17281748935912820717339926705188552712),(1425,17248010336),(1426,16980386008),(1427,7969961814377993765000),(1428,2097377),(1430,17181761752),(1431,1612358492500041798),(1432,1008909131740905568),(1433,9371810779537410039833),(1435,106389051208817216625811481),(1436,1026915284315185189),(1437,125907236102308),(1439,11437373172956122243097),(1440,12544222866021097381913),(1441,139652339499127),(1442,15101255873),(1443,14899929238),(1444,11363649243207575085076),(1445,1582191373794443236556237485244420),(1446,12544339963460102823956),(1447,3991994022093162792976291258330381132134219782),(1448,108864805871769),(1450,1144052858851360960),(1451,139652339515511),(1452,139653413257335),(1453,1044931881915957401),(1456,1044931881915957393),(1457,6899875012220888047756),(1462,7969961814378463568008),(1463,126458199982199),(1464,1026913077574344741),(1465,1044953874766020677),(1466,9335106465120168443968),(1468,23575750763104378258849801),(1472,127008492945623),(1475,123160135082128),(1476,9335083928427649278085),(1478,262470492258846274375257702404),(1479,1040453574210543766),(1480,1144019321196298385),(1481,8707908163811694452905),(1482,1153061708246114494),(1483,8412471985915394564120),(1484,1153061708246114526),(1485,1153061707172241598),(1486,124829560836994051875856485),(1488,579412159930207684309101592716),(1489,138550613000324),(1490,130857454854359),(1491,886400735498763035597401940009),(1492,7261417112055545935702818227322946),(1493,15503909014),(1494,9445602261084297994374),(1497,17181761761),(1498,819754098428944409),(1499,51510160895823749418672850371321397252),(1500,17181761749),(1502,702645109116067864),(1503,837755302798958616),(1505,7969961822626277163157),(1506,126458400792672),(1507,1153061705292898438),(1508,138548934615099),(1509,262472608100405034160608231430),(1510,1008924524098142304),(1511,17181630633),(1512,1053962173263740972),(1513,64079451742694310860136532),(1514,17181761751),(1515,15973802150),(1516,1008888786748964950),(1517,140754401550438),(1518,140754400624726),(1519,314473646274691918979631038534),(1522,3122224120148755144278218918196238449356472324),(1523,15973802199),(1524,1071962271276253248),(1525,1053962173263904832),(1526,140750373961792),(1527,1053962173263806516),(1528,141304223744064),(1529,139102985896000),(1531,76473007690308529708032053),(1532,1144037465016688736),(1533,732891937394475107832152924165),(1534,693275741697817789794676277265),(1535,2576128492272046993798200480104454),(1536,292179540974397115527594188822),(1538,1900759),(1539,2097381),(1540,1144042963783704774),(1541,123157584019508),(1542,14093884482798926413883),(1543,1876183),(1544,1720444883556614203),(1546,4058747622506614882349),(1547,2810137),(1548,314466089639728555113471746068),(1549,15385021453372368330777),(1550,71284232806784039183714656296160665620),(1551,11806488200064675471392),(1553,1053962173263822902),(1555,1008892082800304153),(1556,131407546204334),(1557,107598382910851810972770345),(1558,945850874408379425862156034100),(1560,9335119980317432512564),(1561,13134568225872584024105),(1562,139103590645933),(1563,841868748213791599531883995161),(1564,119688341966159519812812806),(1566,31133566412661804620914708),(1568,1878031834496139284),(1572,124827162323397161555517525),(1573,128105990373440),(1574,1607815856853909524),(1576,127007820791892),(1577,139103993372892),(1578,38387896264764402700894256),(1579,6004182572265814688314935103266852),(1580,14093884494344469569567),(1581,13577375654233758277680),(1583,12544222869320035377172),(1584,1603340298196131876),(1587,1720444884832018526),(1588,1892577),(1589,16913277030),(1590,1724945735411843154),(1591,810717758425079833),(1592,1144016568389738549),(1593,11474298200046774444057),(1594,1053962173263708200),(1595,1139537714687090857),(1596,99517413359749),(1597,99517413433477),(1598,815243902067245096),(1599,7971868418978875625020946746196004),(1600,2576106205723455516897699810164756),(1601,7822284277342989131801),(1604,1720444884563222575),(1605,227057339383875),(1607,9371936850638417698869),(1608,129660541032845124864999432),(1609,1531272257522393108),(1610,1720480069539807335),(1611,139653614125096),(1612,12986944728738332057677),(1613,1585320401054588960),(1614,911213333151244450786676432937),(1615,12544182333624384331796),(1616,202317119479856),(1617,10330573028833030774791),(1618,106390158035981287140532256),(1619,815240603533221912),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,105564659392553),(1623,59489240992254490302778614926650187801),(1624,999920078253678749),(1625,98966516015163),(1626,138554170360012),(1627,31058125321384038766863754439154514044222273798148),(1629,2576158202832731638057808460996630),(1630,732891939054749633958316810245),(1631,93696104730989123407831081),(1632,254443782487278882599412736104065745586019662980874256),(1633,202317388120143),(1634,1531274456747122755),(1635,100067705913398),(1636,8264956585624875040796),(1637,115457101795695841518247991),(1638,2048768509300306193827614299308036),(1639,15385134061506068652051),(1640,15385134061506269954083),(1641,815240603533221972),(1642,117659959279767),(1644,8486317514509389709340),(1645,4685936897923196837929),(1646,128105185067060),(1647,17114529985),(1648,17114661057),(1649,38386973832960382882734105),(1650,12544200349122673451028),(1651,864791187838803993),(1652,17114636513),(1653,6715430084532582662172),(1654,815246101426765868),(1655,1035934024013185110),(1656,250093207596888775321025060889),(1657,15369773249),(1658,28412966877252668013076505),(1659,1876193),(1660,8560329690579020873890),(1661,38386973832960382815510553),(1662,8377209640306520406768162532155474),(1663,14093884496544365551703),(1664,11363649242107258019859),(1665,2892057),(1666,1153061708111528111),(1667,3800484173536548986921),(1668,1764762774112797123438590556241924),(1669,138551351525556),(1670,2941239),(1671,26599504347340331794112517),(1672,16912965764),(1673,16912916534),(1676,519972560238955430832119850388857202802694),(1677,138550545227805),(1678,11363649243757330726917),(1679,217903139613411998058913406981),(1680,26307379271),(1681,140754602549415),(1682,122060220833990),(1683,15237542063728738361382),(1684,138550746554427),(1685,272378243665865460694275981344),(1686,125906229469332),(1687,13577299091390623776813),(1688,125908578640020),(1689,14295793812),(1690,292173496603562474860051693590),(1691,8671001134076987064454),(1692,17114833112),(1693,2097365),(1694,140204713033918),(1695,103367511432038939215175750),(1696,17114833128),(1697,31132238211059700178690080),(1698,693275741697817783197606526996),(1700,38387195243427213963763734),(1701,19608019702233996458672799008914849812),(1702,1445715960774066224),(1703,8707908163812835106949),(1704,2072801),(1705,1391679362986426450),(1706,1761449),(1707,131407344877759),(1708,292187098568775839153142677552),(1709,140753059455189),(1710,139103322153113),(1711,2810165),(1712,140754468692181),(1715,1603340847884836900),(1716,14765695124),(1717,2393542227604802124557605606162440),(1718,107598493591316253230112804),(1719,16980304065),(1720,17181761705),(1721,2576170576490284032236265043787782),(1722,1153027618821611665),(1723,314467903545020866963161006102),(1724,140754602934383),(1725,9445881510102939951297),(1726,16980123801),(1727,130857387352233),(1728,1535758262815981588),(1729,16980287681),(1730,17181941853),(1731,102768140539667759325454356),(1732,2097321),(1733,8701686063503305048303453151109140),(1734,314470320990737138909272211462),(1735,89464237146016167670128678),(1736,103370499912668569821437974),(1740,120960776315013),(1741,1139531116745236628),(1742,2150175607069896720337866078683142),(1744,14093884494345342271579),(1745,1582171565847120350799612606545926),(1746,9445872502351177424948),(1747,140202028310681),(1748,15504023768),(1749,17114603673),(1750,118780098020886115820675078),(1752,14130692406402655993924),(1753,1144037465621504158),(1754,76775054655265005635027096),(1755,118761684787223),(1756,68625776815220554741249453833562021926),(1757,141301472280660),(1759,51513264203534960211449011569676173332),(1760,1582191373794258791636246970105860),(1761,1603338098971156525),(1762,17114603736),(1763,141295700672576),(1764,15237542063728738361366),(1765,15101075625),(1768,17114341545),(1769,12986944728738331500553),(1770,1657384043479703561),(1771,17249067104),(1772,982954919004746136508650536964),(1773,108203214755541699262816303),(1775,7969817686545936883848),(1776,25390246427773483714920452),(1777,1387190602604912676),(1778,93095405650613499914002468),(1779,855784545655709849),(1780,846789374619841371450957799494),(1781,7221379650771543236786418746949652),(1782,8117522257818525302825),(1783,118761551200389),(1784,105563317280821),(1785,115460533326962507700133950),(1786,1071983719336976550),(1787,14093884494345342271571),(1788,15503917225),(1789,633901773416916892264778932308),(1790,954846687443263509),(1791,864791195288018997),(1792,864783497632882741),(1793,972865490711134341),(1794,1153061707440677054),(1795,16912818260),(1796,1044941227764777105),(1797,96768365985945),(1799,11341864985),(1800,98967388602420),(1801,1657454962382864432),(1802,1008923978503487577),(1803,7896071203610115440665),(1804,13208400242012121243686),(1805,16980476097),(1806,1616862092127092795),(1807,141298787926060),(1808,12483289211),(1809,864790645130166336),(1810,92918933798936),(1811,139650124464182),(1812,1499194),(1813,761197407266439254),(1814,138550613131396),(1815,1612358492500041766),(1816,9335097462317819207844),(1817,140754468823269),(1818,9298028306845622673467),(1819,65139919988403118505392991128179048454),(1821,1482810),(1822,123157449801782),(1823,141302277341248),(1824,99517144998021),(1825,954862637677576276),(1826,141301472829524),(1827,141301471936576),(1828,8117553783565471350924),(1829,99517144924293),(1830,127008022913193),(1831,819754649325584412),(1832,314466089639728553464271659033),(1833,1008905833675989088),(1834,864790645600198720),(1835,138550613147676),(1836,1144013822497103998),(1837,15570837630),(1838,815244451488366616),(1839,15495557789980421390368),(1840,1144042962843959422),(1841,534854781218009700555769921681),(1842,693275741660924309344107044884),(1843,140754468823213),(1845,972861633695227913),(1846,7969714099905545527432),(1848,9335083946570865442860),(1849,140754602934335),(1850,1135006623510864018),(1851,138550613188765),(1853,9371972910221762240575),(1855,693273020434064477219409018897),(1856,8117553783565672751244),(1858,102762089264516544363667481),(1859,9335106465120168362038),(1860,1153060608197435597),(1861,17114833101),(1862,118761551274117),(1863,126459139391593),(1864,115460902086188752681025588),(1865,1053968771273293926),(1866,1053962173263945860),(1867,792357793077526180883293732912),(1868,1008898681950707761),(1869,810740296265924657),(1872,139654017663153),(1875,38387379733410688073596969),(1876,864791742292910144),(1877,38387896309803697174102078),(1878,8134127695808088988408676331569188),(1879,8486529193584326156325),(1881,8412670144302153113621),(1882,693273020692386448246155976724),(1883,16912818262),(1884,1053965472738410592),(1885,17114833065),(1886,1053962173935091798),(1887,16980385949),(1888,1139532766213791901),(1889,9372085528807870210174),(1890,140754468692125),(1891,11437445230550093045801),(1892,732891939054745133107468615688),(1893,77076990962242039877599366),(1894,1878057676240756781),(1896,193132549882357630730099539972),(1898,128657693253660),(1899,6369112422732545827936112136904730),(1900,9335106465118087782454),(1901,954868686601748533),(1902,1148557006153900166),(1903,102762273731958381172138013),(1904,123314455468337336381194306),(1905,8412679115214369923109),(1906,1144014919122296885),(1907,100613837299775),(1908,1144013820953395326),(1909,1135024762365157471),(1910,115461713896050382426873918),(1911,1144014371111755800),(1912,1035945572240908312),(1913,17114833049),(1915,57733070796056225020788876),(1916,9335038892430503157908),(1917,810733699196157997),(1918,810742501396193332),(1919,76776124651994073097543806),(1920,6899798442230055862412),(1921,103371053355536372497842243),(1922,846786653651262990050518360095),(1925,1616862092597116990),(1926,954848888547188789),(1927,3137877),(1929,824257699130122280),(1931,86871083368495),(1932,1144014922746675265),(1935,107598235323386772274356229),(1937,1153060608466002085),(1940,12147744891),(1942,1720444883556876350),(1943,106389051208817213404487689),(1945,8486533697737938059366),(1947,767589927709886160994411413559),(1948,70126110225840184721973384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317c58a82710151 0xd8c07081551936 0xd22054c1c509be 0x9405482718d52) (w 0x326c18080a7085a 0xf9458a815507f6 0x1df44ff87fd183e 0x216442b8a010df2)) (q (w 0x1634002885b10a6 0x137c070836300c2 0xdf41ef8339036a 0x12ba002c0b5038a) (w 0x2b0c35340a9880a 0x1c7c391863d0ff2 0x71426f8adf02aa 0x2b94443427b810a))) (q (q (w 0x39c462828f11c2 0x234443083630676 0xd0407089ff13f2 0x23142a7888681cf) (w 0x1c8c3fe8bfd0b06 0x12241f2879d0f42 0x3841b180e7060a 0x87a073c1c509be)) (q (w 0x1cdc3dd8ac30152 0x1bb45a586df0c7e 0x5540f680250dca 0x1e7450487230692) (w 0xd8c10982d90f32 0x292408d811718be 0x84e07084df038a 0x1b8c3dd873f0c79)))) (q (q (q (w 0x7b402a85190dca 0xd240aa8bfd0b0a 0x1e8450487230ffa 0x12241f287990f3a) (w 0xcec1098085060a 0x39c4658a49022e 0xd8c4fc89ff18be 0x235443084df01c2)) (q (w 0x135202ac1c511a2 0x1fdc1f28ca5060a 0x137c1b180550f36 0x71446888d510c2) (w 0x18dc70c88de80ab 0xa4c47082450be6 0x14c176828f0fd6 0xf9418088c502aa))) (q (q (w 0x21413888ca810b 0xc142168201004a 0x307c1f28b1502aa 0x280437c877d0fbe) (w 0x15442d885310ae 0xe2400288d511a2 0x137c07083630716 0x2422002c0b5038a)) (q (w 0xdf41ef80558652 0x128c28c8b10810b 0x1d4c65b829b0dca 0xe9426f8c390e0e) (w 0x82c4a489ff0746 0x20bc0108b891cf6 0x2141978c410652 0x27fc62f83a106c6))))) (q (q (q (q (w 0xf7c19884df01c2 0x18cc38b408586fa 0x7a40d08cb081cf 0x3b6461181730312) (w 0x1ec620820115e6 0xcbc0da8329105e 0xd8c04280a300aa 0x27fc1fd83a101c2)) (q (w 0x14198806109be 0x21605a837d07be 0xf7c042832910e1 0x21600283a106fa) (w 0x144c3588e130d41 0x9c619488ca8427 0xe841be83df010a 0x21600283890716))) (q (q (w 0x3b82147c5e31429 0x1bbc147855918b6 0x374c1098584851f 0xa3c73d42138912) (w 0xca441780211712 0xe941d08055065e 0x84c64d8ca50746 0x15619884df038a)) (q (w 0xfe40048de9024d 0x49c02a8270824f 0x326c1098c390e3a 0x20ac22d8b1502aa) (w 0x2143ea87210fee 0x137c070836300c2 0x2d40e2837d07be 0xe241c583a50742)))) (q (q (q (w 0x1eea002c00507b6 0x1524760405581ce 0x19bc57986b71d72 0x27fc62084a90402) (w 0x2d62958e80810b 0xcbc042807b1661 0x86c37687e6810b 0x5cc6f9845f0a3e)) (q (w 0x276475c820b09fe 0x144c3508c350c3a 0x22344c98117010a 0xcec4ff88dd036a) (w 0x2852042c0e113f2 0x19bc35a863b145e 0x39e01280e10952 0x2d4093c07b1091))) (q (q (w 0x1a8430e8eb90427 0x1c9c0a880e70a26 0x6bc0e081b10ef6 0x26bc0428a490c9e) (w 0x23740da888f111a 0x3844fc833b13fe 0x945a5408586c6 0x307c1f28155060a)) (q (w 0x9c62d3865e81cf 0x1cdc31d821f196e 0xb44d086df10c6 0x26bc25484af0922) (w 0x3c5a10fc88d1326 0x32c443180790ac2 0x276475c821b016a 0x144c3508c350c3a)))))) (q (q (q (q (q (w 0x6bc0e083e3043e 0x45c08d81ed01ce 0x2cfc3278349139e 0x280437c877d0fc2) (w 0xcec042885b10ae 0x264c4d7858d12a2 0x22ec0708363111e 0xdf41ef81b500c2)) (q (w 0xe2448d838b11ba 0x2164ff89f9000a 0xb02073cb8908a9 0x2a8210fc61d054e) (w 0x1b8c4ed80bf0266 0x30d44ec820b165e 0x107c10f8eb90a56 0x1bf437d818f0f4a))) (q (q (w 0x9402f87df142a 0xc0417983050ef2 0x34d4327814d05da 0xd8c4468993135e) (w 0x1dcc10089511176 0x254445d83630c9e 0x276c2a48f2c817f 0x1152099caa1099e)) (q (w 0x3ae41988af300f6 0x2f0a0a6c32f111e 0x2fc0d78ef90996 0x5342958cb10226) (w 0x286c42b40bf8402 0x2a84099841d13b6 0x30d405f89d909a2 0xcec100814d0a56)))) (q (q (q (w 0x135c70a84db0b1a 0x3841b189f9010a 0xf7c0da80611176 0x246c1c588dd06fa) (w 0x1152042c0050712 0x3ae4198814d045a 0x360205fc32f111e 0x30d422f8d1f10d6)) (q (w 0x14ac0b98df307a2 0x3a6418280bf09fe 0x264c4d78c1f07ca 0x5360708363111a) (w 0x115447e80211341 0x26bc75c8331017e 0x84c197888f1326 0x46c0a681af0382))) (q (q (w 0xca44a8864f022e 0x23740da8363111e 0x193c0898132817f 0x135c70a832912a2) (w 0x1e6c3ba8853017e 0xdf448d83df010a 0x22ec1b1838b0712 0x2542042c061000a)) (q (w 0x2141d0839b1c52 0xe2448b4005800a 0x18445c64085800a 0x19b434885af0b5a) (w 0x4ce2f08640817f 0x34d44e4811f18a1 0x71447c83011a86 0x1ae20a6c94d116e))))) (q (q (q (q (w 0x13a44e486370c0e 0x44c5048a330b8a 0x7141f28d350f32 0xa8c1604213938a) (w 0x11cc310822f0a56 0x2f4a147c2af138e 0xa4e197851d0662 0x3be40c5807903d1)) (q (w 0x3c2c59742a382e6 0x107421189c90c6e 0x15242b082a31786 0x187442381730a22) (w 0x13a414782930d42 0xcd4641821305da 0x5344a681b5116e 0x144e280850652))) (q (q (w 0x47c092408580c2 0x21470a89c3024b 0xcd46418329129a 0x144e28061116e) (w 0x2532042c0051db6 0x2141d0839b1c52 0x4cc0f54085800a 0x140428f0c829b)) (q (w 0x3bb431d8d08800b 0x8544f1858f13aa 0x2ff402c833b040a 0x27e43918b1502aa) (w 0x1e643cd879d1466 0x137c07083011d2e 0xd8c4dd899f038a 0x288c28c8a0e810b)))) (q (q (q (w 0x1bdc3fe879d18be 0x46c1b1876f0ed6 0x3840e284df1492 0x121c3fa85848427) (w 0x107c3dd8ac3136e 0x1774067868f0d22 0x307c13d8706851f 0x171213dc73f038a)) (q (w 0x279c13d87991412 0x1b9437687af051e 0x278c68e820b0dc6 0x267c109833b0b1e) (w 0x46c08b89bb1132 0x3840e284df1492 0x84e1b18e5113aa 0x1be43be857b0675))) (q (q (w 0x84c42d8a010ee2 0x21419489571492 0x137c0e2899f1376 0x230407083630dba) (w 0x144ee8061000a 0x84e1948956810b 0x17fc04283a1000a 0x1640aa4085800a)) (q (w 0x21400289ca84f7 0x2166e98152800b 0x26043c685e31d59 0x146c28c8c350722) (w 0x24344b989770a26 0x304460685fc851f 0x256c19d87671466 0x22b44bf80e10652))))))) (q (q (q (q (q (q (w 0x6f42fe429380c2 0x22b44bf89431ca2 0x2e044c141bd80c2 0x1adc06784e90a92) (w 0x12a4672866f12fa 0x1ad412386b68583 0x25ec14981bc848f 0x35fc4c141bd800a)) (q (w 0xa4e35a80cf0c5e 0x18445680e10675 0xb0626f82c085b3 0x359c4c18d550ba5) (w 0x28cc7548292866b 0x260c3178df4866f 0xce63498c110d6a 0xcc441380210815))) (q (q (w 0xe966b3899c8747 0x1adc3d3868f15cd 0x14443de85490746 0x187c5f581731be6) (w 0x182c1d2898118a6 0xce44ad86a1065e 0x39441a4897d048a 0x137c62f897312ee)) (q (w 0x146c46785190a26 0x44c4bf80e10582 0x250c03088ad0696 0x28cc37b8a03066e) (w 0x1d9c3b7876d1412 0x25ec0de88ef05b2 0x6ec6c541bd800a 0x19b42a98b4e85b3)))) (q (q (q (w 0x2b9406786b917fa 0x1f445068a330df2 0xcde31b85e10f8e 0xce629e852b17d5) (w 0xcdc25784030b79 0x2434310884f1306 0x25dc10a820d1302 0x80426f80e110f2)) (q (w 0xe8e1008b3a866f 0x260410582190f1d 0x21e44b981770746 0xb6446743a386d6) (w 0x25f416088590746 0x2c446728403005a 0x23bc26f80e1095e 0x22b44bf8df1066e))) (q (q (w 0x17cc39c42d980c2 0xcc403d88268747 0x260410c890d15e6 0xe9610083390746) (w 0xcc441387410b75 0x186430f8beb02e6 0x70c03a43e38be6 0x121c20285850e26)) (q (w 0x1f2c3fc87cd09be 0x1a3c2ca87c280eb 0x1d427f8493088a 0x1e445f586e50e06) (w 0x6d430e878b0f1a 0x86c10c890d0722 0x182c1f189810416 0x5dc19783a50d42))))) (q (q (q (q (w 0x25cc4bb8061115a 0xdac4bf820110f2 0x2b9c37d40758dee 0x10b6123805f0d1e) (w 0x16144f780250912 0x233c0dd851702aa 0x28cc37c87f900ea 0xb643e387d10f96)) (q (w 0x38443c897312ee 0x37c419b88ef09be 0x1d603088ad12fe 0xc1a16cc5f31c61) (w 0x316c60e82970386 0x1d8c27486330e2e 0x169c37686e5088a 0x26041058cb7080a))) (q (q (w 0x216442b87e105b2 0x100c016897d10a6 0x2c4467282c10ce2 0x25dc62f84a9095e) (w 0x137c070887912e6 0x243434988ef0402 0x7b40e1829c852f 0x1bc41a481170b0a)) (q (w 0x18cc4a1854d1796 0x322435a82930d6e 0x1e0451987f918b2 0xa5c3e387cb1412) (w 0x256c3498383070a 0x25dc19b88ef00ea 0x22b426f887912e6 0x1d64bf80611be2)))) (q (q (q (w 0x8541068e711301 0x16543198eaa852f 0x1b9437484930d1e 0x8641c8878b0f1a) (w 0xf8c4c0820b0436 0x25dc1b586a1065e 0x144c100887912e6 0x146c46785150a32)) (q (w 0x1bb2160c97f00ea 0x15bc5618a49022e 0xa4c35b86331286 0x21e44b989770d6a) (w 0x17ea149c4df01c2 0x225216ccccf0b4a 0xb646668735091e 0x137c43c897312ee))) (q (q (w 0xa4c42985150a32 0x23bc349820b0436 0x86c149885313fe 0x243461a89810416) (w 0xb044ad86930706 0x1d4289829711de 0x37c40de897b115a 0x1d6002897f00c2)) (q (w 0x22b46728c0f12f9 0xa4e30f86a0837b 0x22b40708d810379 0x6cc38341bd92f6) (w 0x280c2748c7f183a 0x33943b7876d12fa 0x25cc4bb8c5f0676 0x360426f80e110f2)))))) (q (q (q (q (q (w 0x1d242f18a51193a 0x31043908bfd1056 0x2602160c0e109be 0x25fc6f882c1037a) (w 0x1a820dec97b115a 0x265c11a833907c6 0x17cc198832f104e 0x30d41d183388583)) (q (w 0x256c1c1890d045e 0x339444a43378582 0xcec3b786f70723 0xe8e6f888ad01c2) (w 0xf8e2bf854f1129 0x25ec0de83a311dd 0x6f6002807500c2 0xecc1d882b517d1))) (q (q (w 0x32c44a1854911e6 0xca419782ab0676 0x187c5f5817306f6 0x22b407086a1186a) (w 0x25fc1cb80611be2 0x2fdc4ad42ab98a6 0x233c28980750556 0x25ec4bf81bd0a36)) (q (w 0x32ac24042ab800a 0xa3c63f82f90e7e 0x327419d876d1406 0x1c843a4882b17fa) (w 0x25cc4bb836b1882 0x37c428a80e110f2 0x25fc26f85e314a2 0x3302147c061115a)))) (q (q (q (w 0x1c9c37b859517fa 0xcec3b3876f106e 0x256c34983ad075e 0x178c528849d051e) (w 0x3844bb82ab1302 0x1846f888ad09be 0x6f428a851900ea 0xa3e002897b12fe)) (q (w 0x10e4515803d0161 0x25f427484231542 0x19c194894311e6 0x280c6b389830bda) (w 0x209c305833b0eda 0x25fc198832f0d42 0xcd2155c8ad01c2 0x1db450186a10c16))) (q (q (w 0xeac19d89430ece 0xcdc4c082ab12b6 0x22b4070828f11de 0x146c467851300ea) (w 0x1844bf8df1037a 0x2faa0dec00512f6 0xcbc073428f8c4a 0xa5c4c0890d0672)) (q (w 0x39e43d8215041a 0x5ac249870d0e41 0x2d2c39586e3029e 0x6840f480a30e0e) (w 0xecc1d881af1962 0x2fac4a184ff016a 0x1874312832900f6 0x86c10c86a1121a))))) (q (q (q (q (w 0x26041d288270416 0x39c47782c1065e 0x25cc4bb81770662 0x25ec26f80e110f2) (w 0xdac4bf8df1115a 0x24343108b0081cf 0x80410a820d1302 0xe3c553890c8343)) (q (w 0xa6a14bc8ef0be6 0x1eec319871705a2 0x19c420286e50eaa 0x12bc58885a90cde) (w 0x3844ff8c5f0952 0x1fdc1f142ab89be 0x27e415542b591de 0x82c10d8219056a))) (q (q (w 0x146c0d082971302 0xdac07388cf0376 0x137c43c897312ee 0x25fc6f888ad12f6) (w 0xdbc284855881cf 0x124c41b85a10b46 0x70c383875f0dc6 0x1f344ff87e1056a)) (q (w 0x25cc4bb83910f8e 0x1a4c26f80e110f2 0x82c47783af075a 0x15214bc2190436) (w 0x27fc16c86e5199a 0x15610d820b0d26 0x169c50a80a70ab1 0x53c0aa86270f7a)))) (q (q (q (w 0x86c10584df01c2 0x1aca155c82b0e42 0xad60e1856f1b1a 0xd4c41b826314d9) (w 0xaac08986270f8e 0x1c8442982b5029e 0x38443c897312ee 0x82c477894309be)) (q (w 0xaae28a85190436 0x182c155836d00a9 0x144c28c85150d42 0x25dc19b8981052e) (w 0x25ec26f887912e6 0x23bc3498397115a 0x37c41d683af0342 0x39c3e0895b0756))) (q (q (w 0x1d4030800512fe 0xb4c2e54055837a 0x291c6c08c5e80eb 0x1402a898481cf) (w 0x8f41148556800b 0x22fc2f38af880ab 0xc9c19280391062 0x15602a83211152)) (q (w 0x6860028061114e 0x229c0d08d2d1145 0x21d20d0c00500c2 0x108c45c8de9143e) (w 0x217445788b3083a 0x22fc2f581f9037b 0xc0413788a90072 0xa5e19088bd0bc6)))))))) (q (q (q (q (q (q (q (w 0x106c03780b90865 0xa5c19f42ab94ea 0xa5c72e88a2852f 0x18445d88a70342) (w 0x185445c41a1800a 0x6fc014854f0266 0x22cc1148ca71142 0x18445d885d115e)) (q (w 0x1b846f488b8852f 0x100c25787c71526 0x179c250841d0b76 0xc844548039117e) (w 0x229c14b826f01a2 0xa5e03088bb000a 0x123c43a87cb0951 0x22fc0de8bc2856b))) (q (q (w 0x22e427488a90072 0x21740688301056a 0x178c19088b3115e 0x22ec4538297117a) (w 0xa5e0d0800500c2 0x389215ac325194d 0xad445080290a9e 0x229c0d082971146)) (q (w 0xa600280611176 0x108c0d0c32519f1 0x22a401c88bf0bd6 0x385453b88a30642) (w 0x184453802909ae 0xe843694029800a 0x17ac0de81a0852f 0x22f401c85e3117e)))) (q (q (q (w 0xa5c19080551152 0x18400288a71176 0x397202ac30104de 0x7ac30a41a1856a) (w 0x15470a856b0af2 0x146c45081a11146 0x1445382970052 0x1b4a014c0611176)) (q (w 0x13c451405586b6 0x229c0148055037b 0x129a014c061000a 0x19bc274842316e6) (w 0x91c49a893b19ba 0x121c244854f0266 0x32942c2857f090a 0x1e8451989ff0ffa))) (q (q (w 0x21b451887990f36 0x71426f892f1256 0x4ce1378e9b06ce 0xe841cd8e291249) (w 0x24dc0148133052f 0x37a449a42b5800a 0x1ae2160c41d0846 0x175c3178d2b0ada)) (q (w 0x24e42f1827f048a 0x24ec66e82c10e66 0x1b84519874b029a 0x21b451887990f3a) (w 0x71426f892f1256 0x144c1378e9b06ce 0x1449b82b5052e 0x4cc49b42b58052))))) (q (q (q (q (w 0x18bc5d24133800a 0x304435a8e9119ba 0xf7c61686930736 0xf94182857285a3) (w 0x265c198882085b3 0x30c4350853d17de 0x307c17d8da2866b 0x384219bc1c507ca)) (q (w 0xdbe2bf836d8a9e 0x24e21c8c1c509be 0x19b449d85ad18ee 0x294c4b386370ca2) (w 0xdac19b85530d72 0xbec182890705a2 0x28cc5008a7b07ca 0xe443fa88010fee))) (q (q (w 0x71426f892f10da 0xcd21c8c17718de 0xcd62f9832f1d82 0x23a419a8c351575) (w 0x29ec63043358a92 0xb641828a4710a6 0x1cca1d1c3e5183e 0x1ae431b893b0582)) (q (w 0xf943cc86e11466 0x30d419a890705f6 0x24dc63781c509be 0x31821d2c8e90bee) (w 0x154c37485830cb6 0xe4c19b8a7b0f1a 0xb6417d830510a6 0x2f2a1d6c1c507ca)))) (q (q (q (w 0x1ae408e868f0c76 0x123c26283a70b06 0x28cc6aa89350a9e 0xdac1d687990dc2) (w 0x137c497892b10da 0xeb649b8c6f038a 0x160c08e865b0745 0x355449a854f1976)) (q (w 0xb4442d8a0107ca 0xe9449c83ad07be 0x137c497892b10da 0x144c0bb8c6f038a) (w 0x23a41c885150a32 0x1449b8029056a 0x1ae46b689388747 0x154c61a866d12ce))) (q (q (w 0xc141e88907048e 0x29ec1f28c1f05f6 0x20043fb8a331402 0x146428a83a30fea) (w 0x24ac43683910a26 0x23a463781c5125e 0x1449b8029056a 0x2be0578e108723)) (q (w 0xe8e2f986211725 0x317c202866f048d 0x100c1d189391682 0xf9477e84af060a) (w 0x1fdc5198a0113fe 0x146c05787f51002 0x21b41c888c901b6 0x31bc0e284df1256)))))) (q (q (q (q (q (w 0x24dc01482b511d2 0xad60028297000a 0x1a441c987910889 0x1ad41c8c6930d1e) (w 0x1f1a1d1c7010d5a 0xfdc12343ad9a4e 0x328c2578b4d193e 0x11c1a743af89be)) (q (w 0xeba021c0450086 0x1e7451989ff0e46 0x161465287990f36 0x27fc5a6434f89be) (w 0x1c0452987f7075f 0x331412343e38aa6 0x1a4c529854d0982 0x116e1158cec889f))) (q (q (w 0x11ce192833f0462 0x1c8c3fe8ca3089d 0x1e743d08a3313fe 0x120626f87990f36) (w 0x167442982990e2d 0x21fc47883a3088a 0x130432b86590dde 0x153423c82f30602)) (q (w 0xf943498a530aa6 0x12041c084918b0a 0x71406a80df07be 0x7c41b944a389be) (w 0x23ac43f81691106 0xb3c38583010e5a 0x28243c08a330d6a 0xc8423984a30fea)))) (q (q (q (w 0x11e406880df01aa 0x1a4c52985530a9a 0x12041c083e509be 0x12ba251c3df038a) (w 0x27fc2488155004e 0x216c42981170df2 0x23ac47883a31902 0x153423c83010982)) (q (w 0xf9426f869314a6 0x12041908381038a 0x71419184a307be 0x207c27484d28747) (w 0x221c72083270802 0x32040898491864a 0x15241d183211c9e 0x137c3498a530a9e))) (q (q (w 0x128c1ef81c50702 0xc0402f43a38646 0x1bac37f84cb804e 0x1ad40aa84af059e) (w 0x1fdc51986f913fe 0x128c1d187f51002 0x1a4c529855308f2 0x71424083e509be)) (q (w 0x21c21d1c32307be 0x137c1d180430642 0x28fc1f243a3838a 0x714240c3050912) (w 0x3cbc0aa44a389be 0x1e743d087230ffa 0xe8e25183a289a7 0x1bc41a481f31695))))) (q (q (q (q (w 0x216c429877d0e6a 0x219447588f1048e 0x1a4c179830111ea 0x37c28a85191c76) (w 0x3442398321093e 0x1a4c645824683e7 0x28cc3918ca31c76 0x7cc1f287990f3a)) (q (w 0x145428c81c509be 0x1401482b50746 0x8419387f083e7 0x5a41b982990dca) (w 0x1bac42d872d0f0e 0xc941238a470e16 0x23d4640811b022e 0xc0443288eb11e2))) (q (q (w 0x1a4c0e283e5183e 0x24005829c8533 0x322465183d10c66 0x1c8c2db8c590d6a) (w 0x1e643ce87811466 0x137c19084730532 0x3b5a004c693038a 0x1cb4112878702d2)) (q (w 0x91c38587f110b6 0x46c08b80f10206 0x23c447a817f1902 0x219447588c511ce) (w 0xe349836b0006 0x2344078810307e9 0xa2401d845a8017 0x5544418053048a)))) (q (q (q (w 0x91c42d86f90efa 0xc9472780430016 0xbb418083210006 0x71426f83e5183e) (w 0x18cc66040038d26 0x16dc62c86b51912 0x1e7451989ff0e46 0x2400187990f36)) (q (w 0x7cc71d869309be 0x145428c851b0a26 0x1401482b50746 0x5a40fa400380c2) (w 0x2b0c3dd86e50e5e 0x37c06a849f1916 0x1e0428a85190a36 0x240456a88fa8013))) (q (q (w 0x53c5fe81130922 0x1adc31985490012 0x1c8c60686b50a0e 0xf943cc879d1466) (w 0x146c0e284df060a 0x1a4c04180870102 0x10e3918e5e8013 0x2060e28bfd05fe)) (q (w 0xe8c00180091c75 0xe01482b5000a 0xc004c39b1c75 0x16dc4d04003856a) (w 0x1ff40e2834e8107 0xdfc1ef417f8f42 0x134c0bf41f38646 0xad40f9800283eb))))))) (q (q (q (q (q (q (w 0xa6670788ea8007 0xd741b3829d8642 0xa415a8003069f 0xe6e19280568007) (w 0x37041a38a4f04f9 0x37c06a81490276 0x5261cd891a8277 0x2f621d1caf707c9)) (q (w 0x9f4089811f04a2 0x1644d043d182a6 0x1c8c3a583d100b6 0xf943cc879d1412) (w 0x5421e8c993135e 0x47c1fac547182e 0xa4e29e829288b7 0x1643ee877d1341))) (q (q (w 0x273c08f845b0a8e 0x26bc250841d1526 0x1664a888fd1326 0x1d245048b0f1341) (w 0x117c245445b8e8e 0x1dd43bc89ff0fc2 0x9fc10789a10926 0x178c309845b197a)) (q (w 0x26bc375805913b2 0x254447e888d1326 0x1ae41d6882480b3 0x50c13e420f8d6a) (w 0x216c3be8751068e 0x164126863b041e 0x6c409d803913b6 0xbd44a883d10382)))) (q (q (q (w 0x1664d7899311fa 0x51c13e82511799 0x1e743a58dc90226 0x2a4c4ec413b8f32) (w 0xe414289db0bc6 0x5140a58dc90e8e 0x16470a813b07ca 0xc844a888fd05ea)) (q (w 0xad401480610292 0xe8471e40598006 0x23f41b380588277 0xa446e813b1ca6) (w 0x25a2014c003056a 0xc01480598646 0x1c044424003856a 0x50e08188388053))) (q (q (w 0x5161b3804f11d1 0x20a0a3c0df04f5 0x1be4518814705fe 0x20045048a331402) (w 0x5260e284df0fea 0x24620a5c4e916a9 0x13c48141b19aaa 0x2752107c8c106ce)) (q (w 0x25044ab8e510296 0x24f410783230642 0xc03088c1000a 0x83e35283d70932) (w 0x20413c817f1461 0x514453427989be 0x9ee1948924828b 0x1a94030836700a9))))) (q (q (q (q (w 0x329c5de405587ae 0x1a94030833f064a 0xf7c107820107ae 0x50c47142b58646) (w 0x9e4648877a8287 0x37b40108513176e 0x18424c81e7021a 0x20410783d70d4a)) (q (w 0x137c0a48c9b01a2 0x13a42684081838a 0x2040818401103e 0x2c6408c190226) (w 0xc9c19280d119d6 0x241078201067e 0xad419083df0702 0x6f2005c32300aa))) (q (q (w 0x2c1eb86a500c2 0x1541ae829c80ab 0x6845de40558016 0x221c46240819146) (w 0x80419080e91ca2 0x2c0408381041e 0x184004832307be 0x52602a83d70d4a)) (q (w 0x5240818e2b0fe1 0xc9c19280e91ca2 0x2041c08321067e 0xc8c1ef800b00aa) (w 0x8041eb86a500c2 0xb12004c009041e 0x14ac04e8a85054a 0x2de40aa400b8306)))) (q (q (q (w 0x130416c885b0df2 0x137c240817f183e 0x132c2574055838a 0x1fdc37c89ff02aa) (w 0x294c2a680551002 0x307c38286fb07ca 0x137c0e2848102fe 0x71415883e480ab)) (q (w 0x137c0e281f48103 0x35408a83a2813b 0x2b8456185750dda 0x24e410385e318b6) (w 0x51c35087330c16 0x144c28a85190582 0x1b8451987230fc2 0x1e643ce879f0266))) (q (q (w 0x534518893b19ba 0x24bc495886d1d36 0xa5c13784df038a 0x1844538145041e) (w 0xf5c24c8005127a 0xb4208ac0090d4a 0x152099c7991466 0x2bc1f187f7075e)) (q (w 0x24ac43680db0a36 0x23a426f81c5125e 0x2fbc29582a2815f 0xcdc176818f043e) (w 0x21b449e83d707ca 0x51445381c5125e 0xdba0a3c36b1192 0x12040a387a10ffa)))))) (q (q (q (q (q (w 0x6d426f81c50402 0x45447480af1192 0x1844538145052e 0x14004893d041e) (w 0x51e35283d70932 0x1a8430e82b717dd 0x23240da81470a26 0x24f414b8115015e)) (q (w 0x83c03088a7028a 0x1a941eb8499000a 0x214c01441478012 0xdcc3c287830ffa) (w 0x1cac6d6816903de 0x120406a8c1f0e0e 0x714529854d0aa6 0x113a014c69309be))) (q (q (w 0x1e8451989ff0ffa 0x120401487990f36 0xb62014c4df038a 0x33443cd87f710a6) (w 0x127c61a8939001a 0xa428985150a32 0x37c0a383df0d26 0x24ac43680d101aa)) (q (w 0x2bc26f81c5125e 0x51449e8297022a 0x241c1078061114e 0x1a941eb8499000a) (w 0x120419b400d8012 0x137c0e283e3013a 0x1c5c0f7829a8053 0x1ba442986330b2a)))) (q (q (q (w 0xc143c6824709f2 0xf9460f83930722 0x2b84216409d838a 0x55425580250b4e) (w 0x27fc39187e11be6 0x1e6c3ce879f1466 0x2fbc0b9809d0f32 0x30d4305861d1272)) (q (w 0x144c28a85190d42 0x21b41b581b50052 0x137c0e2892f1256 0xa5c08a80af1192) (w 0x1844538145127a 0x12640028907041e 0x3400486a507ae 0x7141f180548053))) (q (q (w 0x474708405589be 0x53c0aa8025142a 0xc14123885b0df2 0x24ac43683e5183e) (w 0x1a4c47481c5125e 0x15428a85190266 0x3401483df0d26 0x137c497892b10da)) (q (w 0x4541078297028a 0x12640028061114e 0x3600486a507ae 0x1bb410483a51271) (w 0x21b4123868f1586 0x2bc464892f1256 0x144c2608ca51466 0x1e643d087fd06de))))) (q (q (q (q (w 0x454474800d0102 0x514107893d052e 0x37c06a81c509be 0x12640028009114e) (w 0xa61eb86a500c2 0x2b0c49c82090dd9 0x19842c18633066a 0x24ac43680290912)) (q (w 0xbec05788c9125e 0xdbc289879f0fc2 0x3404087a10ffa 0x24f414b811511d2) (w 0x71426f8145041e 0x2445380df01aa 0x1a940308499000a 0xdb46e9402987ae))) (q (q (w 0xa40aa8025085a 0x13041b785131572 0x28cc39187fd194a 0x2043cc879d0f42) (w 0xa5c08a88e9001a 0x24ac436893d041e 0x229c26f81c5125e 0x12640028009028a)) (q (w 0x261eb86a500c2 0x14004813b126d 0x3635283d70932 0x2772014c2290b71) (w 0xf5c24c80090006 0xe0446e40038d4a 0x44c5d589ce80ab 0x1e6450486f1167e)))) (q (q (q (w 0x2c6f681af07ca 0x332474c803913b6 0x9bc1ef805502ee 0x3403088bb06ce) (w 0xc100832112a2 0xf5c24c8005126e 0x244ee891b0d4a 0x126400289370646)) (q (w 0xcfc00486a507ae 0x1449b80030402 0x2435283d70932 0x140f989368007) (w 0xc35283d70932 0x16402b40038012 0x2449b891b064a 0x1a941eb8499000a))) (q (q (w 0x394c191892c8017 0x1449b800b055e 0x23f435283d70932 0x1fc2001c0090006) (w 0x264738237044a 0x8ac11182310f2d 0x177c61540098012 0x184c1b8400b8b26)) (q (w 0xff42e4400d8422 0x31a4001405587f2 0x166034816280af 0x1a66ff880511d1) (w 0x38a2040c41b0869 0x1784006409d9a52 0x279c01c8956801b 0xc7204ec09d1206))))))))) (q (q (q (q (q (q (q (q (w 0xb1c16280af8542 0x15e02b809c81ab 0x2761fb83fd0b55 0x50a06fc2490dc9) (w 0x2f7a08ac8e301e2 0x123c23b847b08f2 0x148c5f7411d9356 0x1a7434f8a830c3a)) (q (w 0xe445f4133920e 0x148c46b41439152 0xe243f241478c3a 0x4ca0a4c6d50716) (w 0x308a099c2b31df6 0x51c34e414d8c4a 0x2bfc45e41478d3e 0x354400141698daa))) (q (q (w 0x2afc001405780ae 0x27fc2d4400380ae 0x36dc597405793f2 0x188c30d8cb482ff) (w 0x164c6d841839602 0xc141f2418f819e 0x19c425641bd8382 0x79e1908cc68383)) (q (w 0xd220f7c3d71a15 0x1c1a541f5800e 0x83e2958c348413 0xa62123c049162d) (w 0x1c600427999ce 0xa6633a8914852f 0x139214ec2151635 0x11bc45a42a389da)))) (q (q (q (w 0xac633b8de8854b 0x1ca159c5df174d 0x1c524407386b6 0xade2ee8a7c856b) (w 0x3332160c235144d 0x19d44db42c787fa 0x1fe226807e85a3 0x1552129c67504a5)) (q (w 0x4ec4ef42d98092 0xbee2ee83708277 0x10fa19ac35d088d 0x19ac3184337800e) (w 0xac626c82b086db 0xaca1b7c4d91dbd 0x19d401c42b38cfa 0x8d611a89a88073))) (q (q (w 0xdb2006c2f90019 0xd403f436d891e 0x282465f407f95e6 0xdce004833e86e3) (w 0xc845ac839516ad 0x24ec1ca8b428723 0x19d435280070722 0xc8c4a043918006)) (q (w 0xe8e1928cd88727 0xe961b3836311d1 0xeb64ea812f1181 0xebe02480470b99) (w 0x50a1e8c5f11179 0x50e3528eef0b82 0x50e0a18495117d 0x228c0d08323177d))))) (q (q (q (q (w 0xc841c888b70286 0x68601c894c8287 0xf8e0308b071395 0x1a941eb894d0cf2) (w 0xfe61c881430642 0x2c1c4ab803918d5 0x42318b5687fb 0x1a941eb826f07fa)) (q (w 0x50c1fc84f50642 0x58c2c58afe8003 0x2c1c48184b700da 0x23aa1fec4f50202) (w 0x18433c8b5908fe 0xf5c1fc800107fa 0x60a183210d4a 0x50e07981051061))) (q (q (w 0x1c00184f3116d 0xe2c45043f9914e 0x50c50b43fd8a76 0xe2c45288a1065e) (w 0x2c941be83891156 0x1c00188b707ae 0x1c00188b707fa 0x445383f91182)) (q (w 0x13ec5a180608287 0xe4449943f989da 0x1a941f143fd8002 0xff4003800307ae) (w 0xa8c49243e38286 0xa8e35286791686 0x1a941518d5d00c1 0x1a721fec93d07ae)))) (q (q (q (w 0xbec4ab860b0daa 0x10b610a83010072 0x18421681491205 0xff42c680070d4a) (w 0x41eb814307c6 0x284c36a8c6a885b 0x1c35283d700c2 0x50c1f183fd085a)) (q (w 0x10b61f18a9f0002 0xf5c030816913c5 0xff421680070d4a 0x5a6000814307c6) (w 0xa8c1feccf700c1 0xff2151c6a507ae 0xa8c00386a507ae 0x40a183e302d2))) (q (q (w 0xfe01f83fe8003 0x334a0a1c26506a5 0xffa0b4c33f064a 0x99625a8d9901e6) (w 0x3d2151c52f148a 0xcbc15140f59b32 0x10e02181528547 0xa8a0a9c1050319)) (q (w 0x99425b42a39136 0x24cc5a1800284cb 0xff6003800487c7 0xd761eb835d04f1) (w 0x2712151c2a31045 0x24ca216cbf90006 0x211a21fc6a5000a 0x52409944478c32)))))) (q (q (q (q (q (w 0x1c21f41338daa 0x6844e4443f9266 0xc9c192883c8343 0xd8c0a2444f9c82) (w 0x84450341458272 0x95c59f42f585ea 0x4961d0812484af 0x2d520c7c5dd031d)) (q (w 0xe44ab445b87ae 0x116a231c90313ce 0xa237c4f30d4a 0x120635289cb0ed2) (w 0x23e2245c5f11539 0x1a9421644918722 0x1435283e2885b 0x1635283d71686))) (q (q (w 0x118a0d0c3910341 0x116c1f1cc690642 0x116e352848109e6 0x24f4151c2a30bfd) (w 0x120427b845b07ae 0x118c237800488c7 0xc454b445b88b6 0x10e421980b900de)) (q (w 0x36cc058406f8822 0x13345e18a2b0356 0x52a231c4231542 0x116c35283d707c6) (w 0x13a41eb82a287c7 0x1c00189cb08b6 0x116c0a583e3127a 0x3a520a5c6a507ae)))) (q (q (q (w 0xa8e6cc84b5081a 0xcd21f1cd510295 0x270c4a683a10602 0x141908b570006) (w 0x12441f186a5085a 0x28240e443358002 0x19e41808a310f32 0x6844e2894d0742)) (q (w 0x424883670722 0x6861f1833509d2 0x6841908391087d 0x25420d0c3e307ae) (w 0x1ba0e4c9db0072 0xf92037c4f30be2 0x4ec74c895107aa 0x4ee352835d139e))) (q (q (w 0x253c4aa854f03d5 0x28c41ea89d283d7 0xe4c0f583010072 0xd741f18c270276) (w 0x52c56280010642 0x49201cc1a109e6 0x23f447d88eb09ba 0xe2092c6a516ae)) (q (w 0xc841ae8125092a 0xe60d083e30002 0x182c1c58a2511b9 0x276c49b89d91d4e) (w 0x316c05f413b9d32 0x27440678215197a 0x16dc4c789d3126a 0x1a3c65e80be819f))))) (q (q (q (q (w 0xe9c7818eaf13c2 0x16dc06784dd15ca 0x28cc53d874b0fc2 0x1e6c3ce879f0dc2) (w 0x41808a310f32 0x126409d86a51686 0x2fe7478001074a 0x23b429d832f04c9)) (q (w 0x219c474838b118a 0xb8c0378ee7017e 0x401c84f30272 0x12541f1814b0342) (w 0x182c17d40cf8342 0xe2c12d86a10602 0x39ec4928955042a 0x1bc05f86a50742))) (q (q (w 0xe94092849905c6 0x4e401c80cf07c6 0x72c0a581a10002 0x3a4201cc1a109e6) (w 0x28c43cc8a3306fa 0xca41ef86930602 0x68477383210276 0x299c00083e30296)) (q (w 0x3c4a05fc1a109e6 0xe41ca80bf0642 0x247c10080d4817f 0xbd450380710c16) (w 0x28c02d870915c2 0x25544f08cbd0106 0xb443a587e11336 0x1e7c3d08a091466)))) (q (q (q (w 0xc0451887990f3a 0x3a3c3528b5907ae 0x25542a4825480e3 0x282451982d10d6e) (w 0x28c41ef87990d26 0x3a3c1c9830100e2 0x7245ac841d06ba 0x4e43528db50846)) (q (w 0xe45628c27017e 0xf8c0a581a109e6 0x20e01c8c0f0002 0x1c41d083511249) (w 0x32cc1ef4071838a 0x10a425a853b00e2 0x7240418c0f180a 0x10741ae814b09e6))) (q (q (w 0x1a9405f8db50846 0x409c83e30342 0x184456c40718072 0x6f460f8d19090e) (w 0x204c3cc882910aa 0x23fc7478b2f05a2 0x2404478886511ea 0x23ac1d08c0f038a)) (q (w 0x1074211807111fa 0xe405f835d1b6a 0x4e435283e30342 0xc8400240398002) (w 0x1601c8a9f157e 0x95a038cabf0071 0x47c038842d1c2a 0x13c4a689c30742))))))) (q (q (q (q (q (q (w 0xc00081390072 0x6352800516ae 0x60008a9f0071 0x1608f84dd04ad) (w 0x601c8d550001 0x20c201cc4dd1451 0x2482038c015001e 0xb1c2d74083959e)) (q (w 0x33e14f81f6817f 0x23f206ac6cf1591 0x34fc4d541259ca6 0x1b3c594413b88ee) (w 0x686273855e8297 0x4ea0dec1931d69 0x19c430041c988f2 0x285401384ab0cde))) (q (q (w 0x554649855b0b06 0x9e38587ef18be 0x3564ea80d513b9 0x72e2f1821104fd) (w 0x2b2c5418b9b0a81 0xe64191896e83d7 0x1a743018bee84ab 0x255a12bc6c91d16)) (q (w 0x95649e832104aa 0x79c484823701d1 0x38ec1bf83990642 0xe6446540e982ee) (w 0xc8c19083df0702 0x95c69e40e981d2 0x95412dc6c91d8a 0x1a7a14fc0e9072e)))) (q (q (q (w 0x24d414f86c903d6 0x9541cb849901d2 0xb46244858483d7 0x352c2a486c90d85) (w 0xca4492867f023e 0x32cc464892701b6 0x123c26d80e9053e 0xe5c1ee825503d6)) (q (w 0x3a40a2834f01d3 0x4180802681d3 0x1c9c3b380e106c6 0x7143b787fd0dee) (w 0x137c26d80d4804f 0x13a40518eca83d7 0x53c0aa8113142a 0x9564ea89bb1136))) (q (q (w 0x82c21e841513c5 0x30c2c186e5090a 0x1cac3f9816b0ab6 0x226438386ef0dd6) (w 0xa7e010899f1376 0x144c267819d0311 0x2842c2856302da 0x17dc14f80a30912)) (q (w 0x1fe462f84e900ce 0x1c7c390872313fe 0x226c070836304aa 0xdf41c583dd03d6) (w 0x3541cf839d0042 0x4194895713aa 0x1ec481822d01de 0x220441183971a22))))) (q (q (q (q (w 0x6261eb80e90bfe 0x285427486071ba5 0x1ff40a781550226 0x62419d876f0e4e) (w 0x7ac4dd80e106c6 0xe7c1ce802107ba 0xca44ab89d501aa 0xf5c2ff83971a22)) (q (w 0x303c74740d581d2 0xd0c102874d072a 0x26ec070814f17ca 0x278a0c4c26f133e) (w 0x1c844fc8b49181e 0xd8c4ea80d50312 0xf741ed81eb01c2 0xe741cb8d110042))) (q (q (w 0x3a42ff832912ae 0x60c4f140d587ae 0x15b43308cb10b52 0x2c8c31782010a26) (w 0x1b0c363833b19ca 0x15244fc89ff0fc2 0x53c6a587210e4a 0x255c06a848f023e)) (q (w 0x208c2ff88810652 0xf5c0f583db07ba 0x3841b18007072e 0x267c4dd889901d2) (w 0x135c69c40d58002 0x1f8413884ae8307 0x1fdc3fd89ff1882 0x4c2bf8a69102a)))) (q (q (q (w 0x182c5ca8eb917a2 0x144c5cd8331065e 0x3a2c34f869d07be 0xf741c4837d0292) (w 0x3841b1818307b6 0x152469e862f01d2 0xe5c06a86c90d86 0xdfc1c0850c81ab)) (q (w 0x3540008b0c81d3 0x62664b86848307 0x25641cc832312e1 0xc8400080d5033b) (w 0x28ac5578b4683d7 0x398419482a706f6 0x25c429a853d0a56 0xdf435088e51246))) (q (q (w 0x7ac49f838b0712 0x275c4f583970272 0x1aba102c0d50002 0x1b945a580c30e3e) (w 0x44d189bf113a 0x1c9c1a186ae84ab 0xcec3b3876f03ee 0x1cac0b582550416)) (q (w 0xa5405186eb0e0e 0xe7c2b0837b03d2 0x3b040b980b5073a 0x2564010807b09fe) (w 0xcc419487ff1cc2 0x25c4197861d0c4a 0xdf464788e51246 0x2c8c36a838b0712)))))) (q (q (q (q (q (w 0x7ac49f8b3301c2 0xf5c09c82050d32 0x27ac4df889d072e 0x60c06a800113ae) (w 0x28e190819c8043 0x1ef42b685a70cc9 0x27fc02b87e11d0a 0x352c19d87210e4a)) (q (w 0x47c47989e50d5e 0xcc43ff89591712 0x248c4b8832f0652 0x2d0c070838906fa) (w 0x3afc4ef80a3127e 0x268c4df889d11ca 0x12fc00080d513d6 0xf6401084db091e))) (q (q (w 0x24fa010c3dd07b6 0xe041c589710646 0x8600080d50042 0x15e3e98d0d1545) (w 0x107467489e317b6 0x240c36789570342 0x231c74581468147 0x146405440b58d96)) (q (w 0x3563648b0a8153 0x350a0a3c84d03e9 0x8ac72b416b8602 0x144c0198a748307) (w 0x914058843915e2 0xd1c1a580d100a6 0x44c5158b150086 0x1c8c2f58aa10846)))) (q (q (q (w 0x1e744f384e91412 0x137c1f28d430f32 0x4e405189dd038a 0x255c010849907ae) (w 0xaca019c9030602 0x2ecc4f189e71af2 0x2772021c6cf19d2 0x1f7c3cc80431462)) (q (w 0x33d43bc8a090a92 0xc0401989d5167e 0xe0447181831206 0x255c191808307be) (w 0x3762021c3210042 0x9c375833b0ce6 0xad408b811b05e6 0x71426f80e10042))) (q (q (w 0x158c5048f36804f 0xc4474b80a10f32 0x3bc136828d05da 0x3444116807b00ce) (w 0x27542fb84e91542 0x255c15a8113023e 0x27740e284df0652 0x226c01081390296)) (q (w 0xcbc49e80e1000e 0x2ac40f78d1b11c6 0xce194803280cf 0x47c4ee81c50569) (w 0xca449e89570296 0x19c01989d509b6 0x346c49e88e301c2 0xce010804303de))))) (q (q (q (q (w 0x96a021c11f0569 0x3aec01940678646 0x28e06a80328107 0x109435f832304ad) (w 0x3afc03383cd0146 0xcc364869f0a56 0x178c554881480cf 0xc941938bd10026)) (q (w 0x95c301865f04be 0x15fc2a486bf0c5e 0x1e7c3d087e10ffa 0x71426f830107ca) (w 0xf7c1bf82a50cd2 0x3a2c041802100ce 0x5dc34e860b0a26 0x1b2434f852b1d7e))) (q (q (w 0x339477140678066 0x35044ff8c410be2 0xc041f28b0b0f36 0xe241528669038a) (w 0x3afc295806701c2 0x3a2c041802102ee 0x1b2434f85130d3a 0x33746a040678066)) (q (w 0x1afc1e58c290b82 0x4cc2a0850b1736 0x1a7c74584990646 0x19c01986c90d3a) (w 0xf9430b86be8147 0x309c18085e30a16 0x2d446288df11ae 0xdfc1c08a690c3a)))) (q (q (q (w 0x20c01083df125a 0x1a74305869f1d16 0x2c603380330d92 0x309c534884b1471) (w 0xe240a488c5118e 0x2c405180e10716 0xcc04186c900ce 0x129405f40338042)) (q (w 0x512033c5190a2a 0xce019835d0642 0x27a44eb84e908c5 0x4e44ac816b167e) (w 0x3c43ff408387ae 0x3afc04140a38206 0xc041f287991412 0x3a459181c50042))) (q (q (w 0xe044728e59120a 0xcc191897113d6 0x1ffa041c3210002 0x2c61978b890662) (w 0x82c0f881470675 0x9c04787590536 0x26fc44e830505e6 0x25c405889e51346)) (q (w 0x10c1c4892306fa 0x71401082b50236 0x3afc4ef84df01c2 0x24fc4f5838b11ca) (w 0x9e01980010106 0x1bec2ad8dd300bd 0x82c37286df0fda 0xcec3398c5f02aa)))))))) (q (q (q (w 0x27e44ff87230ffa 0xf943cd879d0f42 0x10c08b811b004e 0x268c44e8021056a) (w 0x277c26f81c501c2 0x25c405889e51d7e 0x23941c4892306fa 0x20c49f89eb0716)) (q (w 0x2562013c0330002 0x20c49f80271dca 0x28e2013c0330002 0x2c44f28027042a) (w 0x8475f89df038a 0xe2c47289eb01c2 0xdf44b883891246 0x40198083127e))) (q (w 0x9e10d8dd88043 0xcc010834f1665 0x240a010c3d70002 0xce01089cb153e) (w 0x1a7c29d844f11f1 0xe2452189328107 0x8401986c90106 0x107)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,69826907906113),(2,314472436869225418940884639769),(3,974901),(4,815242252061605928),(5,13134568225872583958569),(6,572013784303247401),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,5704785945),(19,119989614136321549866778630),(20,1062977070777671843),(25,138542827503641),(28,106390158035981836828803097),(31,887299847174111366),(33,217903743338447538825491324948),(39,11342643257),(42,13208400242012188368963),(43,31133566412665653113053225),(44,7969754636150751002769),(46,1188963496839159812),(47,1188972292932182020),(48,1144037463540572278),(51,3969674219586561100392815582411545615609675780),(52,864791196094234681),(55,1031441425945133208),(56,89070643503128),(57,10920936398135492943908),(58,886400735498763035597200678959),(59,869294795788623926),(62,8707786535833684967581),(63,626468691170166277785617924245),(64,564565947730748943468252430468),(65,9408546578470516621337),(66,58491711129414101500490109144608718865),(78,1603340847951945795),(79,869299193499590809),(80,95668115996806),(81,9371761230047985442942),(84,102762421346443917250895892),(87,58035339221018021035573392),(88,76776124629457380243120254),(96,255046175757382102974789394468),(97,15237393441090730926099),(101,117658147291287),(103,68627439702931985981920765758104961059),(111,982944340497942096785744904196),(115,649850701383660171078099892989501410040424495301372542982),(119,6899870508621260685452),(122,8117540287061851127942),(127,864793942591307840),(136,7822230225905956069522),(138,1135006622772535324),(142,7895778487776479715407),(146,1008905832870182952),(147,8080516172533394940038),(152,76775054668777454925562039),(154,963857191877664914),(155,963870386419851410),(157,103371053314990781107970127),(159,8560081978854747472005),(161,855784546259722390),(166,76473302901278405414985782),(169,8117526747124300087429),(178,139102986543277),(180,99516809453652),(183,9445881514501187780822),(186,56220954281838906400981132),(189,9335106465116410019864),(191,108206830817292899448561687),(196,140754535039016),(199,38387896264763852810911806),(200,12986944727638819987479),(202,9371761230047717007486),(204,9445881489758753128582),(216,94569342091308),(218,139101979648157),(220,1135035204906491929),(222,84628054283738580041015316),(224,12544231877068844466196),(228,12618536781614682906703),(229,89464237146013418689732646),(240,1013416029299327112),(241,1013416030708703366),(243,12147785782),(249,12147236909),(250,11437260579666835972134),(252,8560329690579020873893),(254,126456052408487),(257,732891937394538163725098360867),(260,11437260579666835972118),(263,1139536614504374429),(265,16912965686),(270,12147236893),(271,9335110950025614958756),(272,292187098716354298092433571910),(282,8486533698287962366085),(284,125906229297196),(291,459406197741830160),(297,15237582619218283315238),(300,10847144907794660253730),(302,6494042136800291741832),(303,1153061709319815390),(306,8117540287060576018566),(307,819750800968704162),(308,1035923583082487970),(309,1035927981128999074),(310,1035927981531652258),(315,1135028062309236820),(316,864791187838910489),(317,102816417234996),(323,9445881489758954430598),(327,76473302901278406086074432),(329,139103590523037),(331,25691703047370651400871958),(332,13208440770560342286377),(334,32644797613767974376046633),(337,1053963273715253461),(338,76473302842704113206362140),(341,4706083593994918269281531493286020),(344,12618144956902162473030),(345,13208364209366676987945),(347,4685936921014551617581),(352,1044961018973954181),(355,250093812170447533423001124868),(360,12986944727638819995665),(364,314468810017993117254992379920),(369,15436792007),(379,479166756170136186004127616116083961135121),(381,4685959440113609343012),(395,105564995944616),(397,972895729294188676),(399,138554371768492),(409,8634058123377506697396),(411,8377170021389559996123254727565365),(412,9335106465118758871104),(430,100059920670745),(438,3991974965117418985082538829284846701643874308),(439,12544222867120810532893),(440,124825944586065824656515113),(441,815232906212769832),(456,8523522113),(458,1892567),(461,1008905833943924764),(465,1035927430097584156),(468,93696104717478324525588505),(470,1135007721545449496),(471,13208400238713586335751),(476,869299743993495686),(487,864796144299327633),(488,128103306002456),(489,9371810785588483047585),(495,1523770),(496,314473646569880363703126909010),(506,19607898005299889564447825843500253192),(508,1144033615250096281),(509,12544740816812287483957),(510,9371954912322101698613),(511,887298196832829572),(512,109412279795844),(516,1139539363417989148),(517,1459221259950268420),(525,1026937276964839556),(527,21878194247),(528,21878325319),(530,1008928926708973726),(533,1044962119425327273),(535,8560266639634079228068),(544,1135035763789561884),(545,13134568224772870971428),(546,15053020595190753755202),(547,76473302878760409291653204),(548,923326993851793540),(552,125906229297285),(553,986377388634980484),(554,1058434982672908420),(556,128657491853447),(558,487779811276433495111491682324),(559,12544182333624451440660),(561,5152304035333489993608166747906200),(566,108312365498509),(568,71334482607099957166186636),(569,99517144924204),(574,972865490979594373),(575,127007888580761),(577,12544200349672429494291),(581,1876181),(582,123159329734800),(589,99517413400709),(611,846786653429897556466059370521),(612,12618104422856315822087),(640,12544213862120780636180),(642,1769969634238832644),(651,106390158035981287140098077),(673,1135030266232471708),(675,103367511405016791560798230),(690,139654017663150),(691,1144037465621479582),(711,17181745367),(715,99516809453721),(717,255045572327589054522597621764),(724,3791545929739032714090646036776850379340193798),(728,4685936921012739637293),(731,210015244378174),(737,8412530538214551486492),(739,869290396399902854),(767,138551351525429),(775,13134563722822712401961),(790,4685950429615417294919),(794,126458267181158),(805,131407344877742),(806,1004400035360940166),(819,15436816583),(838,139103792013528),(842,14462706750640181534754),(849,139104060408001),(853,30528771542542449430142981),(860,1720444884026638398),(861,12581116359116990382112),(862,141302680789094),(873,99516003303448),(880,3383639),(881,14499438098204019703812),(885,14610172612439680614406),(887,15089787958356128956422),(888,11437553315291949621270),(889,2892119),(890,3481897),(891,3514709),(892,3547417),(899,14462598659850004201478),(904,12482682909),(908,1076457628526428294),(909,30528623955077411604176901),(913,3449113),(915,3514649),(916,15101239489),(920,10847144907794660253733),(922,1878068122742440018),(925,30830228135087779023470596),(926,3186983),(929,2679079),(934,257508455088404769125328781332),(936,3547433),(937,3219755),(939,17181745368),(941,2576128492272046993798200681635846),(942,1896082521251922002),(943,1582186420220897410657437207363590),(946,3285297),(952,3547445),(955,76472638606797828695203973),(958,3547447),(969,1582186424452580546205703156662278),(970,3350847),(971,774708206148550700),(977,126458400653398),(982,100615514914840),(984,3252551),(985,105565397712954),(987,732891636823294734149783724068),(988,14499618272979467206722),(990,102761941677051505598177305),(991,1153027620231028905),(992,105565599793205),(996,2793753),(997,3449173),(999,11437445227251558039574),(1003,29319919505400515398967321),(1005,3514711),(1007,3481959),(1008,3481969),(1016,756693807639068712),(1022,3514721),(1023,1144003375592931454),(1027,3449189),(1028,2190757759251544686370865824809028),(1031,107900983327660189825122374),(1033,3449191),(1034,1026909785281298532),(1037,729668911339962396),(1038,1035916984536039526),(1039,963859390498111574),(1040,810737003167514676),(1041,138551351279669),(1043,864780198695960640),(1047,819744202422255670),(1048,729666712316706840),(1051,1860053724232958034),(1052,138549337931908),(1053,1148557009174143198),(1054,954852191243370580),(1055,12617996332616766644249),(1056,70125962651879894840049796),(1057,65893984305373307922112576),(1058,12147785786),(1059,1053962173800874068),(1060,120409073696900),(1063,129757876101284),(1064,869299193298362528),(1083,837765198806908986),(1086,117659959255191),(1088,138551351410741),(1089,11437553315291949621286),(1112,119311239397460),(1126,1053967671761666148),(1129,797232803100295327),(1145,765076263939606970228950638612),(1147,963875885588340800),(1160,16980345025),(1176,3456776132010745006495470458885729253035474948),(1187,756688304644497463),(1189,783714856385847430),(1199,6862999532423120715841),(1201,1053962173263577112),(1210,1148524020670529670),(1212,1148522920890466438),(1220,105015240040582),(1222,3023145),(1224,93998336303003415255498774),(1226,267426182052032283734584959017),(1228,4058747622506749075497),(1232,51509978354137316664319499288317132804),(1234,141304223498304),(1238,869299743725060230),(1240,869292046472691846),(1242,7748727257969557970344197315289110),(1244,9445602261084298018950),(1246,1148524019462701190),(1248,8117346601489736605829),(1270,1135007171856506933),(1272,11437373174605389684767),(1273,13208337187768711438383),(1274,4259615215969825411185515176203802978713583622),(1275,17247764544),(1276,3416373),(1277,1153060608667295957),(1278,2150158270771006118228631549427716),(1279,3416405),(1281,3481957),(1282,869290396399935622),(1284,3383607),(1286,3383655),(1288,33249445000048514215288873),(1289,17181614233),(1290,23575750763100529028571140),(1292,89464237146016167670128648),(1294,17181941869),(1295,3449175),(1298,139104060350621),(1302,1148524019731210374),(1305,3383679),(1307,1892505),(1310,77378373722802569438535814),(1312,17181761765),(1313,140754468642973),(1315,2150158270771006118235229424582662),(1317,1044931881915932808),(1318,17181630677),(1319,2548009),(1320,257522056795314166893839196185),(1321,2576168112700238546999185020272672),(1322,2576168112700718175857000131002448),(1324,17181769881),(1325,959366236701114504),(1326,141299324289076),(1327,954858789118541908),(1328,139103791751321),(1329,9445602261084029558918),(1331,1876184),(1332,140754468774061),(1333,9445602264932320256134),(1335,1876121),(1336,12544177830023884120084),(1337,1900697),(1338,70126110225840184721735812),(1339,1769641),(1340,1384601),(1341,3416421),(1343,574474000815766656490729963654),(1344,1067479020399337635),(1345,17181941965),(1347,869295345141858454),(1348,869295345141883030),(1349,10330573028832560971783),(1350,14496301120),(1351,70125667260751747770007684),(1352,1153061708312879287),(1354,1950089428534067220),(1355,127558718496932),(1356,16980443329),(1357,127558382788704),(1358,1900757),(1359,1745065),(1360,127008090284182),(1362,139103792013465),(1365,16980312257),(1366,103367511432038939215175702),(1368,138550546104385),(1369,140204712984792),(1371,869292046204256390),(1372,16980344941),(1374,819754099502686233),(1376,17181253785),(1378,1139529467276206237),(1379,1139529467276009625),(1382,9445602263283052814470),(1384,17114833116),(1385,16980123817),(1387,140204713017537),(1388,13577375654783514107984),(1389,129757943210197),(1390,8560149534498828394632),(1394,14093884486098132590654),(1395,14352044320389790793794),(1396,54708579247453688683634713),(1398,65289927250954462520598674),(1401,9335110950025413558412),(1404,127558718095493),(1405,93696104717478324525719593),(1406,8707786537483153735837),(1408,15839568036),(1409,17181745377),(1410,17181630617),(1411,16980385945),(1412,2097305),(1413,2097367),(1416,12544200349672429264915),(1422,17281748935912820717339926705188552712),(1425,17248010336),(1427,7969961814377993765000),(1428,2097377),(1430,17181761752),(1431,1612358492500041798),(1435,106389051208817216625811481),(1436,1026915284315185189),(1437,125907236102308),(1439,11437373172956122243097),(1441,139652339499127),(1442,15101255873),(1444,11363649243207575085076),(1445,1582191373794443236556237485244420),(1447,3991994022093162792976291258330381132134219782),(1448,108864805871769),(1453,1044931881915957401),(1456,1044931881915957393),(1457,6899875012220888047756),(1462,7969961814378463568008),(1463,126458199982199),(1464,1026913077574344741),(1466,9335106465120168443968),(1475,123160135082128),(1479,1040453574210543766),(1480,1144019321196298385),(1483,8412471985915394564120),(1484,1153061708246114526),(1485,1153061707172241598),(1486,124829560836994051875856485),(1488,579412159930207684309101592716),(1489,138550613000324),(1490,130857454854359),(1492,7261417112055545935702818227322946),(1494,9445602261084297994374),(1498,819754098428944409),(1500,17181761749),(1506,126458400792672),(1507,1153061705292898438),(1508,138548934615099),(1509,262472608100405034160608231430),(1511,17181630633),(1512,1053962173263740972),(1514,17181761751),(1515,15973802150),(1518,140754400624726),(1522,3122224120148755144278218918196238449356472324),(1523,15973802199),(1525,1053962173263904832),(1526,140750373961792),(1527,1053962173263806516),(1528,141304223744064),(1529,139102985896000),(1533,732891937394475107832152924165),(1534,693275741697817789794676277265),(1535,2576128492272046993798200480104454),(1539,2097381),(1540,1144042963783704774),(1541,123157584019508),(1543,1876183),(1546,4058747622506614882349),(1549,15385021453372368330777),(1550,71284232806784039183714656296160665620),(1556,131407546204334),(1561,13134568225872584024105),(1562,139103590645933),(1563,841868748213791599531883995161),(1566,31133566412661804620914708),(1568,1878031834496139284),(1572,124827162323397161555517525),(1573,128105990373440),(1574,1607815856853909524),(1578,38387896264764402700894256),(1579,6004182572265814688314935103266852),(1580,14093884494344469569567),(1583,12544222869320035377172),(1584,1603340298196131876),(1587,1720444884832018526),(1590,1724945735411843154),(1591,810717758425079833),(1592,1144016568389738549),(1593,11474298200046774444057),(1594,1053962173263708200),(1596,99517413359749),(1597,99517413433477),(1598,815243902067245096),(1599,7971868418978875625020946746196004),(1604,1720444884563222575),(1610,1720480069539807335),(1612,12986944728738332057677),(1613,1585320401054588960),(1616,202317119479856),(1619,815240603533221912),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,105564659392553),(1623,59489240992254490302778614926650187801),(1630,732891939054749633958316810245),(1631,93696104730989123407831081),(1632,254443782487278882599412736104065745586019662980874256),(1633,202317388120143),(1637,115457101795695841518247991),(1641,815240603533221972),(1642,117659959279767),(1644,8486317514509389709340),(1645,4685936897923196837929),(1646,128105185067060),(1647,17114529985),(1648,17114661057),(1649,38386973832960382882734105),(1650,12544200349122673451028),(1651,864791187838803993),(1654,815246101426765868),(1655,1035934024013185110),(1656,250093207596888775321025060889),(1657,15369773249),(1660,8560329690579020873890),(1661,38386973832960382815510553),(1662,8377209640306520406768162532155474),(1663,14093884496544365551703),(1664,11363649242107258019859),(1665,2892057),(1666,1153061708111528111),(1667,3800484173536548986921),(1671,26599504347340331794112517),(1672,16912965764),(1673,16912916534),(1676,519972560238955430832119850388857202802694),(1680,26307379271),(1681,140754602549415),(1682,122060220833990),(1686,125906229469332),(1687,13577299091390623776813),(1688,125908578640020),(1689,14295793812),(1691,8671001134076987064454),(1692,17114833112),(1693,2097365),(1694,140204713033918),(1695,103367511432038939215175750),(1696,17114833128),(1698,693275741697817783197606526996),(1700,38387195243427213963763734),(1701,19608019702233996458672799008914849812),(1702,1445715960774066224),(1703,8707908163812835106949),(1704,2072801),(1705,1391679362986426450),(1706,1761449),(1707,131407344877759),(1708,292187098568775839153142677552),(1709,140753059455189),(1711,2810165),(1712,140754468692181),(1715,1603340847884836900),(1716,14765695124),(1717,2393542227604802124557605606162440),(1719,16980304065),(1720,17181761705),(1721,2576170576490284032236265043787782),(1722,1153027618821611665),(1723,314467903545020866963161006102),(1725,9445881510102939951297),(1726,16980123801),(1729,16980287681),(1730,17181941853),(1731,102768140539667759325454356),(1732,2097321),(1734,314470320990737138909272211462),(1735,89464237146016167670128678),(1736,103370499912668569821437974),(1740,120960776315013),(1741,1139531116745236628),(1742,2150175607069896720337866078683142),(1744,14093884494345342271579),(1746,9445872502351177424948),(1747,140202028310681),(1748,15504023768),(1749,17114603673),(1756,68625776815220554741249453833562021926),(1757,141301472280660),(1759,51513264203534960211449011569676173332),(1760,1582191373794258791636246970105860),(1761,1603338098971156525),(1762,17114603736),(1763,141295700672576),(1765,15101075625),(1768,17114341545),(1770,1657384043479703561),(1771,17249067104),(1773,108203214755541699262816303),(1775,7969817686545936883848),(1776,25390246427773483714920452),(1777,1387190602604912676),(1778,93095405650613499914002468),(1779,855784545655709849),(1781,7221379650771543236786418746949652),(1782,8117522257818525302825),(1783,118761551200389),(1784,105563317280821),(1787,14093884494345342271571),(1788,15503917225),(1789,633901773416916892264778932308),(1790,954846687443263509),(1792,864783497632882741),(1793,972865490711134341),(1794,1153061707440677054),(1795,16912818260),(1796,1044941227764777105),(1797,96768365985945),(1799,11341864985),(1802,1008923978503487577),(1803,7896071203610115440665),(1804,13208400242012121243686),(1805,16980476097),(1806,1616862092127092795),(1807,141298787926060),(1808,12483289211),(1809,864790645130166336),(1811,139650124464182),(1812,1499194),(1814,138550613131396),(1815,1612358492500041766),(1817,140754468823269),(1818,9298028306845622673467),(1819,65139919988403118505392991128179048454),(1821,1482810),(1822,123157449801782),(1823,141302277341248),(1824,99517144998021),(1825,954862637677576276),(1826,141301472829524),(1827,141301471936576),(1828,8117553783565471350924),(1829,99517144924293),(1830,127008022913193),(1832,314466089639728553464271659033),(1834,864790645600198720),(1837,15570837630),(1840,1144042962843959422),(1841,534854781218009700555769921681),(1842,693275741660924309344107044884),(1843,140754468823213),(1845,972861633695227913),(1846,7969714099905545527432),(1849,140754602934335),(1850,1135006623510864018),(1851,138550613188765),(1855,693273020434064477219409018897),(1858,102762089264516544363667481),(1859,9335106465120168362038),(1860,1153060608197435597),(1861,17114833101),(1862,118761551274117),(1863,126459139391593),(1865,1053968771273293926),(1872,139654017663153),(1881,8412670144302153113621),(1883,16912818262),(1884,1053965472738410592),(1885,17114833065),(1886,1053962173935091798),(1889,9372085528807870210174),(1890,140754468692125),(1891,11437445230550093045801),(1892,732891939054745133107468615688),(1894,1878057676240756781),(1896,193132549882357630730099539972),(1898,128657693253660),(1902,1148557006153900166),(1908,1144013820953395326),(1909,1135024762365157471),(1912,1035945572240908312),(1913,17114833049),(1915,57733070796056225020788876),(1919,76776124651994073097543806),(1920,6899798442230055862412),(1922,846786653651262990050518360095),(1927,3137877),(1932,1144014922746675265),(1935,107598235323386772274356229),(1937,1153060608466002085),(1940,12147744891),(1945,8486533697737938059366),(1948,70126110225840184721973384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2461438 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c047ca43122d 0x20e01080330d92 0x2d675d80211c0d 0x2d4462838d11cd) (w 0x844e540838106 0x3562948e48817f 0x3a60da8dfb0d39 0x31d208bcebb0065)) (q (w 0x1a7434f861d0a4e 0x45c47c86c91d16 0xce01080830066 0x2604486821111dd) (w 0x436b890c8107 0x42c11485be822f 0x1b740178699104e 0x26042f88757087a))) (q (q (w 0x108c0628983165e 0x152469284cf083a 0x1a942c2857f090a 0x144c40c880112fe) (w 0x2b6c4c0402f8962 0x10742118983165e 0x107409841338866 0x260414c8b2f1286)) (q (w 0x17ac2f888ef1306 0x1a6429381330bee 0x319a098c6a50dba 0x163c4c189811752) (w 0x15c424381311772 0x25fc4bb8973090a 0x4ce4be885b1032 0x2c0454782290215)))) (q (q (q (w 0x1a645c380b91a9e 0x17c43ab86dd0262 0x3144c18b2f1302 0x3494267841d0846) (w 0xbc09985810a92 0x1a9443d81390376 0x5dc40c880112fe 0xbe4be84b10a26)) (q (w 0x40403080071251 0x144c01c802e818b 0x31445681bb1002 0x35ca017c97f0d4a) (w 0x31635986b9059a 0x91a098c2f90395 0x48e26284c30246 0x18a2099c4e30969))) (q (q (w 0x90a0a2c44b08ae 0x51e19e803b03f6 0x22040798227104d 0xcf4494803b1046) (w 0xbc4674149828e 0x8fa017c53b0966 0x34da0a5cc3503f6 0x2fac1c7890d0192)) (q (w 0x14ec2938537119e 0x21ec0a381490296 0x2a7c19e89290076 0xacc32887b68077) (w 0x51e27a8d388193 0x44e680211185 0x52e06d8e648293 0xcbc1988105104d))))) (q (q (q (q (w 0x60e2ae883a82d7 0x60e0c18d571c09 0x261c33a8b0700c1 0x28dc4c184fd1a72) (w 0x23ba0d0c985033b 0x250c6718cfb1c1e 0x383c67388ee8397 0x67e0cf8ef683d7)) (q (w 0x37ba0f7c4f31d19 0xff44c341f18212 0x8163fc803883ef 0x164c2ef880f1865) (w 0x306c3904229800e 0x24c2115c48f0296 0x39ac140423f8752 0x1df43a8833b069a))) (q (q (w 0x187414742438ee2 0x90e1218818848f 0x7da12ac0d91cc9 0x9fa12bc6d50d92) (w 0x1a4c665425b841a 0xec5ba84bc84e3 0x104456d8a970c32 0xc0c141403b8be2)) (q (w 0x18e412785ce8507 0x1a9427981f6851b 0x28cc4da428f8ad2 0x1cc214ac6770dc2) (w 0xffc25a427384e6 0x116400e80130036 0xa7e123890c8537 0x49e0b981270315)))) (q (q (q (w 0xfcc1f781df0771 0x1c3498836856b 0x940528a1485e7 0x53c0de82d31b7e) (w 0x2cfc1a6833b02a2 0x1f4450487710df2 0x47c07080070f8e 0x130c08c873a82a3)) (q (w 0x1b3c50942f5898a 0x1b545688060860b 0x1b4436143358dae 0x54e03d8152868f) (w 0xc9466c8c791039 0x89440e434b864e 0xe8c19f434f846e 0xcfc07e881c86a3))) (q (q (w 0x477989e886cf 0xe364c18021117e 0x260a1c9c6c91a75 0x1b3c36d89e90722) (w 0x8163e582048723 0x276c61b81bb0a36 0x146c59b439993a6 0x3ccc19283668743)) (q (w 0x3904192881c874b 0xea635e83f0874f 0x27841a883271e65 0x8c4084833e86a3) (w 0xf2e1938325103a 0x42419f803f1a65 0xc941938897103a 0x13f435e8686879b)))))) (q (q (q (q (q (w 0xf6636089e887ab 0x25b43438ce30f45 0xc6416f83d90646 0xea435e83ef0176) (w 0xf5445f835f055e 0xf66480832112aa 0x274c61b87c90295 0xb644f443dd8ad2)) (q (w 0x151c22f85010c1e 0x1b844ff8a7b0d8a 0x16c38f87210a92 0x3a3c58e814f1a96) (w 0x136c24782ed05be 0x33bc1f78b6f023e 0x238406d8391168a 0x276c0f181dd0592))) (q (q (w 0xf5445f835f07b2 0xc844aa88970422 0x27242cf83a9035e 0xfba164c901079a) (w 0x26c18581e50722 0xf344e483a9012a 0x276c31a83dc85bf 0xd2c0bb82df03c6)) (q (w 0xf344e483a9112e 0xd7c09c82c9123e 0xb7e480832112aa 0xc9c192834f06cd) (w 0xb2448f82df117e 0x55c12e881c8593 0x55e19f80fd01da 0x8c411183271039)))) (q (q (q (w 0x171c18681570447 0x55e16483a9112e 0x26c04a839103c9 0x79611182c8812b) (w 0xea404a81770745 0xcfc0ab83cd1392 0xe6204ac3ef03ca 0x238436889e91aaa)) (q (w 0xfbc04a8a0503c6 0xf344e483a9112e 0x2560ab88bf0592 0x28b44f48bcf0731) (w 0x2adc53581d311c2 0x55c45f809507d6 0x27241d488970592 0x301c4f04095879a))) (q (q (w 0x303c1cc4157812a 0x27240ab86d113d2 0x2544f08351079a 0xe4458141578ad2) (w 0x27244f0815713b6 0xe920abc095079a 0x27840ab88bf064e 0x2c2445f4095812a)) (q (w 0xc9c1d341578d7a 0x355402783dc83c7 0xf2c4e481e311c2 0x55c09c832112aa) (w 0x97c6bd842483c7 0x144f483c715a2 0xd7c58589d316de 0xc844aa81e31202))))) (q (q (q (q (w 0x1af40ab8095072e 0x276a04ac9e70ad2 0x25635e80951652 0x337a0abc04f1201) (w 0x6dc73f41e389e6 0x30e0b380c2836f 0xe320b3c3b106e1 0xe4c4e489e7012a)) (q (w 0x2544c1800113d2 0x13d4345409593ce 0x436489e883cb 0x1a7a111c6d71306) (w 0xd940ab4231866a 0x55e45f80951276 0x18212ec6d71425 0xee212fc6d70d92))) (q (q (w 0xb261f983f10626 0x197a16fc4eb16d9 0x182189cd8d018a 0xd2e0038ab314c2) (w 0x1c2b4825f1611 0x5be364816e869f 0x88e4f382230d3d 0x14f42958e671d25)) (q (w 0xca44aa43518446 0x278458589d319e2 0x2b344808e1b0c32 0xd4448f838312da) (w 0x14ac29e89c91d26 0x25449d88970a76 0xf721a8c9e70446 0xca44e489551616)))) (q (q (q (w 0x2a0c30e8e930a4e 0x25b44f382231c36 0x23841c78385123e 0xd4604a893b06a2) (w 0xe2c4e4853b11c1 0xd444c183678042 0x279c11180951276 0x260c1b389e686a3)) (q (w 0x88c35e80951276 0xd3c49d422386a2 0x279c11188bf012a 0x97e12f86868447) (w 0x24ec003856913ce 0x171a04ac4fd012a 0x1b409782df1512 0x88c04a815685bf))) (q (q (w 0x2546a889da812b 0x115c0c1409593ce 0xfc418a83b882af 0xca443b4183856a) (w 0x21cc04c80970122 0xc5600781e68447 0x14402684e109a1 0x54190895e869f)) (q (w 0x88c1b5800f002e 0x5c00a882710e6 0x14ac22c4351801e 0xd9e0da869f1cce) (w 0xe143cb881b0dae 0x5c00780150706 0xd4418a886f1136 0x1b3434f42238446))))))) (q (q (q (q (q (q (w 0x2160e18084862b 0x966210874304b1 0x1c21a8c17d06f5 0x1c641e84fd0042) (w 0x337a1b8ce1b1135 0x5bc44d438d89fa 0x5441380010ffe 0x12d21c8c017001e)) (q (w 0x1034279843508ce 0x144025802114be 0xe6604c80970122 0x192c268844b0721) (w 0x12c02688410bd6 0x113404c809100a2 0x209c1cc885f09fa 0x36ac00b8015001e))) (q (q (w 0x43ff839910be 0x3c00a8371104e 0x36ac42f4391802e 0x20f400080210ffe) (w 0xe6600b8015001e 0x5442084f300e1 0x1440258017001e 0xcc3ff40718122)) (q (w 0x5c00780150002 0x34e4276816e8747 0x12c27e843482df 0xe44234846b00a2) (w 0x1afc3ff43a590be 0x224c08f82511aee 0x109443380950c96 0x17dc2f585f11116)))) (q (q (q (w 0x10dc26b84e90d02 0x5400f83a5086a 0x1440258017001e 0x112c1118099012e) (w 0xe44234846b089a 0x12c27b8434874b 0xe44234846b00a2 0x290404a4391874a)) (q (w 0x9ae2e0826a874b 0x252171c5c105c5 0x175404a43a78ba2 0xf2e2eb80948753) (w 0x9b21e6c5d90129 0x1704325426d8b82 0x9a62e0826887ab 0x2520fec5c103f9))) (q (q (w 0x17ac04a43d98bd2 0xf8e2f7809487bb 0x252131c2630129 0x192404a43fd8c8a) (w 0x108e2118094881b 0x252214caa10129 0x315c04a442d97aa 0x10f64278094886f)) (q (w 0x25221fccf90129 0x36a404a444f99fa 0x116e6b8809488b3 0x252233cbb90129) (w 0x302404a4395872a 0x11be5d2809488d3 0x35ea240c5c10ccd 0x393404a44918b82))))) (q (q (q (q (w 0x12562e08e8e8927 0x25224fcdf90129 0x2e3c04a44a197ae 0x11fe23f80948947) (w 0x252252cbe70129 0x10ac04a44ad94fe 0x12be2e08ef08857 0x252259c5c11789)) (q (w 0x170411a41f983f2 0x13065968094846b 0x30a2231c4630129 0x28dc04a44c38b82) (w 0x55e2e08156812b 0x209c0008dc50ffd 0x132e0078017002a 0xc8c41044cf99be))) (q (q (w 0x29ec4418c3307be 0x182c40c88110efa 0x20c41af83710532 0x3c026804b03c2) (w 0x88c1288017002a 0x134e67984ca86e3 0xdc41ee84670555 0x133c3ff84d3102a)) (q (w 0x543f8839100a2 0x12c0f0800f002e 0x78626586db009a 0xc143ff42ab9b96) (w 0xe8c00083991062 0x78413782ab104e 0x13dc00b800f002a 0x12c246843483c3)))) (q (q (q (w 0x7841c8809100a2 0x541b388388557 0x1e5c40d8017001e 0xd7c1ee8d070456) (w 0x5c0f0801f0446 0x20543428015001e 0x26404b8a5f0fe2 0x5c00780150122)) (q (w 0x13a41554305980e 0x163c00783910836 0x5c00a8305103e 0x17c420d4305801e) (w 0x3c27e8a590556 0x3c18288310722 0x202155c017002a 0x13f4038848d0be2))) (q (q (w 0x3c00a80211062 0xe44028804b002e 0x26404b8a5f03c2 0x1b5c41c40718122) (w 0x5403888270103 0x1c61558017001e 0x543ff86c91071 0x1c469d800f002e)) (q (w 0x13746bb8814812f 0x266418806f023e 0x207c0f0801f00a2 0x94404b8071069e) (w 0x3c00b80150fe2 0x85412142ab8446 0x176c2f888150532 0x19fc1ab82ab03ca)))))) (q (q (q (q (q (w 0x1c4279834f103e 0x1fc41118251012e 0x7960078017002a 0x7944108a5b0131) (w 0x7c028804b009a 0x1c41a7881f03c2 0x1fc41118251012e 0x2040078017002a)) (q (w 0x3c04b8001104e 0x210200fc017002a 0x1c4279801f07ba 0x244028804b001e) (w 0xe8c418401f83c2 0x3c00a882714e6 0x12e00f826f002e 0x3c0258a991071))) (q (q (w 0x7c2fb8017002a 0x5657684d0801f 0xe04204401789c6 0x20f422a884515a2) (w 0x43ff88390042 0x42c699401f801e 0x1ffc00f8ad10a76 0x20e409c83ff0002)) (q (w 0x7e0078021107a 0x11a2025c0d91a89 0x105c238404d8d02 0x1c61ec85ba80a3) (w 0x24618d812f1c05 0xee204bc00f0141 0x3c3264099801e 0x42e00787188143)))) (q (q (q (w 0x25e2097c00f12e9 0x3c4c441e1801e 0x88e00789ac83cb 0x2122121c00f0891) (w 0x3c22a42ab801e 0xd3e0078452860b 0x26c21b3c00f07fd 0x3c4dc4371801e)) (q (w 0xe4600789bc8703 0x28120ccc00f0331 0x3c5164399801e 0xee60078a3c8747) (w 0x29aa1ffc00f14c5 0x3c1434409801e 0x105e0078ab6850f 0x12b220dc00f1599))) (q (q (w 0x3c5e34449801e 0x115600785c688a7 0x3d2233c00f1db9 0x3c13240f5801e) (w 0xad600782b484cb 0x252a01fc00f007d 0x3c0934469801e 0x11c60078bac824f)) (q (w 0xb7a164c00f0591 0x3c0c142df801e 0x60e157831e801f 0xb2415a81d106e1) (w 0x3b2402d86ee83a3 0x283437a87b51bb6 0x46c3b3876d083e 0xcec61e874d023e))))) (q (q (q (q (w 0xd5c00380e1052e 0x3b4214bc2510b26 0x1edc76482cd014e 0x1c1a68ec7032e) (w 0x23f2053c25106ae 0xc7e45d8365009e 0x2042256cb231a75 0x38fc69d44cb9d9a)) (q (w 0x2372256c4ad0002 0x11c623883290e22 0x11c44a881511b0d 0x26bc58589cf1c2a) (w 0x23f41b289c501c2 0x11c645d891b1b12 0x10b414bc5e3052d 0x25fc5848470899f))) (q (q (w 0x1346289891088e3 0xd94070815119ca 0xbcc4018dc289a7 0xca41ee83df0b26) (w 0x2b4c47e42f38d0a 0x123c179895109a6 0x11c458589cf1c2a 0x2c2445d89d9135e)) (q (w 0xbce4e28c0712fe 0x544672851315a1 0x114c4a8447181c2 0x26bc4e78e1508e2) (w 0xc7c45d897f138a 0x277425682f313be 0xbcc4ef8ef31616 0x1302179c4ad13ba)))) (q (q (q (w 0x3bcc4ef431f89fa 0x8445d80070006 0x12b44e282f313ba 0x26940018b2285e7) (w 0x277425689c505e6 0x379c20b42f3800e 0xbe412d43e787ce 0x114e30c869a84b7)) (q (w 0x302a214c4e10851 0xf74342447185e6 0x2774269c6d7095b 0x22ec0b789de89ab) (w 0x341c508835f0c6e 0x2764238895109aa 0x1a7430586190c06 0x1b5c29e852b1d72))) (q (q (w 0x5dc1cd891b024a 0x1a7c179893713ba 0x2772092c9dd0dae 0x6dc11f416f9222) (w 0x282408f835f0186 0x3c7c19183df1c7a 0x176c1ee84b30b26 0x1f3437c8a031536)) (q (w 0x276467287c70fa2 0x135c2898993135e 0x273c46e89c501b6 0x2b4c47e86d71616) (w 0x5bc09288bb09e6 0x30e4ee82f3126e 0x277406185f11531 0x2c244ee86d70d0e)))))))) (q (q (q (q (q (q (q (w 0x22ea061c9dd0dae 0x2c8c4e280211612 0x34ec061897f0002 0x30c4bf80011646) (w 0x13cc1ee86888187 0x5be2f88ce0824b 0xcfc192803f0971 0x406193810109ea)) (q (w 0x6de1f1806d0891 0xb1202cc1df00b1 0x25a11fc2a70c36 0x52179c3110612) (w 0x56211843f0032 0x2cc236807f0971 0x80410a8af311de 0x104c198836680ff))) (q (q (w 0x1dc401784b9065e 0x3646f8807f0676 0x1a845ba88ad119e 0x261c147803b1302) (w 0x7dc061800700c2 0xdc19880fe805f 0x210c017821f0586 0x1a8429b852716ea)) (q (w 0x3664155402f83ee 0xbc1238527051e 0x7dc4c380c30f82 0x49c123402f921a) (w 0x1fe29d816b0d42 0x2ce0fb829f1449 0xeac4be818f08c5 0x100c19589430396)))) (q (q (q (w 0xa3c30584b504ca 0x2cc1078a251302 0x14ec03f83df0d26 0x184456890d005e) (w 0x30c4c381f7000e 0x1fe1978264805f 0xf7c467853b051e 0x261c0178383071e)) (q (w 0x23ba017c0c303ee 0x7bc41340b394ee 0x17fc19781f70662 0x27aa017c02f1046) (w 0x41c588e51486 0xbc00380610292 0x1ffc082812681ff 0xcbc198861d1cc2))) (q (q (w 0x2394512853b036a 0xe2c4f58e1f07be 0x407f838906fa 0x1c030802f0292) (w 0x11dc23d85c8805f 0x3fe01089a680c3 0x49e36b86c9005d 0x49c521817911a9)) (q (w 0x11d42be8c9b0ad2 0x26ca0b5c9bb08f2 0x176c03085930eae 0x49c00384f30d06) (w 0x1fd450689bb0ad2 0x1ca44bb416b82d6 0x55c14d41798002 0x1b542788e8908a6))))) (q (q (q (q (w 0x164c11041578a5a 0x176c30581571366 0x5e44df8d5b0d36 0x5ac06186d50a5a) (w 0x11ec23b8475000e 0x34e44df41579376 0x13a46b789770006 0x3bcc459416b800e)) (q (w 0xe0018021137e 0x35f445984d11d09 0x26ac247800312ee 0x5ac09d87d513fe) (w 0xd2a001c00708f2 0x4ee2fb84fd154a 0x269a0b5ca9912ed 0xe4dd81570006))) (q (q (w 0x55e4d98a1d0451 0x26ac5e7858f11ea 0x11dc061812709ba 0x5e600189bb08f6) (w 0x27ec19d80e1134d 0x18430588190ee2 0x26cc2c98229042a 0x176c2fb85f111ea)) (q (w 0x1b5423d8477000e 0x26ec45981790d1a 0x2c1c0bcc00309ae 0x17c40ab418f9376) (w 0x23d40c781270696 0x11ec23b81790276 0xe00184d71376 0x22cc1b2804f11e9)))) (q (q (q (w 0x55e0018a6f024f 0x30a093c1270005 0xc1c6504179960e 0x283453d88291b86) (w 0x177459787651022 0x11dc13783690efe 0x26cc001808d010e 0xf5c093813902ae)) (q (w 0x2c1c4dd40878682 0x7244d3408d824e 0x97c5828a1309ae 0x1f6c04689bb0dae) (w 0x23d42ef8061102e 0x26cc2c98007010e 0x1efa043c12702ae 0x26ec2db86d7072e))) (q (q (w 0x29ec42a8dc31226 0x23d459788111026 0x11dc043894906ae 0x21e0ab89b30006) (w 0x26fc27e8d391375 0x49a043c127010e 0x25dc1b088f50276 0xe4dd8003010e)) (q (w 0xba043c4f70185 0x350454c86850daa 0x236368831e805f 0x3282093c3dd005d) (w 0x3fc45941578602 0x72621183a8831f 0x30a0e5c4ef0185 0x1b5406141ef8db2)))))) (q (q (q (q (q (w 0x7760ee80c283ef 0x30a107c6db0185 0x161c061421f89f6 0x7660ec80c28443) (w 0x30a114c52f0185 0x14cc06142478a62 0x9962c480c284bf 0x30a147c5230185)) (q (w 0x74c06142ab8a4a 0x30e2c880c283a7 0x1092161c5690a85 0x15a42b343098ad2) (w 0xd2e2b4848c8623 0x15021b0c5690a7d 0x15a42a243698ad2 0x7a62b481e88737))) (q (q (w 0xa32138c67904e1 0xd6412a428d8bc2 0x1633f800484ab 0x59a209c35b1329) (w 0x1b4402641678cf2 0x5461ac8150809b 0x52091c67f0245 0x330c189401587ba)) (q (w 0x22cc27980fe8627 0xf744df8a731566 0x3fe26989770002 0x1a1c10f81cb031d) (w 0x7bc343418f83ee 0x63e0c7808712ee 0x3fc2f08a9f11e9 0x2584349811c884b)))) (q (q (q (w 0x24bc6a08323137e 0x13642ed80ff0006 0x26ac0c78425134e 0x11dc26c8d3e8007) (w 0x40b5411d88f2 0x17c40b5cd41137e 0x4746c189a6884b 0x164c03088170fb6)) (q (w 0x63c00184251366 0x4764d580ff0cf6 0x23d408e815712ed 0x164c0308a0d1052) (w 0x26ac33d84251366 0x5aa001c0ff0006 0x2c2c001c0030bee 0x18600089bf0d92))) (q (q (w 0xc0308d6f12ed 0x1862118d248007 0x1a1a001c0031375 0x8448640ff8396) (w 0xc94418411d914a 0x3e4010810301e2 0x55c192882682af 0x234a0abc0f10206)) (q (w 0x1b5c12b416b8136 0x95e0018b4a831f 0x2f92212c0030b35 0xc37544498006) (w 0x118e001870688a7 0x1112236c0030ddd 0xc3dc44458006 0x11d60018ae688e3))))) (q (q (q (q (w 0x31fa23bc0031981 0xc52344798006 0x12360018caa88f7 0x2d3a259c0031341) (w 0xc6e044b58006 0x13460018d188973 0x1d7a26ac0031c6d 0xc2d444e58006)) (q (w 0xdb6001836c89cf 0xb1a277c0030f25 0xc6b942c78006 0x39e00180e689e3) (w 0x19a27bc00313f9 0xc06240678006 0x5460018150818b 0x29a14bc003052d))) (q (q (w 0xc26740a78006 0x133e1af8cda8007 0x11da0a6c61d0299 0x3a446c44f98366) (w 0xe241c584fb922e 0x272c364897b1396 0x13fe4bd8001139a 0x22dc027836511f1)) (q (w 0xd4c19582688a03 0x141e2a788b084d3 0x1f8a284c42d1385 0x390a23ac52108ea) (w 0x294a286c3250936 0x1a4c1d586790a0e 0x7945d0450789ae 0xafa288c391078a)))) (q (q (q (w 0xf3c15680b5063a 0x1afc28882e912f6 0x1a1c28389cd0d86 0xc8419f894d006a) (w 0x144c1918965046e 0x3a446c81bb0d3e 0x142c1928e43064a 0x1874423869f051e)) (q (w 0x272c28688b70c4a 0x3a434e89ca81d3 0xab627e88b681d3 0xda218ec0870d0d) (w 0x25921e7c62908ae 0x3a448b832306fe 0xf7400688f88a0f 0x1a2a286c6850bee))) (q (q (w 0x31542504511810e 0x1a4c190894d0756 0xc6469e82db139a 0xfc40b580bb0216) (w 0x25ec4e5861307de 0x3a448b82f90a0e 0x271c6c488f90bc6 0xf72085c32312ca)) (q (w 0xbe4108835f0182 0xab434280e9122e 0x271c1908687129a 0x42c1cb8d8911f2) (w 0x119421c40c1980e 0x3ac3ff40e98876 0x1b5c4f5410b81ee 0x84156c98702d7))))))) (q (q (q (q (q (q (w 0x9bc0c48a791186 0xb6c54f89cc85b7 0x11962958efe85b7 0xa0a283c3f90d0d) (w 0x1c1a6428380b6 0xc9c24d8ee88a2b 0x85e10b8bfa8a3b 0x147e7338ec30d3d)) (q (w 0xc4eb452197e2 0x25c4194895919e2 0x85458488c3070a 0xa3c53489e5113a) (w 0x11944728a831cc2 0x27ac34f869d0c3a 0x25641af8e648a47 0x33943e883210df2))) (q (q (w 0x148c49f8b0b13ae 0x2a0c730828f0a26 0x399c23288e501b6 0x147c4e689eb0d3e) (w 0x1eda28fc9eb0312 0x24fc190895906be 0x202c3a886f71d0a 0x84400582f9101a)) (q (w 0x135c4eb89e5091e 0x1a1c58585f107ba 0x248c69d89cd1532 0x1a7c30585130a3e) (w 0x2e4f581890d3a 0x21c1ee820f0d05 0x101c0e08f1e8423 0x11443ff40e381c6)))) (q (q (q (w 0x70619283270146 0x232a228c681005d 0x2ac2be451f80ee 0xd0c6c883ca8157) (w 0x2ac2bf4343848a 0xc3618684548157 0x48624b81210989 0x128c12281130a29)) (q (w 0xba426143cb8392 0x2bf405c80ae892f 0x4c311805100fa 0x1ec02080d5047e) (w 0x142c18440418832 0x275c71789d080a3 0xf9c036828880fb 0x382c6ef8416815f))) (q (q (w 0x2bc130845500da 0xa6a057cac109fa 0xc141a782430736 0x13f41718f388173) (w 0xb7c2fb8a9f14de 0x2be05781b700da 0x1a1a031c063027d 0x147449140d59bae)) (q (w 0x6de01e8162827f 0x1db437b8a031bd5 0x105c5b0423f8ede 0x1092144c3c10446) (w 0x21c260402d805a 0x13642a7844e8537 0x45c70f42df891e 0x2c2445241179242))))) (q (q (q (q (w 0xf9e1e183468783 0x14220bca1d0539 0x34f435f8419835a 0x1a742958bd10c06) (w 0xf02212cad11d16 0x72c06a43c1822e 0x47400089171246 0x3561e08139121a)) (q (w 0x241a227c20f0a21 0x83c34344a38642 0x354288c0870987 0x147608b8c0681ab) (w 0x248a291cb0b1231 0x1a7c1d185130072 0x1c8c1cb87f907de 0x45c26e82550086))) (q (q (w 0xf0406c80d50376 0x30ca021c1170a46 0x10b415987b70ca2 0x1bd450182551232) (w 0x1dbc3b68a0d0e4e 0x239c59c8b490ece 0x45c06a80d90086 0xf041ac851d123a)) (q (w 0x21a4001808e8087 0x239c48e83c1022e 0x33c404740039672 0x35447380031232) (w 0xf0428e891d022e 0xf02001c043118e 0x248c1cb80d5000a 0x45c2048d75025e)))) (q (q (q (w 0x10c46380030362 0x3622001c3c106b2 0x354c19d4043822e 0x242c070848f0d26) (w 0x246419489170b26 0x248c58584f307ba 0x239c59c836508ce 0x242434286870086)) (q (w 0x45c1e080070006 0x128c001c51d123a 0x35dc21289228087 0x247454c83dd04a2) (w 0x47c06a84dd0a3a 0x2c2c48c80431212 0x33b2021c3c1022e 0x239a047c3251c82))) (q (q (w 0xc483808f0086 0x1a741e780d48007 0x1474001869f1506 0xe08b8d3b022e) (w 0x47448b81171a75 0xe1e080030272 0x2482021c2510a29 0x2b427240038006)) (q (w 0x23e32f865d059a 0x2b613183e30511 0xa0206ac4eb164d 0xb42011c0230056) (w 0x9c067402b838e 0x118c22987530dc6 0x282428a81f5032e 0x143c0d38308804f)))))) (q (q (q (q (q (w 0x3e186800e819f 0x1afc36083c70611 0x1a742958446822f 0x259208ec69f0526) (w 0x30420d89330706 0x25ea097c97b1c8e 0xca44a641a78dae 0x259409788f91a0e)) (q (w 0x271c06089330706 0xc0d384ad023a 0x24cc5848500823b 0x47608e8e470182) (w 0xa8a097c13b11dd 0x3405941a789e6 0xec4c389810363 0x360c09284f31a72))) (q (q (w 0xc1208ec11d0006 0xb5c03a41c7864e 0xa062a68da080eb 0xdb2144c39f08a5) (w 0xa1a149c593080a 0x25a151c6d10746 0xfcc5c881a905ba 0x2aac49e42d187e2)) (q (w 0xe7e1cb83ee861b 0x3a2c34f849117dd 0x1ec422943a39cce 0x47c128834c8783) (w 0x10e405e81b6879f 0x24f205ec43b14ea 0x24a4000893f1a72 0x24cc27981b7861a)))) (q (q (q (w 0x2492186c9290042 0x5bc18644099522 0xc1d1893c82df 0xc34368835f1a0e) (w 0x1b440b789390812 0x9a20b7c8e9061a 0xe8e1e1809b0356 0x348c54380cd0269)) (q (w 0xe8c184845707aa 0x24f2066c6d107ce 0x1f7c70c89391b4a 0x2324368834d0ef2) (w 0x2af408f82510456 0x5bc31780cd124a 0x24cc186813911d2 0x1b446c489350cf6))) (q (q (w 0x33627484f3061a 0x33466e8ce10619 0x6da066c1b7010e 0x334453813589fa) (w 0x164c6368c66819b 0x2d0c3428cdd02df 0x24d424780870a9e 0x6dc279893309d2)) (q (w 0x33449f800114ba 0x14042848c861b 0x129c202847118de 0x1b8437c89ff0fea) (w 0x47c41f87dd0faa 0x229c26b892b10da 0x24d4247854f026a 0x3614347869109d2))))) (q (q (q (q (w 0x6dc2798933010e 0x449e830d14ba 0xf7c13d80cd127e 0x33449f830d0d26) (w 0x452e8684826b 0x24e42f880cd127e 0x180c1d340cd826a 0x6de1c08002826b)) (q (w 0xed213dc1e10d8d 0x65c34984450f2a 0xa54633828100ea 0x283431b859315ca) (w 0x3c12186c54f1466 0x10c434543a38aa2 0x30e10f81610186 0x30c460835f12ad))) (q (q (w 0x66416881770586 0xfcc1b881ad0592 0x336c14d416187e2 0x228c4508161076b) (w 0x6b406188c307be 0xfcc18783f106e2 0x586164819905a2 0x67c4b1807b0609)) (q (w 0xaac12f8327194e 0xb4419280c302c2 0xdc40d682c90332 0xcfa0b0c3f107e6) (w 0xc9c653819f0572 0x22a20cfc371064a 0x67c16180c302c2 0x6b4164819905a2)))) (q (q (q (w 0x30e1f883f306e2 0xed20b0c1b90d09 0x58446288e506be 0xae40c2416187be) (w 0x3a841e6419f867e 0x40c182840119b6 0xc9c1af819f0146 0xabc4ab816118fa)) (q (w 0x69416483df0332 0xc2c13383f106e2 0x30419283f3061e 0xd82051c3810186) (w 0x40c061c243069e 0x28c1618327033e 0xfcc1b881a5064a 0x41c0cf40a387e2))) (q (q (w 0x42425880b8820f 0x58667d881e8173 0x8dc3ff883103ce 0xabc05c833f0012) (w 0x3fc0cfc327064a 0x28c0808a4d020e 0xfc41b883df034a 0x28e0cc83f30592)) (q (w 0x8dc4228347033d 0x74c0e780b9067e 0xdc418581e50142 0x2861938101064a) (w 0x90c1a7839b01fd 0xc9c192833f046e 0x3fc258868681ff 0x1ffc0b0883081ff))))))))) (q (q (q (q (q (q (q (q (w 0xa1c1ef8009046e 0xee4191807702d2 0x293405080ff03ba 0xabc24c8101064e) (w 0x30a004c0a3064a 0xc9c0c0833f046e 0x1a1a03bc32503ba 0x2403b82c304ca)) (q (w 0x31ec06140098146 0x1de19282c3064e 0x126419f81690171 0x1dc1938e75064e) (w 0x261928009041e 0xc9c418801f104d 0x68445640778202 0x8dc00480768143))) (q (q (w 0x12640b440a3844a 0x2600489848173 0x2e2019c0331145 0xc8c1ef8bc90146) (w 0x292c13640098012 0x2e611780028147 0x1f8442a85a70625 0x117c2738c5f0386)) (q (w 0x1f6450f833b0956 0x54447983b31a96 0x137c002811f107e 0x3842a7848f0cee) (w 0x33473b88e28187 0xca44ab87d70186 0x3fe2a7899f1132 0x38d2083c3e30855)))) (q (q (q (w 0xca41ef81070642 0xcec62f802c820f 0x27fc07087bd0e6a 0x58619080cc805b) (w 0x32642478119005a 0x1f6c3fe89cb155a 0x17dc0278a9d0ee2 0x319c42d885310b2)) (q (w 0x27ac26e86930a9e 0x19ec1ff82a3041e 0x226419483df020e 0xdba016c0af1182) (w 0x272c28d81078d76 0x6ec4f5854f153a 0x1a1410786d109ba 0x238c05788c102c2))) (q (q (w 0xf7a016c5f7005a 0x230402780ff19c6 0xd2a07fc02d12ae 0x1b405e843b01d2) (w 0x2a7c4e580ff09fa 0x16205ec5f713c6 0xd2c0ef8e631cda 0x2d44036840f0876)) (q (w 0x33fa02cc5f709fa 0x215464c808509e2 0xa5450f871f0fea 0x153c31b84d9107e) (w 0x141d883b3023e 0x23040278e07010b 0x1b444f580bd00b2 0x255c4cf8899041e))))) (q (q (q (q (w 0xb625f82e3005a 0x341a02cc67d1b71 0x1b2465740bd86be 0x1f42f185931412) (w 0x275450682510b3e 0x2bec71d407d823e 0x363c40c89350efa 0x19f42f182f113e6)) (q (w 0x1d1c1af82510b26 0x15a074c11f00fa 0x25f420f86d7073e 0x81c3db807305da) (w 0x3a422982570f62 0x1d1c141821713aa 0x1141af825100fa 0x178c08f898f0236))) (q (q (w 0x1f601088bc80af 0xfd2004c0090005 0x3a608f80e109b6 0x74009801b0801) (w 0x466113800281ff 0x47c59f84db1321 0x5ec450411b891e 0x2794000898082c3)) (q (w 0x606128812482d3 0x12ea0ccc28f1199 0x18b4146403f807e 0x154c25a859917fe) (w 0x18dc24484870a9e 0xe8c690419f8bc2 0x1a3c27885c908e2 0x1acc127866d0cde)))) (q (q (q (w 0xa040cf82530d72 0x121c3708a0d1466 0x67e2f086370912 0x69633282cf0cb9) (w 0x2be20c4cbf10311 0x2aaa0e9c23d07b2 0x21c69c41dd810e 0x77445680011186)) (q (w 0x79611183ee83bf 0x34ba103c5130055 0x1a4c0b7421785f2 0x230c455854f044b) (w 0x12bc0ef84670652 0x1eb2113c8b9091e 0x22b419488ab06fa 0x13a427988b7044e))) (q (q (w 0x89e34283d10d0e 0x1b5c46180011159 0x89c256422f8d92 0x2a0c1b44227845e) (w 0xa6446142438d3e 0x90c3e38491141a 0xc940688ca70952 0x1a7c0ef8d85067e)) (q (w 0x2aac26b82271152 0x22dc58588b9091e 0x18bc2488116849f 0x283414c82b31186) (w 0x93c1008d671006 0x182c34f81df1616 0x77e11388a90d3a 0x22f40ef8d891145)))))) (q (q (q (q (q (w 0x77e34283dd0be2 0x93e36b8aab09e6 0x29a0cac195067d 0x30449940238046) (w 0x1d440118b4884a7 0x85440c87710efa 0x1fa011c2510566 0xafc001425f8452)) (q (w 0xb5416b81f484cb 0x3e00782b484cf 0x41e28d854f020d 0x3a136c2a10005) (w 0x275c000897d0dae 0xa0e70e8e2e801f 0x130a146c4cb1c5d 0x29a40014299843e))) (q (q (w 0x1a7c24882428543 0xba41ea42a38d9a 0x8ee11d80028557 0xa11bc2370005) (w 0x1894001422d845a 0xb0e3118002857f 0xc62162c2c50005 0xabc12042c9855e)) (q (w 0xb3e18780028483 0x18a203dc07b0005 0x186c00142d1855e 0xc3e30e800285af) (w 0x18aa15dc2bb0005 0xa9c0014313855e 0xc2e1858002854f 0xa15cc2b90005)))) (q (q (q (w 0x1e400142bd857a 0xc665b1800280f3 0xa1a3c3710005 0xabc656436190a2) (w 0xe061c8800286e3 0xa18bc2af062d 0xabc44043919502 0xe7e4e080028737)) (q (w 0xa1dac2af1561 0x6d400143b98eee 0x2c60588002836b 0x20a077c0ef0005) (w 0x54c0014083855e 0xf0e733800282a7 0xa179c2f30005 0x74400143d18936))) (q (q (w 0x106020800283a3 0xa0b2c1650005 0x1484001414d829a 0x476157811c87cf) (w 0xa0a2c2af0289 0xd7c115400380c6 0xe9424b86be80c7 0xda40a2850b1736)) (q (w 0xabe5688e8b0d3a 0x22a21c8c3910b71 0x7ac050427984f2 0x27dc00089ea87eb) (w 0x4fc0a443ff83ee 0xc9c11b87fe827f 0xc72204c325067e 0x6e408a43ff87fe))))) (q (q (q (q (w 0x1f44c0441b9182 0xffc6eb831c80fb 0x3d627980f487ff 0x9e200fc01f1061) (w 0x7a13cc3d7128e 0x3d2212c01b0026 0x3992004c3250012 0xe60dd80391a06)) (q (w 0xcfa004cd830011 0xc9403b8109046e 0x17c457c40098012 0xcfc11b8e2280ef) (w 0x2409f40f5864a 0x3bcc41c41098002 0x4fe192832707a2 0x18bc1f2cd4d07c9))) (q (q (w 0x228435f8e73037e 0x178c4b1817b0a16 0x1a74305830f0602 0x23041178ad11d16) (w 0x42401083ff027e 0xc9c1b9413f86b6 0x1b4a09fc0f5027e 0xf44417417b8042)) (q (w 0xdce1908325064e 0x4fe07a813f02f6 0x240008dbb0181 0x271a07ac0f5027e) (w 0x3d4004823900fa 0x205209fca6f00fb 0x4fc192832707a2 0xfca03ec0f500fa)))) (q (q (q (w 0x90c34e81d70576 0x241ff88390dae 0xcfc11b8327069e 0xf3207ac07d064a) (w 0x102417282e9099e 0xfcc1f782870732 0x1b5c121869d0576 0xc8c1ef800907fe)) (q (w 0xd3c0f384730fe2 0xc9407a88310802 0x1f4193833f046e 0x8dc19383251072) (w 0x2040ab407d867e 0x24086832519a6 0x36ea040c13900fa 0x3d6722897b0002))) (q (q (w 0x106c344413f8012 0x153c3eb417b89d2 0x275211bc11513d6 0x1b4436b823702f6) (w 0xc9c04080110272 0x461ff813f00fa 0x35541ca84cf11dd 0x26145f88ce312fa)) (q (w 0xd041ff801107ea 0xc8c1ef813f0042 0x20611788c08023 0x4fe008807d01fa) (w 0x1b5c0bdc3251c59 0x29bc4f14237827e 0x1f40768ba28473 0x28408486c9027e))))))) (q (q (q (q (q (q (w 0x1b244608011046e 0x4411b80a10212 0x389a076c3730023 0x8445441098002) (w 0x4fe1908943129a 0x8de36b80111a25 0x4fa102c20519c9 0x2400880ed046e)) (q (w 0x107440b85ce8023 0x4fe58488bc81db 0x9e418085e307c9 0xba41ea845b1146) (w 0x2e6c35f8e730c5e 0xc3c45e89630a16 0x89c7458ad10c16 0x230434e81bf0542))) (q (q (w 0x1f40ab81491142 0x2400880c10042 0x6fe0088b0907fe 0x1afc17483d50959) (w 0x1a7418789871736 0x55c54183690a16 0x24060869f00fa 0x8de00881bf07fe)) (q (w 0x34411b820517d9 0x55c46781bb0a36 0x6fc1ff80a100fa 0x261400480110182) (w 0x374416d4157837e 0xf74151841a837f 0x30409c800b0d0a 0xa1c0e78346846f)))) (q (q (q (w 0xffc0058381046e 0x55c192800900fa 0x18c4a942378022 0x17c42e189d111fe) (w 0x1a7c20d40639616 0x6ec10242878a26 0x253c12888fa8577 0x1f420d868485cb)) (q (w 0x440608139064a 0x2a640ab42e98012 0x28cc64a83ee86e7 0x359c17d880305da) (w 0x33fc138894e8703 0x33941728e2e8733 0x214c42b89ff0fbe 0xc8c1ef82870732))) (q (q (w 0xf742fb86370642 0xc9403e80d106e6 0x8dc0608b0b0272 0xba41ff80090022) (w 0x18a11bc2371e52 0xffc1a086850bee 0x2400880c100fa 0x254a031c237064a)) (q (w 0xc8419e81e700ee 0x18e03e823700c6 0x2400881df1181 0x44584815700c6) (w 0x4600e84248013 0x30f40248215052d 0x28c148406381c2 0x8e2ef802280fb))))) (q (q (q (q (w 0xd3a051c0bf1181 0x5cc198832f073e 0x55e00588c2817f 0x236c1e7854f18e5) (w 0x3a1a0b9c35f0cea 0x29e445041df8786 0x233c00088e5016a 0x13409a843c816b)) (q (w 0x238a09ac459074a 0x2d605a85f71532 0x233a0f3c4810d11 0x1b5c36488e50002) (w 0xa1e256823791c6 0x236401082a3119d 0xa1c27e84f31142 0x34e404388e31a72))) (q (q (w 0x8dc18e429191c6 0x233c6c188e2852f 0xa8e14888e50002 0xf7a172c237180d) (w 0x5cc4658329044a 0x236c450854f091e 0xb9446f8b0b1612 0x19d414b82a311b2)) (q (w 0x8dc143829111ca 0xfba05ac0b5118a 0x6dc22a83bf0616 0x8961de83f082e7) (w 0x197c16582cd03e9 0x16d40ca423784ce 0x1a741218145064a 0x27ac5f88a990202)))) (q (q (q (w 0x6560bb800907ae 0x6140ba81a302b1 0x7ec12080370062 0x75c07c85970382) (w 0x65405a83270646 0x3e600482db0532 0x261a005c16b0015 0x2b120b5c00b043a)) (q (w 0x5ac05a89eb09e6 0x4e400589870292 0x6566e3831c82d7 0x68e0b58a6f1185) (w 0x279430984130129 0x3e40d081090346 0x2414004816b1186 0x91c0b240f985b6))) (q (q (w 0x24fc1c583e68213 0x3e449f838f01f2 0x55e584815682cb 0x55c4c385070291) (w 0xe2c0c7414981f2 0x3e449f81650292 0x290c0a4415793d6 0x88a0a4c9eb17e2)) (q (w 0xd1c0ba809f00f2 0x13d40ae8129025a 0x2d203cc1d701f6 0x24fa04fc1570292) (w 0x3c6207dc0f90712 0x27e04f895901f2 0xdf44f580b112e1 0x27aa096c0f9127e)))))) (q (q (q (q (q (w 0x47405a414982f2 0x55208ec389071e 0x261a0aac1c31baa 0x261a005c0210016) (w 0x2c4618d7d01f6 0x2d40588c7081f7 0x2c607c893f0716 0xe740fa8a4f1b1d)) (q (w 0x9a0abc301049a 0xdf4241802b0972 0x28244ff87fd13e2 0x55c3a387490e9e) (w 0x4da013c4d90d56 0x1ffc0ad807b1e02 0x25c419783310216 0x12841fe846906fa))) (q (q (w 0x9fc142824500a6 0x268c44e84bf004e 0x2c46183f90682 0x27c180838b016a) (w 0x24fc10a85f9130e 0x7fc21f402b81f2 0xac4eb84230392 0xd041ee80b113ca)) (q (w 0x3ec19a84650a26 0x2d400383f90d0e 0x27c09d89050716 0x35f44c380f9127e) (w 0x275a015c00b1186 0x363c3a3802700b2 0x24fc4d1889d0b26 0xc0446180f907f2)))) (q (q (q (w 0x27c12885f9130e 0x9c09689e4804f 0xcd428984650056 0x24141c580b501f6) (w 0x1a1c49f80070276 0x35f44c380f907f2 0x9e4f5800b1186 0x9c00581491185)) (q (w 0x9e15686868017 0x25c405a853b00fd 0x3e449f837d0716 0x9c00589cd13d6) (w 0x2e00589cd09e6 0x176c07c802f127d 0x27aa005c9eb0016 0x2c1ab83550312))) (q (q (w 0x2e04f80f9127e 0x332013c1010199 0xb475b402b8646 0x2aac4818a1308fe) (w 0x4bc4c2402d89ea 0x2c0008027005a 0x23e409d8252805b 0x401689cb1c8e)) (q (w 0xd5c011402d8016 0x47238b088047 0x114011407f8016 0x164c1ab86371a92) (w 0x2c61c280b4813f 0x3419483df00f2 0x1fc005825d12ae 0x2b1c0584079805a))))) (q (q (q (q (w 0x1e44c289430f66 0xb403f809f09ea 0xb600580010272 0x21f41bd81a919a9) (w 0x1fc016812480f3 0x261401d8168805b 0x8e204fc00b0002 0x13d4016809f04ba)) (q (w 0x9e03f802700fe 0xb65378aab13c5 0xf0c08481990d3d 0xb4537816880ff) (w 0x34481402d89fa 0x2404fca79012a 0x426189848163 0x99207cc21f0016))) (q (q (w 0x2a1c1708111006a 0x11540eb83eb01aa 0xcb418d809100ca 0xd609c89d5075a) (w 0x255c01a848f07c1 0x1a4c1ee86370046 0x33400384990272 0x44c288990162)) (q (w 0x3e458486811206 0xd60058027005a 0x18dc194802312ad 0xf7448188990272) (w 0x2c4066803507be 0x8a01ac00b005a 0xd453940918c6e 0x2c61d58282806b)))) (q (q (q (w 0xb404f8a790069 0xa4c41b40358016 0x17742c98675141a 0x27c414808e813f) (w 0x2742d5821b0416 0x17742c98dc31ace 0x12241e0408f8c6e 0x2cbc03a8ad9083e)) (q (w 0x200c4038a0d105a 0x1d62ee85930cea 0x33fc03a8c33011d 0x19d435985530d6a) (w 0x12640c78a1d0c6e 0x2c1444440758002 0x63c31b8cff00ea 0x23ea03ac0010932))) (q (q (w 0x5cc4a782b30276 0x12640c78b0512fa 0x23c247875c811f 0x215453d87df1b86) (w 0x403a885310ae 0x1d631b85930cea 0xc9407e834f0485 0xe041008597067e)) (q (w 0x28430986d7064e 0x4e403a80cd0012 0x2ab203ac4990002 0x1ebc0cb841f09b2) (w 0xb642388bcb09a2 0x28345198b2f00aa 0xbbc17e84870dc2 0x305415b8803008e)))))))) (q (q (q (q (q (q (q (w 0x177433a8dc3051a 0x136420f408f8c6e 0x11c40c987af0afe 0x1224243855309a2) (w 0x1546ed8ad91796 0x1ff441683af165e 0x202c4038a0d1466 0x19d46b382fb1006)) (q (w 0x27e31b85dd0b26 0x1f1c37081210619 0x202420284f70906 0x82c10d854f09b2) (w 0x1542c983af013e 0x35633a85dd0c6e 0x2c1406a800f11f5 0x144c04f82150cde))) (q (q (w 0x63c50e86750462 0xc8c066868f0d22 0xd403a869307be 0x2c00080270932) (w 0x15c4241400f805a 0x22404584f7018a 0x12242388761060e 0x16ac56c865f080a)) (q (w 0x29ec4148855013a 0x2044506881313fe 0x85410d820b001e 0x23c1188513013e) (w 0xc8c066818f143a 0x1a3c349869107be 0x9c24c800100ea 0x17742c98675006a)))) (q (q (q (w 0x5e40058637005a 0x682007c31f006a 0x401a800f0dae 0x7dc14d400f8016) (w 0x2c77988a2804f 0xb647780010042 0x34c201ac38d001d 0x4477408989c2)) (q (w 0x1a7436486d70016 0x23ba045c60b1206 0x240c00580011b06 0x23ba04ec1e3011f) (w 0x404047809d0066 0xf7c1c380088067 0x1fc408180b50646 0x134a047c33f064e))) (q (q (w 0x1a4c04588ff0702 0x80436b832307be 0x1a12045c903011e 0x1b5c047808b1e46) (w 0x23ea045c3251206 0x2e6463a408f9616 0x45a04ec28f0442 0x3b1463a86031616)) (q (w 0x3a2c18a809d055e 0x337c368890315ae 0xcc004808b0016 0x240c01988f9005a) (w 0x11a4323800e805b 0x22e352800e8067 0xb5c135831705d5 0xa74481409d846a))))) (q (q (q (q (w 0x9ac17582ed13c6 0x35611680ee813f 0x2740c1807b013e 0xc8c19480cd0426) (w 0x182430581d7065e 0x22c00581e10066 0x1b2423482a903aa 0x22c00581e11a0a)) (q (w 0xc22045c46903aa 0x734007827b094a 0xcc22b81d503b2 0x400540338116) (w 0x16602c87468117 0x178c03982510b26 0x1cc20684a480e7 0x1032039c21509da))) (q (q (w 0x33c13d862f0046 0x240c4f1889900e6 0xdec034813912ae 0xca419183b504da) (w 0x754045802b03c2 0x8e0eb81d908d2 0x2fc16282c30025 0xed403d826d0476)) (q (w 0x8c191803308d2 0xd441da826c8047 0xc8c23481e10046 0x75c4c2800f03aa) (w 0xce400382308047 0xc8c0eb80331252 0x6d400940738046 0xe24015409d8772)))) (q (q (q (w 0xcc011809d00e6 0x8b4132402394f2 0x13f423e402b85e6 0x105c18f40238046) (w 0xc0441782a1102a 0x20e41c4800f0d92 0xcc419188210652 0x892019c023065e)) (q (w 0x1ce00781d70da2 0x209c0198b510fe1 0x8c1b3840100e6 0xcea011c331065e) (w 0x384106883f1abe 0x240c4ea88c112ae 0x28c4c240339396 0x27629480b480e7))) (q (q (w 0x2d204fc52b0169 0xf5c27f40bf831a 0x2c4e586c904a6 0x145443840cf8002) (w 0x32fa022c045008e 0xa241044047873a 0x1c023813d00b6 0xf6c259405b86b6)) (q (w 0xd32077c00705fe 0xd6c09e805b01be 0x138c746405b800e 0x47c4ea80df9a22) (w 0x1c1ad8249069a 0x23042ff838b016a 0x97a07cc0a307ae 0x27542718277040e)))))) (q (q (q (q (q (w 0xd3408f82570282 0x267c2ff838b016a 0x28c24c83d71182 0x1ff41ad8007008e) (w 0x27e45a480d10e9e 0x28a023c0f90e92 0x11c13e40f98302 0x34c02d821506b6)) (q (w 0x230406e80ef1132 0x10a2023c0f9133e 0x47c1ed89d50f6e 0x3e41a683490226) (w 0x11c19d876d0dea 0x28c003835b042a 0x3cc41c40479182 0x37c05a405b820a))) (q (q (w 0xf5c2ff80a30716 0xf5c0f481ca81a7 0xcc401f40dd8146 0x17fc19780a300b6) (w 0xfe1c580b507ae 0x12da020c23b0081 0x62c0a9819b01ba 0x16c198883900f6)) (q (w 0x99206ec32f0146 0x37405d807b007e 0x28c198883902a6 0xe241eb85ff065e) (w 0x62c1bc838b016a 0x16c198883900f6 0xf5c2ff832f0146 0xfe1c4838b016a)))) (q (q (q (w 0x1fd450480470425 0xac02089e31206 0xfc22082a700f6 0x16c19888390932) (w 0x2d42ff80a3065e 0x11e1eb83890716 0xca45e5815712ad 0x16142bf854b0aa2)) (q (w 0x240c02089e3008e 0xd8c44c899f0056 0x16c198883900f6 0x13740e28513065e) (w 0x34c4ea80b50452 0x110415385f91182 0x28c24c838b007e 0x1061c483d70bfe))) (q (q (w 0xdec0c281e107a5 0x26c049816d0652 0xfc22082a70082 0x16c198883900f6) (w 0x17fc19780a30932 0xe2c05a838907ae 0x17fc1c580b50046 0x8c1ef403f87ae)) (q (w 0x8e1be838b016a 0x2c020c6c90d39 0x442958ad0808f 0xe24020830f057e) (w 0x8c01f838b016a 0x1b2400540118116 0xfe1c9800a8047 0x25ea020c0b91675))))) (q (q (q (q (w 0x369c007405b819e 0x24e1ae81ea8117 0x3a04dc147001d 0xd5c021400f811a) (w 0x23626f83a08087 0x85a051c1190721 0xf6409a40bb8bc6 0x34e26d8150819f)) (q (w 0x46a06ec00701d1 0x136408340df8cfe 0x1fe0f7807e81d3 0xd0a00ac4e90029) (w 0x19d40b740ef868a 0x3ee33a819e81f3 0xdb2061c3590185 0x132417a40fd8ce2))) (q (q (w 0x29e10a80a6820f 0x2a084c6d10015 0xf24005410b8d9a 0x45e1de800a8223) (w 0x2a08cc3c50015 0x1b04005411b878e 0x4b6361800a8243 0x1592005c6bf0015)) (q (w 0x1a94188412f8d4a 0x4de0b880b4826b 0x2d209dc16d0169 0x14f405a414182fa) (w 0x52629c80b4828f 0x2d2078c0f10169 0x3ac05a40f381e6 0x54629d80b481d7)))) (q (q (q (w 0x2d20a9c1d70169 0x40c05a415783b6 0x41608280b48207 0x2d207bc0f70169) (w 0x73c05a407b80f6 0x5960c380b482b7 0x43205ac1850169 0x5dc1b4410d82ee)) (q (w 0x1bd4625843682d3 0x131c4be416b8bc6 0xa20b6c41d0846 0x10fc173812f0c06) (w 0xa61ec83a9074e 0x5b62118e1702d9 0x2a0c719809f17d5 0xaac096416f8d3e))) (q (q (w 0x299c4c041718016 0x6540438009001a 0x2602059c0870166 0x29dc4778999181e) (w 0x24c042897d09d2 0x244b988791286 0xc8405986370142 0x5ce5f889848167)) (q (w 0x28243e741758166 0x209a0bbc2510e8e 0x20c192832700ee 0x47c0bb827f0402) (w 0xc844a1809304a2 0x17840ba8b0b12fa 0x284004826f06e2 0x40c078882682eb))))))) (q (q (w 0x23bc0b98d8882f3 0x5b2059c0b302ea 0x5ce4a188290dc2 0x2ec3ec862f02d5) (w 0x250c059817302da 0x284049800906e2 0xe540fc816b91ee 0x209c11e898107ba)) (w 0x39544778327064a 0xcfc19080b30402 0x2db 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,8560081976654650449964),(2,38386973832962032150175769),(3,974901),(4,1482796),(5,140753462083710),(6,572013784303247401),(7,12953264230),(8,532533),(9,128657491853445),(10,968373986718318694),(11,7933059327279603318930),(13,128657491853459),(14,128657491853475),(15,729666712316706881),(16,5704785945),(17,17249050750),(19,16979378272),(20,69218308903345358493442150),(21,6272654180269088088108),(22,12148080680),(23,16980443189),(25,41875022827821620434524956885858557997),(26,1581209),(28,2576106207839887344451745472520212),(29,9335083944373252522048),(31,16980287614),(32,125907236102188),(33,11437445226701668032534),(34,1396215943801511943),(35,16980476030),(37,693275741697817796392014520342),(38,9482680415509814976614),(39,11342643257),(40,1004424227301081185),(42,13208400242012188368963),(43,64681331833555646700265495),(44,6024410507365117591169381228273702),(45,14228652116),(46,1188963496839159812),(47,1188972292932182020),(48,122060220833894),(49,31133566480215799031472153),(51,484579372508125134325294681740415988711428),(52,864791196094234681),(55,1031441425945133208),(56,125907236061286),(57,138552693751960),(58,626443905977025169173282299989),(59,15369273477),(60,963873136809689239),(61,77524495597596),(62,70124412945220525681082471),(63,9335079428121657344044),(64,17248223256),(65,8412580081103282741285),(66,21103583761461380498585756059859886086),(67,1777760),(68,125908511531156),(69,14295769241),(70,12986944723789992402969),(71,140748763349032),(72,314467903544831696534270836742),(73,105565330546713),(74,1253478),(75,11678236816),(76,106115691405456),(77,16980287641),(78,121510733455388),(79,139103053766684),(80,12885426200),(81,1044961022262403116),(83,421999318527433381537154792334582869966852),(84,102762421346443917250895892),(85,12986944728738600517649),(86,869299743725264998),(87,106115154387097),(88,4685936921013142347814),(89,864790641170358336),(90,720660612707876892),(92,125905424130092),(93,1657385142790234153),(94,3800484172986122051609),(95,990879888884989980),(96,140751716917332),(97,21103543196642173195244907615467282438),(98,519972560543223766163619605086582148825094),(100,7261835531557584025568037801631780),(101,117658147291287),(102,1474612),(103,1031433179272347750),(105,12581071318170431037465),(106,6899870506420291018796),(110,215427259092119380841006833672),(111,26297272838396777708576793),(113,7221379649562506696173298448048133),(115,79327478196247579144797268041471773040861220914200582),(116,38386973832974676332380189),(117,84122639949852),(118,129362405034391894244515878),(119,56829324607725831969399522327527874599),(120,99515802738716),(121,117107988783132),(122,17248714836),(123,84122639835164),(124,4686022490508392906834),(125,8376949634211537291468341919424518),(126,59485062437015105915126430054492454916),(127,128657491853511),(128,14295670937),(129,99515802624028),(130,117107988668444),(131,465525886129820184426455963177221630402564),(132,17248559230),(133,141304224292990),(134,7822104116319625445405),(136,105015911309438),(138,1135006622772535324),(139,106115691405438),(140,106115691307134),(141,106115691176062),(142,139093858492461),(144,140753461821566),(145,6936836652629889282325049097175056),(146,1744998),(147,16979378229),(150,140752388079742),(151,131407344418943),(152,10920927385987764789286),(153,120960709206212),(154,1004422574275289185),(155,102814740275228),(157,102815008776220),(159,140752789995544),(160,121506840666140),(161,855784546259722390),(162,130307430506541),(163,139103053651996),(164,121510330736668),(165,693275741661054914284801466393),(166,9335119974267701608492),(168,139103053717532),(169,106113677860892),(170,61150167148221636757310647594874208273),(171,106113677795356),(173,106113677910044),(176,9335106465116073459736),(178,990879889287708700),(179,15237582592826782638121),(180,8154442781860312129565),(181,35560885562181614171145960532979556388),(182,864790644190257216),(183,9445872502351981969436),(184,1153050162366496871),(187,10957829881335109722134),(188,7084364964907463475228),(189,16912916612),(191,108206830817292899448561687),(199,1157564206682734645),(200,12986944727638819987479),(206,139101107068992),(208,12886155328),(210,1657384043480219695),(211,128657626185941),(216,65289078380928064205357101),(219,1153027619761160236),(220,1135035204906491929),(222,84628054283738580041015316),(223,12953395326),(227,129204764295300),(228,127557778587750),(232,1153027620029538348),(233,125906229174374),(238,16980123744),(239,77380587503250192065806380),(242,1153027619761291408),(243,15570886759),(248,118761551470725),(249,12147236909),(251,17249050720),(252,8560181062994285076582),(254,100067035111527),(257,732891937394538163725098360867),(258,314466089824205014043394777108),(263,17248559200),(264,12952846432),(273,106115691372688),(275,139100503080984),(277,29319661241960341291900953),(279,141304223957016),(283,911217564650025141159321837615),(285,125905155432492),(287,765079589112872284153543426068),(295,1139516820744765464),(298,84628386433217749590450201),(299,163424709612943488351884935172),(300,3763455571901743947810),(301,89464347826480609726111782),(305,100616656707686),(308,7010587002410225549415),(310,102816082649132),(312,1720444884026351671),(313,10847144907794593128457),(316,819747501359243321),(320,14093884494345342296155),(330,124826276812127629086482454),(335,9335119974268372779052),(338,76473302842704113206362140),(344,12618144956902162473030),(345,13208364209366676987945),(346,1153027620029726873),(347,4685936921014551617581),(348,97317853175852),(349,314466089824205014043193450516),(350,130304007315500),(351,139104127393836),(352,1044961018973954181),(353,130307497500716),(355,30529029805961730265759748),(356,797232802831663149),(359,106114751733804),(360,1067481769849749549),(367,1022608594833284245517178167381),(369,14362927207),(379,479166756170136186004127616116083961135121),(381,4685959440113609343012),(386,129203489095812),(389,106114751782956),(391,139104127639596),(393,1135037413930401837),(396,6899875010021461950508),(398,2097248),(409,8634058123377506697396),(411,8377170021389559996123254727565365),(419,106114751643692),(421,114912656490593),(432,869299193029853228),(435,108312768168068),(439,12544222867120810532893),(458,1761382),(461,138551350435885),(465,846786653761943454492775669791),(467,130857454583910),(468,127556637737062),(471,13208400238713586335751),(481,140754468823084),(485,6288121448413599198252961551015989),(492,15638241382),(494,1908838),(495,1523770),(497,15637749862),(509,12544740816812287483957),(512,109412279795844),(517,1459221259950268420),(524,1004424227301351521),(527,21878194247),(528,21878325319),(529,14430036070),(532,118211795402854),(533,1044935730676441190),(534,17181630566),(535,8560266639634079228068),(542,129757741351014),(543,8560181062994285052006),(545,13134568224772870971428),(548,381130873798179934303072853734261856043012),(551,15570837600),(552,141304224489525),(556,15369699430),(558,487779811276433495111491682324),(559,12544182333624451440660),(566,1841997538375368710),(567,130857454723174),(568,1769972933713297474),(570,32039965719555534158839836),(571,31060032041904160473561124407502513469175244161040),(572,973128469113632278444939690020),(573,262470491963644309505084358662),(581,1876181),(585,118209782292582),(586,125355600715879),(591,14496899174),(594,15973671014),(598,2097254),(601,6287839150930852848795566630633476),(608,17181638758),(616,63473212919794364041416990683211890694),(617,16980123750),(618,7951650389209365051915210374381574),(627,462835196501346766856768260987543330430982),(631,158475367750253137817556353030),(636,254443782487288410838054385887243193307576857169920016),(637,9445872492998885212188),(642,1769969634238832644),(644,1153038059685199956),(646,9445687798686060019757),(648,1581152),(650,11437233557519181594646),(651,106390158035981287140098077),(655,869294795787780124),(675,103367511405016791560798230),(728,4685936921012739637293),(737,8412530538214551486492),(767,138551351525429),(790,4685950429615417294919),(842,14462706750640181534754),(849,139104060408001),(853,30528771542542449430142981),(860,1720444884026638398),(880,3383639),(881,14499438098204019703812),(888,11437553315291949621270),(889,2892119),(890,3481897),(891,3514709),(892,3547417),(904,12482682909),(909,30528623955077411604176901),(915,3514649),(922,1878068122742440018),(926,3186983),(934,257508455088404769125328781332),(941,2576128492272046993798200681635846),(952,3547445),(958,3547447),(990,102761941677051505598177305),(1007,3481959),(1008,3481969),(1022,3514721),(1027,3449189),(1034,1026909785281298532),(1039,963859390498111574),(1043,864780198695960640),(1052,138549337931908),(1059,1053962173800874068),(1086,117659959255191),(1126,1053967671761666148),(1145,765076263939606970228950638612),(1160,16980345025),(1201,1053962173263577112),(1222,3023145),(1270,1135007171856506933),(1274,4259615215969825411185515176203802978713583622),(1276,3416373),(1279,3416405),(1281,3481957),(1284,3383607),(1286,3383655),(1292,89464237146016167670128648),(1294,17181941869),(1305,3383679),(1317,1044931881915932808),(1320,257522056795314166893839196185),(1322,2576168112700718175857000131002448),(1335,1876121),(1336,12544177830023884120084),(1338,70126110225840184721735812),(1339,1769641),(1340,1384601),(1341,3416421),(1345,17181941965),(1349,10330573028832560971783),(1350,14496301120),(1354,1950089428534067220),(1355,127558718496932),(1356,16980443329),(1359,1745065),(1365,16980312257),(1372,16980344941),(1385,16980123817),(1388,13577375654783514107984),(1390,8560149534498828394632),(1394,14093884486098132590654),(1396,54708579247453688683634713),(1408,15839568036),(1410,17181630617),(1412,2097305),(1416,12544200349672429264915),(1425,17248010336),(1431,1612358492500041798),(1444,11363649243207575085076),(1453,1044931881915957401),(1464,1026913077574344741),(1483,8412471985915394564120),(1486,124829560836994051875856485),(1498,819754098428944409),(1518,140754400624726),(1528,141304223744064),(1529,139102985896000),(1534,693275741697817789794676277265),(1543,1876183),(1550,71284232806784039183714656296160665620),(1561,13134568225872584024105),(1566,31133566412661804620914708),(1568,1878031834496139284),(1572,124827162323397161555517525),(1574,1607815856853909524),(1580,14093884494344469569567),(1583,12544222869320035377172),(1584,1603340298196131876),(1587,1720444884832018526),(1591,810717758425079833),(1604,1720444884563222575),(1620,13134568226422339739683),(1630,732891939054749633958316810245),(1649,38386973832960382882734105),(1650,12544200349122673451028),(1656,250093207596888775321025060889),(1663,14093884496544365551703),(1664,11363649242107258019859),(1667,3800484173536548986921),(1671,26599504347340331794112517),(1672,16912965764),(1686,125906229469332),(1689,14295793812),(1693,2097365),(1701,19608019702233996458672799008914849812),(1706,1761449),(1708,292187098568775839153142677552),(1712,140754468692181),(1715,1603340847884836900),(1716,14765695124),(1717,2393542227604802124557605606162440),(1729,16980287681),(1732,2097321),(1734,314470320990737138909272211462),(1741,1139531116745236628),(1742,2150175607069896720337866078683142),(1759,51513264203534960211449011569676173332),(1761,1603338098971156525),(1773,108203214755541699262816303),(1776,25390246427773483714920452),(1777,1387190602604912676),(1778,93095405650613499914002468),(1781,7221379650771543236786418746949652),(1782,8117522257818525302825),(1787,14093884494345342271571),(1790,954846687443263509),(1792,864783497632882741),(1793,972865490711134341),(1795,16912818260),(1796,1044941227764777105),(1805,16980476097),(1808,12483289211),(1812,1499194),(1821,1482810),(1829,99517144924293),(1832,314466089639728553464271659033),(1837,15570837630),(1858,102762089264516544363667481),(1881,8412670144302153113621),(1883,16912818262),(1886,1053962173935091798),(1891,11437445230550093045801),(1892,732891939054745133107468615688),(1898,128657693253660),(1909,1135024762365157471),(1927,3137877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2461438 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x180c086816f0625 0x109c21f83a70032 0xf6400481a10982 0xc4a00cc03d08d6) (w 0xa41d38bf10c06 0x1162014c3d90012 0x11ac00c8029084e 0x12641ec85b900e2)) (q (w 0x5aa00cc16d0166 0x2ea014c0b30846 0x9143178131131a 0xf7401483a9074e) (w 0x28404988ef0012 0x644c080830166 0x8ac4be40198012 0xc940bc8395010e))) (q (q (w 0x5b40598019093e 0xcf405080931286 0x24a200cc32102da 0x17dc014c019005e) (w 0x8fc19d403d930a 0x3132041c6130432 0x692049c36501c2 0x2ff46728d9d0ada)) (q (w 0x1c9c37b87e1020e 0x1d9c3b7876d0dc2 0x101426f897d0676 0x9c2168671080e) (w 0x110c2d98c611952 0x26140c780931866 0x1c24c897310f2 0xd9407082150bc6)))) (q (q (q (w 0x64494803d11de 0x24a40c7869c804f 0x261430584990032 0x3dc0b14027804e) (w 0x63c343403d80ca 0x24a424c84fd130a 0x9e01388ad0032 0x1da032c18f0981)) (q (w 0xcbc41380778476 0x24e01389810662 0x24c00c85ff1251 0x17c400c8929005e) (w 0xa2049c0271302 0xe6c01389810be2 0x9e00c89290126 0xa60138a9f00b5))) (q (q (w 0x1c7a049c1ab0269 0x9d454a40a1852a 0x1774619865f101a 0x22b406c882b042a) (w 0x2ce013805b0136 0x1602083cbf10d39 0x7dc28981bb0eb6 0x19640838a1d0d42)) (q (w 0x182c3fb897310f2 0x172c05986110c1a 0x22b42c980070bba 0x9c02d88110136) (w 0x13cc22e84348167 0x198c50c848500a6 0x22b470080d90166 0x16c2e4841d0136))))) (q (q (q (q (w 0x1c2c985dd004e 0x1d24408821504de 0x44438840539056 0x4841cb8ec71286) (w 0x14c317863717e2 0x54455c40538eea 0x2fca059c02700b6 0x9c02d8151001a)) (q (w 0x11446f18d9a820f 0x1a84083869f053e 0x9c02d8151042a 0x2cc619880d0ee2) (w 0x26e04d8e008167 0x67445680d90675 0x854059805313f2 0x9c02d826f0136))) (q (q (w 0x14c01488ee80a7 0x9c279805a8053 0xea029cbf10d0e 0x6c4004409b89e6) (w 0x14c013805b09e6 0x9c02d81251302 0x14e013805b0136 0x153c00280ef0a29)) (q (w 0x163708a09023e 0x14262862f1bed 0x1c08f854f09ba 0x24a2002ca330dc2) (w 0x1bc204dc053024e 0x215c3be87df02fe 0x2ce31b827110b6 0x16c01d80291301)))) (q (q (q (w 0x26c0298929004e 0x9e013805b09e6 0x1ac1a54029930a 0x9a01dc4390866) (w 0x24c03040279222 0xe0c06640538852 0x46404b406187be 0x54434f406b8236)) (q (w 0x26e09b88388127 0x20e2077c07b1a21 0x1cf4139410781d6 0xcec1a687a705a6) (w 0x343c3b8877d0816 0x37c2a380dd0fba 0x376070848f023e 0x123c3de845f0a09))) (q (q (w 0x2a5c02f89cb0dfa 0x53c1008025014a 0x27e44f18d6b0676 0x1dec393877513fe) (w 0x41a012c11f0a2a 0x33202fc15d1c06 0x13cc0f840a58022 0x4e41928327003e)) (q (w 0x2941eb802100b6 0xc3c04f88cc803f 0x37e34e869f1506 0x24191837f12d5) (w 0x41c0ee8980820f 0x47c0bb827e821b 0x13a41ee89d104a2 0x2d2088c5db06be)))))) (q (q (q (q (q (w 0x2c140a9815910fa 0x23fc17c8111117a 0x392c1008031006e 0x254c2e18815067e) (w 0xc9c1928a991556 0x260436b80090642 0x2a0c0b44031820e 0x360c4c040378d3e)) (q (w 0x386c0a28037020e 0x41c4c086d70012 0x5a2018c031021a 0xc44f14037828a) (w 0x41e0ab80968063 0x56c0ab834703c9 0x7445cb410d836e 0x1be44a9833b0296))) (q (q (w 0xf7c3e883290ee2 0x271c072838506de 0x23346b0807f01be 0xc449c83c3057e) (w 0xcbc18241118d3a 0x2dc0ac80f701d6 0xad41f882dd0592 0x34c67240b782a6)) (q (w 0x2dc45e8eb301d7 0x1814194807912a6 0x12642898147119a 0x4740a2838f004e) (w 0x24e44e8811100c2 0x9e34e83d70062 0x3074266863701d9 0x13a424a825102e2)))) (q (q (q (w 0xc449c8007085a 0x254c0dd84df11fe 0x142c1c283df0652 0x37c4e38eb30a26) (w 0x23346b0869f00fe 0xc449c83c3057e 0x9c58288bd0d3a 0x1254128825a80f3)) (q (w 0x1d241948953085a 0x4745b880e11882 0x2c1445e807900c2 0x23fc0188939004e) (w 0x9c1b2813e804f 0x9e47f80311272 0x48203cc0e101d5 0x3624013407f822e))) (q (q (w 0x2de301846e804f 0x24e2013c6d7004d 0x9c4c080310022 0xfc408d8346804f) (w 0xc6084815307e6 0x34ea013c02713c5 0x42458440df8212 0x4401688e881d7)) (q (w 0x3de591831c81db 0x228a088c10d12ad 0x2a0c1994119801e 0x2a0c30182d08237) (w 0x12542d6411d8d3a 0xba093c0270b26 0x294014413187c6 0x255c6838094826b))))) (q (q (q (q (w 0x9c016800900e6 0xd6c4ab413f826a 0x16c09f80690032 0xa419080a48033) (w 0x24f200cc9030032 0x6401481010022 0x7c4c240119182 0x3b447740118022)) (q (w 0x7e00481348033 0x4840058b050831 0x142076c69f00d3 0x2c68381ad094a) (w 0x3b411388a90242 0x3dc013869f023a 0x2e008801f0046 0x1a2028c22704f1))) (q (q (w 0x144011869f023a 0x7c01480f70016 0xdc34f400b8022 0x16a00fca830d3a) (w 0x440148021007e 0xa9434f400b8016 0x2c00c40118d3a 0x1ca00cca790017)) (q (w 0x660058019153e 0x3622010cadd00f9 0x2e00c800b0046 0x6fc005401981d6) (w 0x47403f8060806f 0xdc481800b0212 0x1fc31780ba806f 0x201c416838307be)))) (q (q (q (w 0x33401b81091b86 0xc1201bc00b004e 0x71a01fc0f10206 0xb44192803f1c96) (w 0x392a01fca830d3a 0xc9c34383050962 0xc9401f801f05a2 0x1a7c34e80f7005a)) (q (w 0x2c01b810b1506 0x14605e851e807f 0xfc0288d3b003d 0x6407b8027049e) (w 0x2c01b810b0642 0xfcc0ab806a803f 0x3624016403f87de 0x2f446040518212))) (q (q (w 0x7c02883210a3e 0x9c0058019006e 0x6e427980c080a3 0x14446086850d0e) (w 0x42400c8037003e 0x42425640198016 0x41a00cc00b0032 0xb3c01f401f82b6)) (q (w 0x240a01fc011006f 0x6401f8109006e 0x2a01bc00b0212 0x211a01fc0190062) (w 0x4340a6896300c6 0x1a74541869f013e 0x2c01f80518786 0x3af202dc0270032))))))) (q (q (q (q (q (q (w 0x258c4238cf1002a 0xc3c34f809f029a 0xfc023810d057e 0x2c07b802700b6) (w 0xfe13780cd0032 0x23040318cf117b9 0xfc4e581110062 0x9c0668109006e)) (q (w 0xc600c800b01ee 0x1bd450180e3014d 0x1db40248a090dee 0x2d2461e87670ede) (w 0xde28d80e50bbe 0x1c4201fc13111f1 0x5a4285812d022e 0x3dc02382bf0d3e))) (q (q (w 0x33400580190216 0x6e472d40478062 0x3ac4e588c10016 0xc60058031008e) (w 0x280c15986510885 0x1d343b3876d141a 0x164c2f182151692 0x324221404784a2)) (q (w 0x1de453d86f50fbe 0x162024c5930eea 0x4f402b8ec909c6 0x94402380490086) (w 0xd942f182150b26 0xc406f800a8087 0x2a416384428017 0x1f4440680e31622)))) (q (q (q (w 0xc606d84df0bc6 0x11dc12b8dbf18c1 0x1265fe80a918be 0x2e00c80090015) (w 0x26200cc24b1bc1 0x15e1f983ef02ae 0xa202cc1311181 0x16e0058001001e)) (q (w 0x177402c80270bba 0x319a031c0cd004e 0x11c4236868f0aa6 0x15a034c7af0f6a) (w 0xe8c1ef84d901ea 0x33fc062866f0d26 0x1344034841f0a9e 0x2cbc1d780550502))) (q (q (w 0xbbc3708a0d1466 0x1224243880305da 0x18dc2c98d670b62 0x40148613056e) (w 0x33410c80070016 0x1f6007806b804e 0x2c000802900c6 0x334031806b00b2)) (q (w 0x178c2ee811880b3 0x1bd417b812280c7 0x1db412686e10ffa 0x2d243a687670ede) (w 0x2aa03fc3570432 0x29ec3fe812300ce 0x1d243a786e102ce 0x2c2a780270e8e))))) (q (q (q (q (w 0x1bcc17b4067891e 0x1bf4210805d0562 0x286410186e30f5e 0x1c6c03f80d700ce) (w 0xbe4013821906ae 0x176247800b0a9e 0x164013806300f9 0x19e00580010052)) (q (w 0x135c454805d1171 0x63c0328227085a 0x217445788c1116e 0x18c035811900ce) (w 0x4014802700b2 0x31202cc0cd0016 0x196c32a85830366 0x70c27c405d85fa))) (q (q (w 0x19842c1863b0c66 0x39a031c4df18be 0x1ae434783b10766 0x18c32984890d66) (w 0x17626f800700ba 0x135c26f80651395 0x19e27483ca80c7 0x19c47d813113a9)) (q (w 0x2a41fd805d0a92 0x1bdc3fe87e1008a 0x23cc5048a330e4e 0xcec3b3876f0eda) (w 0x4e410c86130682 0x18c2f185db18de 0x2c00080270bba 0x176066805901c2)))) (q (q (q (w 0x1944ab84931205 0x31241a9406589d2 0xcec13180ad0ece 0x1c098895713aa) (w 0xbe017890280cf 0xbc0988eeb00cd 0x38402e806580ca 0x176c63782190052)) (q (w 0x9c2ee80630bc6 0x2c00080cd00b2 0x17401f89ca80bb 0x33401385e30bba) (w 0x11e433684d4807f 0x317c2d68155046e 0x1240d9844880bb 0x282439386f71406))) (q (q (w 0x1dbc3b6824d0492 0x1c5a4874d0ece 0x12626f8a51080e 0x2ec23c82d50d29) (w 0x1f8462f825b1952 0x1db437b86f51406 0x18e10c86130ede 0x280c3f0804500b9)) (q (w 0x282451987270dee 0x1d9c3b7876d07ee 0x184c1a0833b0106 0x137c01382190016) (w 0xf74032405d81c2 0x864000802900d6 0x17407084df004e 0x1640058c6f007e)))))) (q (q (q (q (q (w 0x18c19d4065819a 0x1940068a5107ee 0x86426f80e100ba 0x1646378027019a) (w 0x143201fc03f0016 0x2c013803f01ea 0x454725817a807f 0x454c802880b3)) (q (w 0x17dc19280590016 0x17612788c080b3 0x147a031cae90015 0x2a644ea80630642) (w 0x9c00683dd072a 0xd402c802d00ba 0x2c0008029007e 0x13740408056807f))) (q (q (w 0x19bc34983a307be 0x107c2a78cff018a 0x15414084d100d2 0x283451983af165e) (w 0xbb417788030dc2 0x16c46e18489090e 0xadc31b85930bba 0x3340038027024a)) (q (w 0x2c00080290116 0x9440584063807e 0x1640928e3b005a 0xfc03183210a3e) (w 0x2c0008029004e 0x724173812e807f 0x2a3202cc46f016e 0x18e043800b0002)))) (q (q (q (w 0x4014803f0a21 0x36c15d403f8016 0x272c46089d50a36 0xb46aa85f71532) (w 0xa41c780cd006a 0xd6005803f0002 0x19601f838f0199 0x1442033c20513a9)) (q (w 0x2c0008029006a 0x1ae07a80c0806b 0x19a03ec38f007d 0x1741ca81bb01b6) (w 0x146c03e80cd1532 0x3400783dd007e 0x40148035004e 0x3d4342403f8016))) (q (q (w 0x9c00683dd007e 0xd603180350016 0x13cc0328a770059 0x34013403f806a) (w 0x49401a400d8016 0x82006c03f001a 0x54c1b0806d0bee 0xa4057800d059e)) (q (w 0x121c2448068806b 0x376c1408ad9083e 0x20b45978055075e 0x200c4038a0d1466) (w 0x2c31b8d6705f6 0xf7a01fc0270b26 0x57c063838506f6 0x292c0fe84010256))))) (q (q (q (q (w 0xc0108b5b14ea 0x341678009019a 0x2c0008029015e 0x401a85f700da) (w 0xc53a82e30016 0xa400682cf0bee 0x13f4036800b0002 0x1d40e88e208007)) (q (w 0xe001805a8043 0x23e436b8021001d 0x3401380031206 0xe00580010052) (w 0x27fc53d84e71bd5 0x38442d88530ee2 0x456980288043 0x30c75b40358016))) (q (q (w 0x267c44c802700ab 0x3400480cd0016 0x1a4c67f8eb680b7 0x82c07e405d8016) (w 0x12742ee86ab1882 0x8439a87df080a 0x1a4c02e885310ae 0x9c2ee8593000e)) (q (w 0x137c4cf88990c6e 0x2c006800918de 0x16c4ab8e2901c2 0x23040068009019a) (w 0x8600180351396 0x4c41f1842b12ad 0x2264167802700aa 0x4c446089cb133e)))) (q (q (q (w 0x33400080290042 0x2c00680090006 0x6ec074808e8043 0x228c06686d70022) (w 0x84016890311f2 0x2c0008029001a 0x41441c40038006 0x4dc1b3401181e6)) (q (w 0x2fc25e816500f6 0xd600080288043 0x532010c32f0041 0x37b202ac6a31ac2) (w 0x2202dc3b707d2 0x18b46ac405d801a 0x31840de80e680cb 0x28243938a030966))) (q (q (w 0x1a63b3876f0eda 0x255c4608091001d 0x401480271132 0x18c24c80030016) (w 0x1b60068009019a 0xf7c34f81d102c1 0x46a03ac6d70786 0x1b5c1e1869f013e)) (q (w 0xa4036807506d6 0x34004800b0002 0xbc4181806880eb 0x22644ab80491692) (w 0xd940708215000e 0x2944203840507ee 0x178c0068009019a 0x18c26f84990006)))))))) (q (q (q (q (q (q (q (w 0xf7421f4049804e 0x51c04f805101fe 0x9c1ef869f065e 0xf0c00480cd04de) (w 0x401486d7001a 0x318423d40518016 0x322462c8bfd18be 0x1bdc501804500d3)) (q (w 0x1db45048a330e4e 0x14419d87670ede 0x29441fb84050092 0x4e426f80e106ca) (w 0x33410a800700ea 0x178c005800d0012 0x18c24c8003004e 0x4a41958838808b))) (q (q (w 0xcac02f40519182 0x54c27e803d00a2 0x11408686d71182 0x2c0008029001a) (w 0x1467148044807b 0x1c9c37b8a0300d1 0x1d9c3b7876d1466 0x294420280510676)) (q (w 0xf426f80e106ca 0x43436b8899133e 0x1c0008029008a 0x3400480cd042a) (w 0xc01385e30016 0xdba01ec0630932 0x10b43b788b90dee 0x74445480371692)))) (q (q (q (w 0x39403180270006 0x3400480cd007a 0x4014806d0dae 0xf4388800b0932) (w 0xde0068009019a 0x33401e83290e21 0xde01b800d0012 0xbc44fa8b4909dd)) (q (w 0x2874018865f0ee2 0x234429882b000e 0x2a2c02581911b1a 0x145c1fb872117fa) (w 0x3941b28c410fee 0xf40dd82150a36 0x240668a51080a 0x137c00185e3001a))) (q (q (w 0x1b5c0138063006e 0x2c24c80010052 0x419480488003 0xf401b838507be) (w 0x60068009019a 0xc64e5808b1181 0x400680f509f5 0x24a01ec08b006f)) (q (w 0xf601b803d045e 0x22c022c0011395 0x8201ec03d1182 0xfb2010c00d09e6) (w 0x2d409d834706ea 0x2752024c00d01de 0x1d9c1ee8015000a 0x2c01380d11692))))) (q (q (q (q (w 0xd7c137813900c6 0x3400480cd12ae 0xdec0a08d68800b 0x55c04c809704da) (w 0xf7c002804902b6 0x2740294005801a 0x138c19b87671bca 0x1a4c1d58ce313aa)) (q (w 0x18c4ab835f000a 0x2406682150016 0x3340218027001a 0x3401389570012) (w 0xc12002c03d008a 0xeec09b83770056 0x841f680b51daa 0x5600682cf0632))) (q (q (w 0x9b406a809b06f5 0x56c0ab83e9012e 0x15c18c8011002a 0x4600682cf01de) (w 0x338c4ea84e30165 0x27b4092801107be 0x2406689571206 0x2c0138045000a)) (q (w 0xf409c8063001a 0x4609289ca800b 0x140c07c80158002 0x183423a86910a9a) (w 0x4005806308c2 0x47034021804e 0x2b642bb80fa8057 0x49c4018807105a)))) (q (q (q (w 0x240c2f18215002a 0x18c00580210056 0x3400480cd1132 0x1d6c0324021804e) (w 0x164c2f1806314aa 0x10e0058637004e 0x32f468080190b5d 0x1d1c3b3880304fe)) (q (w 0x2c02180fb0cb2 0x178c003800100c6 0x18343088593042a 0x100c6994019804e) (w 0x200c19d85af01a2 0x13744ea8b9d0ece 0xf7c27986930032 0x18c63788990652))) (q (q (w 0x240c10a85e30016 0x33401e80210056 0x1400089cb0012 0x9c00a8593001a) (w 0xfc26e80fa800b 0x200c403882d15b2 0x85400a8005024e 0x1c01589030bc6)) (q (w 0x9c44c8009019a 0xf4031800d0016 0x560a88910800b 0x152002c005006e) (w 0x544cf40198dae 0xd400080051316 0x47c05040058016 0x1426e854f04aa)))))) (q (q (q (q (q (w 0x240a00ac00b00c6 0x401880151d6e 0x1a8a010c00b006a 0xd400682bf0a6e) (w 0x5c40f402b8016 0x4c07f801b002a 0xf0c015801d12c6 0x84009c6d71ac2)) (q (w 0x2c01a808b001a 0x230406c8046802b 0x4c0028357004e 0xd4006808b002a) (w 0x49402e80cd0016 0x1b5c0ef80188027 0x255c0058035001a 0xe428440138026))) (q (q (w 0x3d434f851301b2 0x18c00183571396 0x3400480cd129a 0x400980050016) (w 0xd40e88710802b 0x3400480cd01ea 0x2e00080050016 0x22dc6fe80470029)) (q (w 0x2406683570016 0x9c0098003129a 0x140008063001a 0x33438880048003) (w 0x4194800d0012 0x2001c59f0003 0x17d400040058be2 0x3620880008017)))) (q (q (q (w 0x2009c40f0001 0x16fc00040158466 0x661618000802f 0x200dc4150001) (w 0x34b4000401d8b76 0x9e60780008043 0x2015c2c10001 0x1bc00040319602)) (q (w 0xe60388000806f 0x201ec43d0001 0x122c000403f94de 0x1160e980008087) (w 0x2023c0a30001 0x8ec00040498172 0x14604480008097 0x2029c0cf0001))) (q (q (w 0xc06e40418082 0xe001802480ab 0x2752000c0770001 0xf2012c95719c6) (w 0xf61ee842303f2 0xf601e83dd00b1 0xd9a009c013002d 0x8419283270056)) (q (w 0x6c025801c802f 0x1004020843e8037 0xf74198832f06ce 0x12421786888043) (w 0xae1ee8041059e 0xf44608bb50049 0x6c01083df0056 0x1a22010c13507ba))))) (q (q (q (q (w 0x9601c8053084e 0xcec0f6825900a9 0xc53883b10a32 0x394403c80d311e6) (w 0x1c070895713aa 0x1a2426b826f019a 0x13c01388c107ba 0x3bac01940038022)) (q (w 0xc01e88c1176a 0x396c06681250042 0x3c108813507ba 0x10040264003826a) (w 0xc943448327060a 0x1cc02283dd095a 0xe04a81250006 0xcea010c3dd0049))) (q (q (w 0x38463782df0ece 0xf7c34988c113aa 0x42406680110652 0x3c1ee8685041e) (w 0xc0108201004e 0xc84001400f826a 0x3e2698003801e 0x3c01a80230d09)) (q (w 0x4a001c3dd0006 0x3e024800b0032 0x984111801f06c1 0xb3c024828b1c12) (w 0x5c00e40118016 0x1002005c00b002a 0x27408280f3008e 0x14171813300a2)))) (q (q (q (w 0xea009c003001a 0x13cc0098037001e 0xc2007c005001a 0x9a2009c2b9057a) (w 0xc1f6830b0196 0x2d4000810e802b 0xfb41968013002a 0x9c4ea4001804e)) (q (w 0x267c44c8957010a 0x2304637800f1396 0x3c3c74240138006 0x16c2478ae50a26) (w 0x9c00089d5072e 0x4c3428011005e 0x230426f80cd000a 0x6001800f1396))) (q (q (w 0x50c196801b1071 0x255c6a582230226 0x27542a78085091e 0x6bc0ab801f004e) (w 0x137c63780e10002 0x22644cf88c11396 0x3340038005001e 0x5240d340018006)) (q (w 0xdc01d844b089a 0x1e002800d09e6 0x2144ab832900c1 0x1c4e5899f1132) (w 0x9c4ea800503ce 0xc00088c118de 0x212000c0051cb6 0x230403589d506be))))))) (q (q (w 0x147c0168899133e 0x1c72d83210016 0x14000802703ce 0xfc002844f0006) (w 0x9c0338e5a8003 0x36c28d81bb000a 0x446080431396 0x1454c8511007e)) (q (w 0xe05280018052 0x7cc00140058012 0x1000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h56 h58 h62 h64 h89 h92 h100 h122 h123 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R u101 (R u65 Z1698 65) 101),Z2722⟩,⟨⟨(R u7 Z303 7),Z3918,(R u7 Z303 7),(R u7 Z303 7)⟩,Z994,(R u101 (R u71 Z1999 71) 101),(R u124 Z3095 124)⟩,⟨⟨Z482,Z3994,Z482,Z482⟩,(R u56 Z1200 56),(R u37 Z2278 37),Z3372⟩,⟨⟨Z691,Z4073,Z691,Z691⟩,(R u30 Z1503 30),(R Z2459 u64 64),Z3589⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,Z891,(R Z1788 u36 36),Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,Z2126,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z509,(R Z4015 u62 62),Z509,Z509⟩,(R u121 (R u89 Z1265 89) 121),(R Z2354 u62 62),Z3433⟩,⟨⟨(R u71 Z740 71),(R Z4100 u62 62),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,Z2545,Z3618⟩⟩,⟨⟨⟨Z87,Z3841,Z87,Z87⟩,Z913,(R u37 Z1882 37),Z2824⟩,⟨⟨(R u1 Z389 1),(R Z3958 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1124 u94 94),Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z550,Z4034,Z550,Z550⟩,Z1341,Z2377,Z3501⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,Z1585,Z2594,Z3674⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,Z948,(R u37 Z1913 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z456,Z3975,Z456,Z456⟩,(R u71 Z1167 71),(R u100 Z2251 100),Z3318⟩,⟨⟨(R Z597 u92 92),Z4054,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1405,Z2421,Z3546⟩,⟨⟨Z803,Z4153,Z803,Z803⟩,(R u30 Z1617 30),(R u56 Z2654 56),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,Z871,(R Z1734 u36 36),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z312 7),Z3923,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1017 u92 92),(R u56 Z2031 56),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z486,Z4000,Z486,Z486⟩,Z1209,Z2299,Z3385⟩,⟨⟨(R Z702 u94 94),Z4082,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1511 30),Z2474,Z3599⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,Z899,(R u100 Z1847 100),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1064,(R Z2140 u58 58),Z3226⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,(R u121 (R u89 Z1274 89) 121),Z2362,Z3439⟩,⟨⟨(R u71 Z748 71),Z4115,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,Z2560,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3867,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,(R u101 Z1890 101),Z2850⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z3962,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1129,Z2195,(R u124 Z3291 124)⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,(R Z1363 u25 25),Z2382,Z3509⟩,⟨⟨Z779,Z4135,Z779,Z779⟩,Z1592,Z2615,Z3708⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,Z966,(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨⟨Z462,Z3981,Z462,Z462⟩,(R u71 Z1175 71),(R u124 (R u100 Z2257 100) 124),Z3324⟩,⟨⟨(R Z621 u5 5),Z4058,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1419 u60 60),Z2435,Z3564⟩,⟨⟨Z809,Z4161,Z809,Z809⟩,Z1642,(R u100 Z2676 100),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R u100 Z1752 100),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z319 71),Z3927,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u92 92),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨⟨Z491,Z4004,Z491,Z491⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3395⟩,⟨⟨(R u7 Z710 7),Z4088,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R u30 Z1524 30) u62 62),Z2486,Z3604⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R u100 Z1863 100),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1087 30),Z2156,Z3231⟩,⟨⟨Z538,Z4024,Z538,Z538⟩,(R u121 (R u89 Z1280 89) 121),Z2369,Z3469⟩,⟨⟨Z764,Z4119,Z764,Z764⟩,Z1571,(R Z2566 u58 58),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u101 Z1896 101),(R u56 Z2863 56)⟩,⟨⟨Z440,Z3966,Z440,Z440⟩,(R u7 Z1143 7),(R (R Z2220 u105 105) u123 123),(R u124 Z3297 124)⟩,⟨⟨Z570,Z4043,Z570,Z570⟩,(R Z1367 u25 25),Z2389,Z3515⟩,⟨⟨Z790,Z4141,Z790,Z790⟩,Z1603,(R (R Z2641 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨Z247,Z3905,Z247,Z247⟩,Z971,Z1957,(R u57 Z2926 57)⟩,⟨⟨Z472,Z3985,Z472,Z472⟩,(R u56 Z1189 56),(R u124 Z2261 124),Z3331⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,(R u30 Z1456 30),Z2440,Z3570⟩,⟨(R u1 Z823 1),(R (R Z1655 u92 92) u94 94),(R u124 (R u100 Z2687 100) 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1758,Z2784⟩,⟨⟨(R u71 Z328 71),(R Z3935 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,Z2117,Z3198⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R Z1231 u120 120),Z2340,Z3412⟩,⟨⟨(R u7 Z723 7),Z4092,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1554,(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,(R u100 Z1868 100),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z367 71),Z3952,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1114,(R (R Z2167 u105 105) u122 122),(R Z3235 u64 64)⟩,⟨⟨Z546,Z4028,Z546,Z546⟩,(R u30 Z1305 30),Z2373,Z3491⟩,⟨⟨Z770,Z4123,Z770,Z770⟩,Z1581,(R (R Z2589 u113 113) u122 122),Z3663⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,Z940,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56)⟩,⟨⟨Z452,Z3971,Z452,Z452⟩,Z1151,Z2224,Z3306⟩,⟨⟨(R Z593 u92 92),Z4049,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1397,Z2406,Z3524⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,(R u30 Z1607 30),(R (R Z2646 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨Z287,Z3909,Z287,Z287⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,(R u56 Z1195 56),(R u100 Z2267 100),Z3339⟩,⟨⟨(R u30 Z668 30),Z4069,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u89 Z1490 89),Z2448,Z3577⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),Z2700,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,Z1712,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z304 7),Z3920,(R u7 Z304 7),(R u7 Z304 7)⟩,Z995,(R u101 (R u71 Z2000 71) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z483,(R Z3997 u62 62),Z483,Z483⟩,(R u56 Z1201 56),(R u37 Z2281 37),Z3376⟩,⟨⟨Z696,Z4074,Z696,Z696⟩,(R u30 Z1505 30),(R Z2460 u64 64),Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,(R u100 Z1799 100),Z2798⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,Z1054,Z2132,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R u121 (R u89 Z1268 89) 121),Z2358,Z3434⟩,⟨⟨(R u71 Z742 71),Z4101,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1562,Z2548,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,(R u37 Z1885 37),Z2832⟩,⟨⟨(R Z410 u25 25),Z3959,(R Z410 u25 25),(R Z410 u25 25)⟩,(R Z1126 u94 94),Z2191,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,Z1358,Z2378,Z3505⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1586,Z2597,Z3675⟩⟩,⟨⟨⟨Z181,Z3898,Z181,Z181⟩,Z952,Z1931,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z458,(R Z3978 u62 62),Z458,Z458⟩,(R u71 Z1171 71),(R u124 Z2252 124),Z3319⟩,⟨⟨(R Z598 u92 92),Z4055,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1406,Z2427,Z3547⟩,⟨⟨Z804,(R Z4156 u62 62),Z804,Z804⟩,(R u30 Z1620 30),(R u56 Z2660 56),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,Z873,(R Z1735 u36 36),Z2753⟩,⟨⟨(R u7 Z314 7),Z3924,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1018 u92 92),(R Z2033 u36 36),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z487,Z4001,Z487,Z487⟩,Z1210,(R u101 Z2304 101),Z3386⟩,⟨⟨(R Z703 u94 94),Z4085,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1512 30),Z2477,Z3601⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R u100 Z1853 100),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R Z2141 u58 58),Z3227⟩,⟨⟨Z523,Z4020,Z523,Z523⟩,(R u121 (R u89 Z1276 89) 121),Z2365,Z3443⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,(R u101 Z1891 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2214,Z3293⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,(R Z1364 u25 25),Z2383,Z3510⟩,⟨⟨Z782,(R Z4138 u62 62),Z782,Z782⟩,Z1594,Z2616,Z3710⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3902,(R u100 Z186 100),(R u100 Z186 100)⟩,Z967,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z467,Z3982,Z467,Z467⟩,Z1177,(R u100 Z2258 100),Z3325⟩,⟨⟨(R Z623 u5 5),Z4059,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1447,Z2436,Z3566⟩,⟨⟨Z810,(R Z4167 u62 62),Z810,Z810⟩,Z1652,(R u124 (R u100 Z2681 100) 124),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u100 Z1753 100),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1022 u92 92),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨⟨Z493,Z4006,Z493,Z493⟩,Z1222,Z2329,Z3397⟩,⟨⟨(R u7 Z713 7),Z4089,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u30 Z1525 30) u62 62),(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,(R u100 Z1865 100),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z363 71),Z3949,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1099,Z2161,(R Z3232 u64 64)⟩,⟨⟨Z540,Z4025,Z540,Z540⟩,(R u89 Z1282 89),Z2370,Z3477⟩,⟨⟨Z765,Z4120,Z765,Z765⟩,Z1572,(R Z2567 u58 58),Z3649⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,Z932,(R u101 Z1898 101),(R u56 Z2865 56)⟩,⟨⟨Z443,Z3967,Z443,Z443⟩,(R u7 Z1146 7),(R Z2221 u123 123),Z3300⟩,⟨⟨Z571,Z4044,Z571,Z571⟩,(R (R Z1392 u92 92) u123 123),Z2392,Z3519⟩,⟨⟨Z794,Z4142,Z794,Z794⟩,Z1604,(R (R Z2642 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨Z258,Z3906,Z258,Z258⟩,Z973,Z1958,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z473,Z3986,Z473,Z473⟩,(R u56 Z1191 56),(R u124 (R u100 Z2263 100) 124),Z3333⟩,⟨⟨Z635,Z4065,Z635,Z635⟩,(R Z1473 u25 25),Z2442,Z3572⟩,⟨(R u1 Z827 1),(R (R Z1658 u92 92) u94 94),(R u124 Z2688 124),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1763,Z2786⟩,⟨⟨(R u71 Z330 71),(R Z3936 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),Z2121,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z499,Z4010,Z499,Z499⟩,(R Z1232 u120 120),Z2342,Z3424⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1557,(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,(R u100 Z1869 100),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z368 71),Z3953,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1115,(R (R Z2168 u105 105) u122 122),(R Z3236 u64 64)⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,(R (R Z1312 u25 25) u58 58),Z2374,Z3495⟩,⟨⟨Z771,(R Z4128 u62 62),Z771,Z771⟩,Z1582,(R (R Z2591 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,Z943,(R u37 Z1906 37),(R u56 Z2878 56)⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,(R u71 Z1161 71),Z2227,(R u124 Z3309 124)⟩,⟨⟨Z594,Z4050,Z594,Z594⟩,Z1399,Z2408,Z3534⟩,⟨⟨Z798,Z4148,Z798,Z798⟩,(R u30 Z1608 30),Z2647,Z3722⟩⟩,⟨⟨⟨Z290,Z3910,Z290,Z290⟩,Z986,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z479,Z3991,Z479,Z479⟩,(R u56 Z1197 56),(R u124 Z2268 124),Z3351⟩,⟨⟨Z679,Z4070,Z679,Z679⟩,(R (R Z1497 u94 94) u125 125),Z2453,Z3578⟩,⟨(R u89 (R u65 Z845 65) 89),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,Z866,Z1729,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),Z3921,(R u7 Z305 7),(R u7 Z305 7)⟩,Z996,Z2011,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z484,Z3998,Z484,Z484⟩,(R u56 Z1202 56),(R u37 Z2290 37),Z3382⟩,⟨⟨(R Z699 u94 94),(R Z4077 u62 62),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1506 30),(R Z2461 u64 64),Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,Z1817,Z2799⟩,⟨⟨(R u7 Z339 7),Z3941,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1056,Z2135,Z3211⟩,⟨⟨Z515,Z4017,Z515,Z515⟩,(R u121 (R u89 Z1270 89) 121),Z2359,Z3436⟩,⟨⟨(R u71 Z745 71),Z4102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1563,Z2551,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,(R u37 (R Z1888 u5 5) 37),Z2845⟩,⟨⟨(R u65 Z415 65),Z3960,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u94 94),Z2193,(R Z3262 u123 123)⟩,⟨⟨Z553,Z4036,Z553,Z553⟩,Z1359,Z2379,Z3506⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1588,Z2610,Z3689⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3899,(R u100 Z182 100),(R u100 Z182 100)⟩,Z954,(R u101 Z1932 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u71 Z1172 71),Z2253,Z3321⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1408,Z2430,Z3548⟩,⟨⟨Z806,Z4157,Z806,Z806⟩,(R Z1631 u64 64),(R (R Z2671 u36 36) u60 60),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,(R u100 Z1749 100),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1019,(R Z2061 u120 120),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z488,Z4002,Z488,Z488⟩,Z1213,(R u101 Z2311 101),Z3388⟩,⟨⟨(R Z704 u94 94),Z4086,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1514 30),Z2482,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u100 Z1854 100),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3945,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),(R Z2142 u58 58),Z3229⟩,⟨⟨Z525,Z4021,Z525,Z525⟩,(R u121 (R u89 Z1277 89) 121),Z2367,Z3446⟩,⟨⟨(R u71 Z751 71),Z4117,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,(R Z2563 u58 58),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R u101 Z1892 101),(R Z2856 u120 120)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z3964,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u7 Z1137 7),(R (R Z2217 u105 105) u123 123),Z3294⟩,⟨⟨Z567,Z4041,Z567,Z567⟩,(R Z1365 u25 25),Z2385,Z3512⟩,⟨⟨Z785,Z4139,Z785,Z785⟩,Z1595,Z2618,Z3712⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3903,(R u100 Z187 100),(R u100 Z187 100)⟩,Z969,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,Z1182,(R u124 Z2259 124),Z3327⟩,⟨⟨Z628,Z4060,Z628,Z628⟩,(R u30 Z1449 30),Z2437,Z3568⟩,⟨(R u1 Z814 1),(R (R Z1653 u92 92) u94 94),(R u124 Z2682 124),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u100 Z1754 100),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z321 71),Z3929,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨Z494,Z4007,Z494,Z494⟩,Z1225,Z2330,Z3401⟩,⟨⟨(R u7 Z714 7),Z4090,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u30 Z1526 30) u62 62),(R u57 Z2493 57),Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,(R u100 Z1866 100),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z365 71),Z3950,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R (R Z2164 u105 105) u122 122),(R Z3233 u64 64)⟩,⟨⟨Z541,Z4026,Z541,Z541⟩,Z1288,Z2371,Z3479⟩,⟨⟨Z768,Z4121,Z768,Z768⟩,Z1574,Z2580,Z3651⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,Z935,(R u101 Z1899 101),(R u56 Z2866 56)⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),(R u124 Z3302 124)⟩,⟨⟨Z572,Z4045,Z572,Z572⟩,Z1395,Z2401,Z3521⟩,⟨⟨Z795,(R Z4145 u62 62),Z795,Z795⟩,Z1605,(R (R Z2644 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3907,(R Z268 u5 5),(R Z268 u5 5)⟩,Z975,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z476,Z3988,Z476,Z476⟩,Z1193,(R u124 Z2265 124),Z3335⟩,⟨⟨(R Z651 u69 69),Z4066,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u89 Z1485 89),Z2444,Z3574⟩,⟨(R u1 Z830 1),Z1659,(R u100 Z2689 100),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,Z885,Z1765,Z2788⟩,⟨⟨(R u71 Z331 71),Z3937,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),Z2122,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,(R Z1233 u120 120),Z2344,Z3425⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1558,(R u57 Z2506 57),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,(R u100 Z1870 100),Z2817⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1118,(R Z2169 u122 122),Z3246⟩,⟨⟨Z548,(R Z4032 u62 62),Z548,Z548⟩,(R u89 Z1322 89),Z2375,Z3498⟩,⟨⟨Z773,(R Z4129 u62 62),Z773,Z773⟩,Z1583,(R (R Z2592 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3895,(R Z163 u36 36),(R Z163 u36 36)⟩,Z944,(R u37 Z1907 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,(R u71 Z1163 71),Z2230,(R Z3314 u120 120)⟩,⟨⟨(R Z595 u92 92),Z4051,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1400,Z2411,Z3540⟩,⟨⟨Z800,(R Z4151 u62 62),Z800,Z800⟩,(R u30 Z1609 30),(R u56 Z2648 56),Z3724⟩⟩,⟨⟨⟨Z293,Z3913,Z293,Z293⟩,Z991,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z480,Z3992,Z480,Z480⟩,(R u56 Z1198 56),(R u124 (R u100 Z2269 100) 124),Z3352⟩,⟨⟨Z682,Z4071,Z682,Z682⟩,(R u30 Z1501 30),(R Z2456 u64 64),Z3579⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,Z1732,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1008,(R u56 Z2025 56),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z485,Z3999,Z485,Z485⟩,Z1203,(R u37 Z2291 37),Z3384⟩,⟨⟨(R Z701 u94 94),Z4078,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1508 30),Z2462,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u100 Z1846 100),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z340 7),Z3942,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1058,(R Z2138 u58 58),Z3225⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,(R u121 (R u89 Z1271 89) 121),Z2361,Z3437⟩,⟨⟨(R u71 Z746 71),Z4114,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,Z2557,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z918,(R u101 Z1889 101),Z2847⟩,⟨⟨(R u65 Z418 65),Z3961,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u94 94),Z2194,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,(R Z1362 u25 25),Z2381,Z3508⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,Z1589,Z2612,Z3707⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3900,(R u100 Z183 100),(R u100 Z183 100)⟩,Z964,(R u101 Z1933 101),(R u57 Z2919 57)⟩,⟨⟨Z460,Z3980,Z460,Z460⟩,(R u71 Z1174 71),(R u124 Z2255 124),Z3322⟩,⟨⟨Z605,Z4057,Z605,Z605⟩,Z1411,Z2432,Z3563⟩,⟨⟨Z807,(R Z4160 u62 62),Z807,Z807⟩,Z1641,(R u124 Z2675 124),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R u100 Z1750 100),Z2760⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u92 92),(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,Z1219,(R u101 Z2317 101),Z3390⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,(R u30 Z1517 30),Z2484,Z3603⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u100 Z1859 100),Z2806⟩,⟨⟨Z360,Z3946,Z360,Z360⟩,Z1076,(R Z2143 u58 58),Z3230⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R u121 (R u89 Z1279 89) 121),Z2368,Z3449⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1569,(R Z2565 u58 58),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u101 Z1895 101),(R u56 Z2862 56)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z3965,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),(R u124 Z3296 124)⟩,⟨⟨Z569,Z4042,Z569,Z569⟩,Z1366,Z2388,Z3514⟩,⟨⟨Z787,Z4140,Z787,Z787⟩,Z1600,Z2619,Z3713⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,Z970,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z470,Z3984,Z470,Z470⟩,(R u56 Z1186 56),(R u100 Z2260 100),Z3328⟩,⟨⟨Z629,(R Z4063 u62 62),Z629,Z629⟩,(R u30 Z1450 30),Z2439,Z3569⟩,⟨(R u1 Z817 1),(R (R Z1654 u92 92) u94 94),(R u100 Z2683 100),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,Z1756,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z327 71),Z3930,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1038,(R u57 Z2080 57),(R Z3129 u62 62)⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R Z1230 u120 120),Z2333,Z3403⟩,⟨⟨(R u7 Z722 7),Z4091,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,(R u100 Z1867 100),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z366 71),Z3951,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R (R Z2166 u105 105) u122 122),(R Z3234 u64 64)⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,(R u30 Z1300 30),Z2372,Z3488⟩,⟨⟨Z769,Z4122,Z769,Z769⟩,Z1580,(R (R Z2588 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,Z938,(R u101 Z1901 101),(R u56 Z2869 56)⟩,⟨⟨Z450,Z3970,Z450,Z450⟩,(R u7 Z1149 7),Z2223,(R u124 Z3303 124)⟩,⟨⟨Z583,(R Z4048 u62 62),Z583,Z583⟩,Z1396,Z2404,Z3522⟩,⟨⟨Z796,Z4146,Z796,Z796⟩,Z1606,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3908,(R Z269 u5 5),(R Z269 u5 5)⟩,Z980,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z477,Z3989,Z477,Z477⟩,Z1194,(R u124 (R u100 Z2266 100) 124),Z3337⟩,⟨⟨Z652,Z4068,Z652,Z652⟩,Z1487,Z2446,Z3575⟩,⟨(R Z833 u25 25),(R u37 (R u1 Z1666 1) 37),(R u124 (R u100 Z2693 100) 124),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,(R Z1787 u36 36),Z2796⟩,⟨⟨(R u71 Z332 71),Z3938,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1047 u5 5),Z2124,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,(R Z1234 u120 120),(R Z2353 u62 62),Z3432⟩,⟨⟨(R u71 Z739 71),(R Z4099 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1559,Z2541,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,Z911,(R u37 Z1875 37),Z2821⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,(R Z1123 u94 94),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z549,Z4033,Z549,Z549⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2376,Z3500⟩,⟨⟨Z774,Z4130,Z774,Z774⟩,Z1584,(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3896,(R Z164 u36 36),(R Z164 u36 36)⟩,Z945,(R u37 Z1910 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,(R u71 Z1165 71),Z2236,Z3317⟩,⟨⟨(R Z596 u92 92),Z4052,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1402,Z2414,Z3545⟩,⟨⟨Z801,Z4152,Z801,Z801⟩,Z1614,Z2651,Z3733⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3914,(R Z295 u69 69),(R Z295 u69 69)⟩,Z992,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,Z1199,Z2276,Z3353⟩,⟨⟨Z689,Z4072,Z689,Z689⟩,(R u30 Z1502 30),(R Z2458 u64 64),Z3585⟩,⟨(R u89 (R u65 Z851 65) 89),(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
