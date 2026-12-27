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
private def s2461438 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31338833174565) (lf 12544182333624451366932) (lf 3522835)) (node (lf 1187857) (lf 106114751783085) (lf 1008927827197329564) (lf 3440993)) (node (lf 7896026205551422750854) (lf 69823350956091) (lf 1908841) (lf 12886007872)) (node (lf 88521357631641) (lf 14564253893) (lf 8523800679) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 15301640271) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609451) (lf 999917878962077846) (lf 3211569)) (node (lf 10403094675) (lf 1532051) (lf 8265145767599913156766) (lf 3539303)) (node (lf 972861642219094152) (lf 140200686117047) (lf 16040960235) (lf 15436144742)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 1007675) (lf 105565196386356))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 15101272277) (lf 3506497)) (node (lf 117108257235091) (lf 104465886920854) (lf 123709890961569) (lf 3252619)) (node (lf 121506572181645) (lf 106115624206496) (lf 130307497500845) (lf 125354526933016)) (node (lf 99517413499043) (lf 14027432133) (lf 140754603065566) (lf 13893025846))) (node (node (lf 95118293082253) (lf 12819226795) (lf 6510321755) (lf 3391829)) (node (lf 7822230220957885309074) (lf 104466155389082) (lf 129757943210148) (lf 3506559)) (node (lf 12819112095) (lf 11953940561512599404548) (lf 7449976913) (lf 125354795368476)) (node (lf 30239724216359) (lf 1712209) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 31339370061861) (lf 120960776315028) (lf 3473689)) (node (lf 5436088337) (lf 106114751766673) (lf 53332690034775) (lf 3539297)) (node (lf 31337759301653) (lf 69823216705591) (lf 7047258153) (lf 1695751)) (node (lf 88521223381137) (lf 14564237449) (lf 7986798647) (lf 102266124582956))) (node (node (node (lf 13221601413) (lf 17046683727) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 48934106603545) (lf 3473717)) (node (lf 1269907) (lf 3557072917) (lf 53332690051153) (lf 3309935)) (node (lf 50031738707987) (lf 140200551866527) (lf 7315742821) (lf 92369177608216)) (node (lf 29139809902627) (lf 1925325) (lf 1007725) (lf 13893009460))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693858444) (lf 1843417) (lf 3342661)) (node (lf 86321931657349) (lf 35737953558569) (lf 6913040483) (lf 3375485)) (node (lf 990878240020267148) (lf 140750441808032) (lf 1957999) (lf 94568469331996)) (node (lf 95119098552453) (lf 15906480325) (lf 140203706269886) (lf 125356540198966))) (node (node (lf 647199) (lf 16040583343) (lf 6510321749) (lf 3539285)) (node (lf 30238247673875) (lf 3959857181) (lf 1892455) (lf 10469212167)) (node (lf 12819095703) (lf 14295801989) (lf 1657385143260479568) (lf 98967321215016)) (node (lf 56628540203047) (lf 15101206673) (lf 3547567) (lf 12885549120)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 89464347826477860678565896) (lf 1761367) (lf 3359011)) (node (lf 10805715081) (lf 1499317) (lf 69825498701855) (lf 3457381)) (node (lf 84628054144109948558278664) (lf 96111964126363120197550110) (lf 1908967) (lf 14228185172)) (node (lf 123708011454621) (lf 972891882010476680) (lf 2097384) (lf 116559775957036))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390292645) (lf 14564384981) (lf 3408183)) (node (lf 46732801122323) (lf 1499191) (lf 53332555800657) (lf 3441009)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 893029) (lf 102264782405656)) (node (lf 55528357437477) (lf 1925315) (lf 69826438225983) (lf 125356405981236))) (node (node (lf 11342520453) (lf 7449485359) (lf 6376104027) (lf 3162443)) (node (lf 117108257235077) (lf 35737953542169) (lf 1876069) (lf 3473789)) (node (lf 4228128799) (lf 680003) (lf 7449927727) (lf 105563585773596)) (node (lf 125905424130181) (lf 663631) (lf 17248821441) (lf 12482797626))) (node (node (lf 1302673) (lf 4362477615) (lf 6241820749) (lf 3473751)) (node (lf 47832447000599) (lf 532533) (lf 108203214782563847118798886) (lf 11543830572)) (node (lf 1318945) (lf 125907840311429) (lf 1657384043480219696) (lf 11274838056)) (node (lf 127005875314855) (lf 5704933395) (lf 3178765) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 14362001487) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 103367511432038939215052822) (lf 3522857)) (node (lf 7674638256168252833928) (lf 1532087) (lf 140202833862871) (lf 3408231)) (node (lf 84628054252200188107194376) (lf 106115691405471) (lf 15638241449) (lf 15033491552)) (node (lf 8264866511433774596240) (lf 1044953874766004360) (lf 17181769944) (lf 126455380754476))) (node (node (node (lf 319495) (lf 125358687682646) (lf 319495) (lf 319495)) (lf 130303739125901) (lf 1777879) (lf 3522871)) (node (lf 46732801155093) (lf 11437260579666835849238) (lf 12986944728738332016672) (lf 3359091)) (node (lf 88521223397517) (lf 11806208975238511067168) (lf 892973) (lf 13892780056)) (node (lf 55528894341157) (lf 5436448837) (lf 14093884496544365527102) (lf 105565330604086))) (node (node (lf 6198790635083801870468) (lf 7449600047) (lf 14967070875) (lf 3342667)) (node (lf 117110136348821) (lf 12819325099) (lf 13134550210374361710628) (lf 3383707)) (node (lf 6375596055) (lf 1613893) (lf 140203773452463) (lf 13892812828)) (node (lf 125906229436549) (lf 1712335) (lf 3195139) (lf 116560715481146))) (node (node (lf 1433759) (lf 3288670225) (lf 123709890928797) (lf 3318163)) (node (lf 118209782145171) (lf 434205) (lf 130857454854310) (lf 12214919222)) (node (lf 53328528777241) (lf 12027664488512300269574) (lf 1007715) (lf 116559507521576)) (node (lf 8486322021408760414342) (lf 48933972254741) (lf 3244303) (lf 1695811))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 12544200349672429617172) (lf 3375385)) (node (lf 2214731785) (lf 106114751783081) (lf 1008927827197264028) (lf 3473761)) (node (lf 1253401) (lf 35738356211759) (lf 7047274597) (lf 1597447)) (node (lf 106113677910173) (lf 15638143175) (lf 8523800663) (lf 139649252048936))) (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318601250) (lf 122060220711062) (lf 3375413)) (node (lf 1220755) (lf 1482805) (lf 9371954918371161129118) (lf 3228009)) (node (lf 972865490711134344) (lf 140200686117039) (lf 15906726059) (lf 17046683655)) (node (lf 11476983971) (lf 1695949) (lf 8523833451) (lf 12080144436))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 1777877) (lf 3547567)) (node (lf 99516339626131) (lf 35737953558581) (lf 141302345474257) (lf 3449251)) (node (lf 720662262378037388) (lf 140750441922736) (lf 130307833233612) (lf 126454038577176)) (node (lf 125905692565667) (lf 14832771277) (lf 140754603065534) (lf 116560447045686))) (node (node (lf 95118293049477) (lf 16040452267) (lf 53332555816989) (lf 3424597)) (node (lf 7822230218758660702340) (lf 4362559541) (lf 127558718357668) (lf 3539327)) (node (lf 14966595743) (lf 14295867589) (lf 7449976881) (lf 126454307012636)) (node (lf 56628003282983) (lf 6510223437) (lf 3449251) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 89464347826477860678582308) (lf 118761551593620) (lf 3490073)) (node (lf 5436219409) (lf 106114751733905) (lf 69825498701915) (lf 3375461)) (node (lf 31338296188951) (lf 69823216705583) (lf 1621353597059760168) (lf 1105999)) (node (lf 106113677893785) (lf 15637979273) (lf 7986667575) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 17047347326) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 53332287348761) (lf 3506485)) (node (lf 1220629) (lf 1387139475112755220) (lf 53332690051105) (lf 3342703)) (node (lf 10404369013426501156891) (lf 140200551833759) (lf 893035) (lf 94568200896536)) (node (lf 55528088969251) (lf 1794255) (lf 208915397443676) (lf 116560312827956))) (node (node (lf 9739988966106397196292) (lf 1433647) (lf 15101272217) (lf 3211591)) (node (lf 99516339658901) (lf 35737953558553) (lf 7181475939) (lf 3391869)) (node (lf 990879889489035404) (lf 1597507) (lf 7449960551) (lf 98966515908636)) (node (lf 125905692598437) (lf 15906611405) (lf 17249067233) (lf 126456051843126))) (node (node (lf 647215) (lf 8781505959783715651750) (lf 53332555767837) (lf 3359063)) (node (lf 47830433718291) (lf 483381) (lf 61029942616103) (lf 10470088732)) (node (lf 14966579351) (lf 15369543813) (lf 1657385143260479536) (lf 100066832859176)) (node (lf 96218610196643) (lf 1008921229322190992) (lf 3178761) (lf 13893107776)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 103367511432038939215151174) (lf 3375401)) (node (lf 11879456905) (lf 1532085) (lf 69825364451415) (lf 3506533)) (node (lf 84628054252200188107210772) (lf 96114251527134608856825886) (lf 15638257833) (lf 14362001415)) (node (lf 106113677861009) (lf 1044949476048404616) (lf 2097368) (lf 117659287601196))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 97318390292621) (lf 119311441764505) (lf 3424567)) (node (lf 46731190542357) (lf 34638441930775) (lf 53332555735073) (lf 3457393)) (node (lf 981886983952621714) (lf 1581121) (lf 7315693645) (lf 105563317338136)) (node (lf 29139809902597) (lf 1925339) (lf 14093884496544902529118) (lf 126455917625396))) (node (node (lf 92919001391241) (lf 4228243499) (lf 104576584825608357357961242) (lf 3195211)) (node (lf 117110136316053) (lf 31339638497305) (lf 57731139018789) (lf 3506557)) (node (lf 6375612447) (lf 811075) (lf 8523735087) (lf 10469531676)) (node (lf 99517413499013) (lf 647239) (lf 141304291655872) (lf 13087752250))) (node (node (lf 1433745) (lf 26941055115281) (lf 6241820701) (lf 3490135)) (node (lf 118207768879251) (lf 532525) (lf 108203214755541699262988326) (lf 12080021511)) (node (lf 18144022470681) (lf 125908377182341) (lf 1007735) (lf 13087604776)) (node (lf 127005875298467) (lf 6107619411) (lf 3195149) (lf 125357211287616)))) (node (node (node (node (lf 4630585349) (lf 14362992726) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 122060287959238) (lf 3195179)) (node (lf 1543675923) (lf 1499299) (lf 140202833862815) (lf 3424615)) (node (lf 88520954912905) (lf 140200686117051) (lf 15638241449) (lf 15301640199)) (node (lf 8265006124671624773776) (lf 647245) (lf 1040507) (lf 139649520484396))) (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 97318390243469) (lf 14564384921) (lf 3277119)) (node (lf 46732801122309) (lf 11437512784544570728486) (lf 12986944727638820388896) (lf 3391859)) (node (lf 121506840682651) (lf 141300197744817) (lf 7315693645) (lf 116558433779736)) (node (lf 55528894275589) (lf 7315529805) (lf 14093884494345342271550) (lf 12214362166))) (node (node (lf 9887797112474236461060) (lf 12819243183) (lf 122060556427418) (lf 3178833)) (node (lf 117110136283269) (lf 12819325083) (lf 13134568224772871192612) (lf 3408255)) (node (lf 6375858207) (lf 55531042086981) (lf 1144045712696983758) (lf 116558702215196)) (node (lf 8412526037914533249156) (lf 1695943) (lf 3227907) (lf 117660227125306))) (node (node (lf 1695903) (lf 4362477585) (lf 123709890863261) (lf 3342687)) (node (lf 6715326495144419672198) (lf 368669) (lf 127558852591782) (lf 12482723847)) (node (lf 53328528744465) (lf 12027736546106338197510) (lf 1007699) (lf 117659019165736)) (node (lf 8486322024707295297670) (lf 51132995510293) (lf 3260687) (lf 1695939))))) (node (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (lf 31339370061863) (lf 121510599237781) (lf 3408153)) (node (lf 3288473609) (lf 106114751766697) (lf 1008927826794610844) (lf 3490145)) (node (lf 18143619768341) (lf 35738356211743) (lf 57731273498665) (lf 1105987)) (node (lf 106113677910169) (lf 14564253833) (lf 8523800631) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 15435874383) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 1777753) (lf 3391797)) (node (lf 10403111059) (lf 3825639461) (lf 1843297) (lf 3359083)) (node (lf 972865490711117960) (lf 140200686117023) (lf 16040943787) (lf 17046757502)) (node (lf 1351717) (lf 1679555) (lf 8523833435) (lf 13087703092))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 14564368537) (lf 3178821)) (node (lf 117108525670547) (lf 31339772813353) (lf 9445746397716005191888) (lf 3187075)) (node (lf 990879889489084564) (lf 140750441922720) (lf 130307833233580) (lf 139648178307096)) (node (lf 125906229436579) (lf 15906513101) (lf 140754602934462) (lf 117659958689846))) (node (node (lf 112711552966797) (lf 12819226791) (lf 6241869909) (lf 3473749)) (node (lf 7822230220957885309060) (lf 4362559533) (lf 129757741613220) (lf 10200743943)) (node (lf 10671579287) (lf 15369609413) (lf 7449747505) (lf 139648446742556)) (node (lf 56628540153895) (lf 6510223377) (lf 3482023) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 89464347826474012186542088) (lf 120960574849172) (lf 3522841)) (node (lf 82209907429036952849055752) (lf 797232803100295312) (lf 69825498701911) (lf 3391845)) (node (lf 48929945346057) (lf 69823216672815) (lf 15638257893) (lf 1695879)) (node (lf 123705863938201) (lf 15638077577) (lf 17248887001) (lf 13087637548))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 53332287332377) (lf 3522869)) (node (lf 29138736029715) (lf 12148056213) (lf 53332690018385) (lf 3375473)) (node (lf 102815008792731) (lf 7084410014100092207262) (lf 7315742821) (lf 98966247473176)) (node (lf 55528894275619) (lf 1925327) (lf 2089087) (lf 117659824472116))) (node (node (lf 9740061023700435124228) (lf 3288719399) (lf 15101272217) (lf 3227975)) (node (lf 117108525703317) (lf 31339772715033) (lf 6778806307) (lf 3416479)) (node (lf 1302559) (lf 565315) (lf 8523735147) (lf 100066027552796)) (node (lf 99517145063557) (lf 14832738445) (lf 17249067201) (lf 139650191573046))) (node (node (lf 9961593105864873607174) (lf 1450033) (lf 6510321741) (lf 3408215)) (node (lf 30238650343447) (lf 483373) (lf 61029808136231) (lf 11274616839)) (node (lf 14966841503) (lf 125908377247941) (lf 1657385143260282928) (lf 102265856147496)) (node (lf 100616656707747) (lf 5839167571) (lf 3211529) (lf 116561118134336)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 103367511432038939215151126) (lf 3408169)) (node (lf 14026940553) (lf 1482915) (lf 69825364418591) (lf 3539301)) (node (lf 84628054252196339615170568) (lf 106115691405495) (lf 15638257833) (lf 14362402902)) (node (lf 123708011454617) (lf 1044953874094915720) (lf 1900760) (lf 123156845821996))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 130304007577771) (lf 15101272279) (lf 3473719)) (node (lf 29138736029701) (lf 34638307581975) (lf 12986944728738600517712) (lf 3482023)) (node (lf 1286173) (lf 4362592305) (lf 7315693613) (lf 13087473688)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 14093884496544902529086) (lf 139650057355316))) (node (node (lf 11342585993) (lf 4228243495) (lf 14967087323) (lf 3244363)) (node (lf 99516339626117) (lf 35737953443865) (lf 13134568226422340206660) (lf 3539325)) (node (lf 4228112411) (lf 1614019) (lf 110621361574202983892762670) (lf 13087506460)) (node (lf 125906229502117) (lf 778319) (lf 3162371) (lf 12482895930))) (node (node (lf 1302663) (lf 3288703017) (lf 123709890977949) (lf 3539287)) (node (lf 100615985504407) (lf 532509) (lf 108203214782563847118569510) (lf 12080701492)) (node (lf 53328528793625) (lf 8412670172895966150788) (lf 974947) (lf 11274936360)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3162383) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 15033172047) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 122060287959190) (lf 3522861)) (node (lf 10109185061857406386195) (lf 1499283) (lf 140202699612375) (lf 3457383)) (node (lf 720660063086346376) (lf 106115691372719) (lf 1908905) (lf 15301927012)) (node (lf 6644097059) (lf 745551) (lf 1007723) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 139652339056726) (lf 1122439) (lf 1122439)) (lf 130304007577741) (lf 14564384921) (lf 3350935)) (node (lf 86321931657363) (lf 11437512784544570728470) (lf 141302345490653) (lf 3424627)) (node (lf 86322065875085) (lf 141300197744801) (lf 7315693613) (lf 117657945423896)) (node (lf 95119098552483) (lf 6241755205) (lf 115457101795695841518534718) (lf 13087719478))) (node (node (lf 9887797121271134789636) (lf 16040468655) (lf 1810525) (lf 3342673)) (node (lf 6641530511650192507012) (lf 105015911211163) (lf 13134568226422339960868) (lf 3441023)) (node (lf 10805829787) (lf 55531042021381) (lf 1076488969238724782) (lf 117658213859356)) (node (lf 1368103) (lf 1827023) (lf 3252619) (lf 123157785346106))) (node (node (lf 1695919) (lf 91880723694654925561987088) (lf 121510330736797) (lf 3375457)) (node (lf 7895918115861830975622) (lf 1564735) (lf 1071984270166769830) (lf 12483354682)) (node (lf 53330676293657) (lf 15503909063) (lf 811091) (lf 123156577386536)) (node (lf 1384489) (lf 12544200349672429731908) (lf 3326223) (lf 14227767363))))) (node (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 120960776315076) (lf 3424537)) (node (lf 5435957257) (lf 97318390276241) (lf 1826911) (lf 3514795)) (node (lf 13745439023113) (lf 69823350956087) (lf 7047274537) (lf 1597575)) (node (lf 123708011454623) (lf 15637995657) (lf 7986798679) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 15436734566) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 53332287348821) (lf 3424565)) (node (lf 1237139) (lf 3825639445) (lf 53332690051161) (lf 3285391)) (node (lf 50029725442067) (lf 140200551866543) (lf 1941613) (lf 85772107743256)) (node (lf 24741763391523) (lf 1794253) (lf 8523833403) (lf 12080242740))) (node (node (node (lf 22541666164741) (lf 139653278580836) (lf 22541666164741) (lf 22541666164741)) (lf 1062944631225090188) (lf 14564368537) (lf 3195205)) (node (lf 117110136283283) (lf 31339772813337) (lf 9445746397715736690848) (lf 3219847)) (node (lf 990879889489084556) (lf 1153027620231053472) (lf 130307430383788) (lf 92369446043676)) (node (lf 99517413531813) (lf 14832738501) (lf 1153061708313116862) (lf 123157516910646))) (node (node (lf 647185) (lf 16040452263) (lf 53332555767885) (lf 3490133)) (node (lf 1237015) (lf 532539) (lf 1062977070777794724) (lf 10201653272)) (node (lf 12819095707) (lf 15369674949) (lf 7315529777) (lf 94569274638376)) (node (lf 56628540137507) (lf 12396644407632502292496) (lf 3514795) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 89464347826477860678582280) (lf 990910679573102740) (lf 3326235)) (node (lf 10805715085) (lf 864788446912544912) (lf 53332690001951) (lf 3424613)) (node (lf 31338296188949) (lf 69823216672799) (lf 15638257893) (lf 14227767303)) (node (lf 106113677893777) (lf 1044953874766020804) (lf 17181769944) (lf 13892943916))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 90673421184014633310388236) (lf 14564384981) (lf 3359031)) (node (lf 46730922074131) (lf 12148048020) (lf 53332689952801) (lf 3408241)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 59930565189677) (lf 100065759117336)) (node (lf 24741763391493) (lf 1794243) (lf 69827243663455) (lf 123157382692916))) (node (node (lf 10268778629) (lf 4228259887) (lf 1777817) (lf 3342663)) (node (lf 99516071190661) (lf 35737953542185) (lf 7181492323) (lf 3441021)) (node (lf 2214846487) (lf 581699) (lf 8523735143) (lf 102265050841116)) (node (lf 125906229469349) (lf 1695823) (lf 141304358772929) (lf 105565599039546))) (node (node (lf 1187975) (lf 3288719401) (lf 6510321693) (lf 3424599)) (node (lf 47830836387863) (lf 483357) (lf 108203214782563847118798918) (lf 11275395112)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 1657385142991847472) (lf 105564391079976)) (node (lf 100617059377319) (lf 6107603027) (lf 3227913) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 14228774996) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 103367511405016791359471638) (lf 3457321)) (node (lf 11879587985) (lf 1482899) (lf 105785658223678075989245982) (lf 3359079)) (node (lf 84628054252200188107210760) (lf 106115691405487) (lf 1908965) (lf 15033171975)) (node (lf 123708011454609) (lf 1044953874766020744) (lf 17181769944) (lf 125355869110316))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 123709622509721) (lf 3506487)) (node (lf 46730922074117) (lf 65425170161703) (lf 12986944728738600517664) (lf 3539313)) (node (lf 88521223397525) (lf 4362592289) (lf 893005) (lf 10201194520)) (node (lf 55528088969221) (lf 1679437) (lf 14093884496544902398014) (lf 102266795671606))) (node (node (lf 11342651529) (lf 7449468967) (lf 14832853147) (lf 3293515)) (node (lf 117108525670533) (lf 1531963) (lf 13134568226422340206628) (lf 3359103)) (node (lf 4228112407) (lf 1630403) (lf 140203773485287) (lf 10469629980)) (node (lf 125905692565637) (lf 909391) (lf 3187075) (lf 13893058618))) (node (node (lf 1433735) (lf 4362477609) (lf 121510733455517) (lf 3490139)) (node (lf 118209782161559) (lf 434221) (lf 130857454854342) (lf 12214255623)) (node (lf 18143888220177) (lf 1630279) (lf 974931) (lf 13892911144)) (node (lf 8486285992611741450374) (lf 46734814781461) (lf 3211535) (lf 139650862661696)))) (node (node (node (node (lf 10000343173) (lf 15034081376) (lf 10000343173) (lf 10000343173)) (lf 10994520702001000833058) (lf 118761685827734) (lf 3178801)) (node (lf 10134659219) (lf 1532067) (lf 140202699579551) (lf 3506535)) (node (lf 972865490711134356) (lf 106115691372703) (lf 109412288176133265261609002) (lf 15435874311)) (node (lf 10699552938607316860963) (lf 876623) (lf 1007707) (lf 102266661453876))) (node (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 15101272277) (lf 3375425)) (node (lf 99516071190675) (lf 11437512781245968597014) (lf 141302345474265) (lf 3539315)) (node (lf 121506840682645) (lf 141300197630113) (lf 130307900350637) (lf 123155503644696)) (node (lf 99517145063587) (lf 7315497029) (lf 141304358887615) (lf 12214460470))) (node (node (lf 95117487743109) (lf 11745452199) (lf 53332555817045) (lf 3375445)) (node (lf 7822122132367603810436) (lf 12550758555) (lf 129757943210180) (lf 3473791)) (node (lf 10805829783) (lf 11953868503918561476612) (lf 1144045712696787118) (lf 123155772080156)) (node (lf 30239321546787) (lf 1958095) (lf 3326211) (lf 125356808634426))) (node (node (lf 927837191354318982) (lf 97318524526761) (lf 1008927827197329612) (lf 3408225)) (node (lf 7896026202252887867526) (lf 35738356244535) (lf 130857387475110) (lf 12885426183)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 1666398940256026706) (lf 125355600674856)) (node (lf 26940786663461) (lf 12544200349672429731860) (lf 3522833) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e16182cb0e59 0x21360f4855109e1 0x213e0f282c90575 0x9121d8c3b10025) (w 0x1b1430f485185ba 0x1b34312461f8bea 0x189e2f1862690a7 0xe842ed86c10ca9)) (q (w 0x1b3433048558002 0x216635a869090af 0x217626b885b8c52 0x176e00085dd0bb5) (w 0x1b42ec86c70bed 0x1b6431745dd8002 0x1a5a430c63f10bf 0x219634588638db2))) (q (q (w 0x1b2a433c4470b25 0x179c33348698d9a 0x61c0cb807e8bcf 0x68e0d181fa8ccf) (w 0x178603685e10bf9 0x18412445fd8c9e 0x21b62c482be90d7 0x1342fa86c50bd5)) (q (w 0x1ae42bf45eb80da 0x21be2f3862a8d73 0x18b2438c6cd0c09 0x1b0c337462d8bd2) (w 0x18ca43ac6dd10e7 0x21de36e86338d86 0x12da43cc4870b65 0x29407d487b891a)))) (q (q (q (w 0xb5419c487d82ca 0x1b5e36c86d690ff 0x17a431c48818d16 0x1a6e361869a8c73) (w 0x16cc441c6d70d59 0x21a435748858ad6 0x1b2c366867e910f 0x222622385948d97)) (q (w 0x1904342c6870d09 0x222e28685908c83 0x1104446c4790811 0x17dc3638652911f) (w 0x152c448c06d0742 0x1b64301454b8aa2 0x1b64356462f8c5e 0x225621885929127))) (q (q (w 0x225e15f885f0c25 0x16cc44cc6d70cf9 0x227622785989137 0x227e22780d30241) (w 0x112e22581950245 0x4a450c5170b31 0x1a3a3e9c7d30dfa 0x205c03f468f8d86)) (q (w 0x1ffc00948a38e22 0x186e363861a8fff 0x22960e5851b042d 0x84a453c5170b29) (w 0x48a454c285038e 0x113c45348ab889e 0x22be1f68400915b 0x1a02458c44f0b29))))) (q (q (q (q (w 0xf041ba45e38bc6 0x16521e0c397072a 0x22d622788b38a3a 0x1abc346c6cd0d19) (w 0x22e6141807e916f 0x22ee1ec83db072d 0x1fa45ec5e50c51 0x1b4a45fc25b02c2)) (q (w 0xc7416048c18d0e 0x1fa462c1ef1187 0x216c26c48c78632 0xd5c1ca48c98556) (w 0x233600988cb86aa 0xfaa467c3210b85 0x23461cb839506c6 0xaaa0f5c1eb0425))) (q (q (w 0xd9c27148d38c5a 0x235e221859491ab 0x71c10e48d98a3a 0x1ad436848db850a) (w 0x234646883c091bb 0xfaa46fc37d083d 0x22ec1ca839706ca 0xa8414f801291c3)) (q (w 0x2396066812091c7 0x2392473c86f0801 0x224c34b48e5888e 0x224e23484ba8d2f) (w 0xc96191832500fd 0x1474474c4490b29 0x23b628e889c91d7 0x231a477c48d0b6d)))) (q (q (q (w 0x12642e248c7862e 0xc9c194807e8933 0xca632983a0864f 0x912329c54f0ad1) (w 0xc2415e48f18a4e 0x1b0c33148f38b0a 0x86a47ac6cf0cc7 0x1fc247bc26704ba)) (q (w 0x16e247cc18b031a 0x10522dcc5bb0ae6 0xc1c42745bb87da 0x132426b484f8b0a) (w 0x153c24685b891f7 0x175c32883a091fb 0x25c12e807e8ca3 0x2406068840a91ff))) (q (q (w 0x1fa481c1d109c5 0x862482c163012e 0x18ea483c51903a2 0xf9a2fdc5fb0d4e) (w 0x1b42fa85d70cb6 0x18ee36c866a8baf 0x196e28281e50415 0x19ae2c481e50575)) (q (w 0x1a9e1be850f09f5 0x182a484c36b09c5 0x594099490b8d0e 0x243e0d78210921b) (w 0x164a488c0b90801 0x145c2704913889a 0x245e22488a0922b 0x164a48cc44f0b25)))))) (q (q (q (q (q (w 0x294486491b8872 0x10b40be8112921b 0x247e2558112923b 0x1982490c68d0c29) (w 0x1ad4304466190e2 0x19541d046098c2e 0x248e1bb84fa8cab 0x185a320c6410975)) (q (w 0x11242c945e58bca 0x249e288858e924b 0x1b2494c4c909dd 0x11042c945f78bee) (w 0x17a62f4860c9257 0x182a303c6c30c0d 0x17442c9460b9182 0x2374348460d8882))) (q (q (w 0x1b2460c5ab0d23 0x1fa30fc27d0c3e 0x138a46ec2890502 0x162c15e492d8a32) (w 0x10d42c9492f81e2 0x1072499c5d11263 0x22f430b49358872 0x189631282aa8c2f)) (q (w 0x177245ec1b50555 0xffa49bc0ed01d2 0x11a41ff49398af6 0x147402b83949277) (w 0xe14211493d889e 0x248426b493f883a 0x248626485050cb6 0x2e408c88710c49)))) (q (q (q (w 0x174c2c94625885a 0x196632c83a090e3 0x1f324a0c2f10fed 0x1f324a1c83d0b16) (w 0x19ba4a2c8490b12 0x19be25b85e38bc6 0x113c28e80570731 0x17be36085ee928f)) (q (w 0x175636285d50001 0x62603081890295 0x9024a4c59b0b6d 0x10720dec1bd044e) (w 0x1fa4a5c0e7090e 0xe9c240494d8dfa 0xecc23f4481890a 0x105e1f68416890b))) (q (q (w 0x22e24a7c0f70245 0xc7403f48b98516 0xf0c1c7431d863e 0xfb41ff4951878e) (w 0x255629384e692a7 0x185e15586170415 0xd221bac35506e9 0x1840a14957832e)) (q (w 0x1f8c24687da92b3 0x18c471495b8fba 0x11fa471c4570286 0x149c2d5495d8796) (w 0x17ee2fd806c92bf 0x9bc13c83138626 0x258e073811e92c3 0x25960f2854f09e9))))) (q (q (q (q (w 0xcc24b3c54f0fc1 0x139a4b4c07300e2 0x257c121496b8396 0xbe4175874e92bf) (w 0x25be29085c292db 0x9124a6c7d71299 0x106a4b8c3cb079a 0xb741204973890e)) (q (w 0x1ae636c86b892eb 0x245fc097117d 0x17ec18845d98bb2 0x16cc2b5815b04f2) (w 0xc462da856b04de 0x17ee1f680f10829 0x13c24bbc37d09ed 0x21f24bcc54f0992))) (q (q (w 0xfc07f487d807e 0x7e602081f881ff 0x12821bfc35706fd 0xf7c2af44a187ba) (w 0x156e1ef855a8abf 0x7ea251c3dd0945 0x1040fa41fb8082 0x15761ef855c83eb)) (q (w 0x68a0fbc04103ed 0xfc07d41a384be 0x40601f810081f7 0xfaa07ec03f01f9) (w 0xf402c425f87b2 0xfae1ee890480b3 0xf9a47fc3df11fd 0xec1bc43e787a2)))) (q (q (q (w 0xdee01d837a86f3 0x132025c0350095 0xd341af404d806a 0x125e1ea849686bf) (w 0xd822aac3d70aa9 0x10e446f4361869a 0x21362c4884c920b 0x17aa2fdc4290bf5)) (q (w 0x232c1e045eb806a 0x255e14489568783 0x258249bc037126d 0xebc471496184ee) (w 0x232e46588d091c7 0x23462df85210abd 0x1b2000c5df0001 0x17d403645df8bf2))) (q (q (w 0x2362ff808c80db 0x67a04ec6010139 0x195c1d0419f8c22 0x114e33b84528743) (w 0x15fa28fc6a50a3d 0x1af42bf45f58d76 0x15fe35f857e8bf3 0x147a0cfc6d9033d)) (q (w 0x1ad434e451f8db2 0x180635a86b28bff 0x114a308c6870ce5 0x1b342fa44538d0e) (w 0x17e636185f88beb 0x186230ec6430c39 0x190c04646198c86 0x276321809c811b))))))) (q (q (q (q (q (q (w 0x17ca036c6c500d9 0x1b1c32345f38d8e 0x176636385d88c87 0x1932194c6c70651) (w 0x1b0435146478d82 0xe8633c83a08c9b 0x2307c63d0c1d 0xd5400940018c7a)) (q (w 0xe961d2801286ab 0x4a1a5c34b0025 0xebc009435786ae 0x18f63818012875f) (w 0x4a32bc7fb0025 0x1dcc00946738f1a 0x19e640980128cef 0x4a343c80b0025))) (q (q (w 0x203c009469d8eaa 0x1a9640180128d47 0x4a359c7a50025 0x1ef400946b58fce) (w 0x1af639a80128d77 0xed2009c8070025 0x241da400f801e 0x4600883b48013)) (q (w 0xde21dac7070769 0xd3c1bd4379869e 0xde61e9837886f7 0x195a1bdc3d306f5) (w 0xf6c1bf46578e1a 0x68e02081a286ff 0xd2a35fc26911a1 0x10c1ab434b8e0a)))) (q (q (q (w 0x18f6019863c86af 0x19ca1dac70d0769 0x1bbc33b46738de2 0x19e639286788cef) (w 0x1a72343c71d0d0d 0x1c84351469d8dd6 0x1a9638a86a48d47 0x1aca360c7110ffd)) (q (w 0x1c0435a46b38dea 0x1aee37c86ba8d6b 0x4a35ec6e70d79 0x162c2fd40138e32) (w 0x1b0e47088ca8bf7 0x1b1614f83550819 0x1d82363c2a1075d 0x402366c747036a))) (q (q (w 0x1b66092811d0866 0xb82363c29f0d8d 0x1bae463807f025a 0x18c2378c2810512) (w 0xfa404c470390a6 0x150c12443e98512 0xd02383c373005e 0x184120470d850a)) (q (w 0x59405281008e23 0x1dd43b885dc8e33 0x155e2ab84f68e6b 0x24123aac5850575) (w 0x77c49b477381ce 0xbf424385c48f1b 0x217c31d892f0bf6 0x1e360f0878c8f4b))))) (q (q (q (q (w 0x1a723dec48b1121 0x1f6a3f3c011001e 0x1f8449782bd0ee6 0x1fee1f188908ee7) (w 0x4a3ffc51109f1 0x1af2401c295052e 0x10e42c74807852e 0x165a407c5111017)) (q (w 0x21dc2da4813886a 0x16140f085530576 0xdf428884f69197 0x3c00486b291a3) (w 0xfc41ff48e18022 0x25f6023820c92f7 0x25fe024817b0231 0x260624584911121))) (q (q (w 0x1652381c7030555 0x10e445049838872 0x17ec48f83fe9143 0x261626484f2923f) (w 0x18ec48585e7123d 0xfb421686230c56 0x14144c2491f81e2 0xdea4c2c58903ca)) (q (w 0x16d24c3c5df0c8e 0x16524c4c5810a9e 0x263621c898b8a22 0xca2477c58311dd) (w 0x21d4209498f8a9a 0x145c2c848758b66 0x264e2c185b49323 0x13dc27d82670abd)))) (q (q (q (w 0x265e28b8982932b 0x13824ccc5a71311 0x169c477499b8a1a 0x2cc23583fe933b) (w 0x22dc2b5499f885a 0x268e31d86029343 0x1aea4d2c2910f3d 0x1f040088009001e)) (q (w 0x26a60d884d6934f 0x135a470c7a911c1 0x18a24d5c4c90a0a 0x214c15549ad8bfe) (w 0xddc2a484f690a7 0xdc01a8114935f 0x18ac2f389109363 0x1f9e00487e69223))) (q (q (w 0x210441d83ed133d 0xd1418f88dc9367 0x263441649b58692 0x26e6441856a936f) (w 0x26ee10581dd09f1 0x2216283854f1109 0x26f62a685290ad5 0x26fe1f7845f07fd)) (q (w 0x14a629484cb09ad 0x27062a785810b65 0x262a4e1c2fd0681 0x17d436d49c58892) (w 0x271e1f6848d0b66 0xaba4e4c2fd0b69 0x273606a89cb83a6 0x1d9c14a82970cee)))))) (q (q (q (q (q (w 0x27462a484f8939f 0x14a426e835b0651 0xc2c2a985b493a7 0xf8c4c7430b8b4e) (w 0x16ca4c7c5710ad6 0x16da4eac3d707aa 0xd824ebc15102a6 0xfc41ff8401077a)) (q (w 0x1b42fb86450bb2 0xfbc22883fe80db 0xd441a6840088a3 0x276617e898886a3) (w 0xef61ff83bd0801 0x276e1f184670969 0x27761e883d50971 0x277e1e883d70add))) (q (q (w 0x20fa22fc45f096d 0x1af24f0c79503aa 0x17da4f1c0c301aa 0x263e2b8898f07ca) (w 0x135a4f2c0d50fa5 0xc342fb49e78356 0x5dc08c49e9861e 0x14cc19441778092)) (q (w 0xaf2299c52913a6 0x82a3c6c2bb0f1a 0x243a4e9c1a703be 0x243e4e985db008e) (w 0x2084404871b1121 0x279e26689e693a7 0x27ae1e883d70ad1 0x12d24f6c2970d75)))) (q (q (q (w 0x16aa4f7c3d107aa 0x27ce23889f18a6e 0x1d7c06180d50025 0x27de2a685b493eb) (w 0xff24fcc26d0ad5 0xbac3d049fb87de 0xa544f249fd85ce 0xde24f2c2af052e)) (q (w 0x19543238891092a 0x275c076811293ff 0x195426685da9403 0x35406186c09407) (w 0x53c0ac84b6940b 0xd241448324829f 0x1841f44159868a 0x281e26589a887d3))) (q (q (w 0xafa435c28910d5 0x30c3514a09820e 0xdf441b4a0b8ec6 0x1b3c3318402941b) (w 0x19ac43b8998941f 0x10b449d49998612 0xabc05584009423 0x137426a81a50afa)) (q (w 0x1eca509c6630d1e 0x17341a24a158a22 0x7fc2784a178642 0x28662a785810ad6) (w 0x24ba50dc5cd0b21 0xc244ce8a1d90ee 0x105408284b6933b 0xfb42c1848d1276))))) (q (q (q (q (w 0xf8c2a54a1f88d2 0x152e2b8856b07ca 0x10b41f2817b1125 0x254e21489529443) (w 0x288e16682d50f71 0x10b42348a0f0b55 0x22be21488ae941f 0x28963a680d50d75)) (q (w 0x282e3b180d51415 0x20ea513c2970ce5 0x19ca514c8411266 0xa5c14a81d503b2) (w 0x2e43da4a2b855e 0x198c34283ff143e 0x1b2436786d30c76 0xfb421484690b56))) (q (q (w 0x226e44d84b4945b 0x18da517c5d1122d 0x198408a4a318c22 0x28d613381f49467) (w 0x26a251bc4fb09ee 0xb344ce453d8a7a 0x104c4d785b29353 0x26be2c1863b0dae)) (q (w 0x28e62c1848d0b65 0x70451dc2970fa5 0x1d3c4f28a3d83a6 0xbcc17a879f0f12) (w 0x181c3404a3f85e2 0x180450c84d69483 0x1b44431868f1433 0x13242d586c90d9e)))) (q (q (q (w 0x14443ef87e10a62 0x290e2cd85010a2e 0x17443f187dd08d2 0x220c2b44a458b9a) (w 0xb43e948838b66 0xabc14b829509ca 0x19bc2fd4a4783aa 0x190c2f6466f885a)) (q (w 0x14d449045ed86be 0x281a321c1b104ea 0x17fc31a452f8a5e 0xde2524c4f5140f) (w 0x3c40768a4b8bfa 0x2134279811302ee 0x197c33488630bd2 0x12da0bbc1e50b12))) (q (q (w 0x242c34281131296 0x13bc0f18a4a9297 0x6d44644a4b89e2 0xde432386549193) (w 0x15f447382aa949b 0x232616981b51192 0x239e4978a310bf5 0x170a518c1bb0555)) (q (w 0x106a133c26504ce 0xa444fe4a4f8862 0xb9c51f4a518f9e 0xbc4173879e947f) (w 0x29560e782ae94a7 0x102a52bc3670815 0x75c1d84a598886 0x6fc3e94a5b8386)))))))) (q (q (q (q (q (q (q (w 0x110c2c94a5d839a 0x29864dc8a3894bf 0x18261088609022d 0xce243bc8771311) (w 0x139a430c66b10c2 0x5e40894a63878e 0xafc50384f094cb 0x299e28381e50a9e)) (q (w 0x268e20a89a30225 0x22f2464c0b91191 0x19b248fc0b9123e 0xffc2098a6990ae) (w 0x18bc08a4a6b87da 0x2e44d2462f857e 0x63c145834894db 0x38400280e494df))) (q (q (w 0x38628e876c800b 0xafa072c57b1471 0xafa538c65f10be 0x234c3344a738c72) (w 0x1a5e34b84ee94eb 0x269243fc17d10fd 0x247253bc4d7036a 0x110c493491d8cc2)) (q (w 0x29ee289859094f3 0x1cc422185fb0fb1 0x29f628e88ed0b2e 0x28da53fc51d0b21) (w 0xddc20c41a18342 0x10542bd88ee9503 0x26ae0da89aa9507 0x24023fdc3e50ff5)))) (q (q (q (w 0xda4203490186d2 0x16962d285b2950b 0x34420580230241 0x2a1e07b87da81a3) (w 0x160c544c3ed0825 0x10e422187db0fb2 0xdec07785fc9517 0x1bec3ea8a8b0b76)) (q (w 0x110c3ec844f0e62 0x3be21c87db0b06 0x1f622fec4390fb5 0x10e41bf4a8b8886) (w 0x184436e8a82951b 0x3ea541c6370c66 0x106c0b58a8f813e 0x23741a14a91883e))) (q (q (w 0xc842e681831527 0x11bc3a74a17942e 0x48c3b6818b1486 0x107c3f183870a3a) (w 0x164c49985cd0fba 0x17fc50c4387887a 0x16cc36d86df0d1a 0x1f8c4ad854f0b36)) (q (w 0x132429885d10b9a 0x113c3b687df0b26 0x1f6c2c3851d0a2e 0xc421c3c501070e) (w 0x164a50cc54f0b36 0x2a5e3f18a958b9a 0x1a3c36b86b11432 0x1f543e78a770d16))))) (q (q (q (q (w 0x1db422785010df6 0x1f7c29884c90a3a 0x286615885870a2e 0x24c417e89930fb5) (w 0x10224c9c5d10686 0x1d3c2188a9981b2 0x11a423787db0fb2 0x11744c987dd1472)) (q (w 0x247e166891e9327 0x24ec0558a3d055d 0x1e2448f879f14e2 0xb340f2864301e2) (w 0x26ba321c3ed0b0e 0x1f6c4ad87d907da 0x144421284390886 0x26ba51ec7e30b36))) (q (q (w 0x16ca54dc59b0a22 0x153c54eca771102 0x1db254fc4c90a62 0x129c54e4aa19166) (w 0x290c26485810a9e 0x1444298876d0fc2 0x16543ef85010a3a 0x166c21587db132e)) (q (w 0x17342e887e30fba 0x2a762128a3f0f9e 0x1f841c38a19150d 0x16541c3c7cf0a22) (w 0x286654e8731084a 0x2862543c5310fbd 0x140c4bc4a19947e 0x16042a7892892f3)))) (q (q (q (w 0x178c20949298a06 0x165451f83868bc7 0x16ac36584b4870f 0xe1e22783868d97) (w 0x174454eca3f0f9d 0x2a9621a85949547 0x1db2553c4391165 0x10e45538595148a)) (q (w 0x29163ed8a3f0f9e 0x1a3c36b86b10621 0x153c2c08a770d16 0x1db43f085310992) (w 0x265c55385110fbe 0x166c15886fb0faa 0x1f8c21885950a02 0x1f6c51f87cf0b9a))) (q (q (w 0x29dc52287d894ef 0x16fc134832e948b 0x1b2436b8988865f 0x29de28184d68b7f) (w 0x14c43c48a470fbd 0x1f4a523c5270a72 0x10223e9c0c501ae 0x25b43e98aa98886)) (q (w 0x1f4e2cd85ab08ba 0x14c43ef851911ad 0x72c10a47d38fa6 0x144c27c4aab8a32) (w 0x15242a787e1155b 0x2a2a557c59b1472 0x215c3088685143e 0x1f8c55786db0dc2)))))) (q (q (q (q (q (w 0x286451f87cf0b9a 0x165452283870e62 0x2a7c3f04a8b8a3a 0x140428b85110fbe) (w 0x256c2c18a9f8b36 0x28fc3e785cd0fc6 0x1db42528a450822 0x259c2d94a8b9516)) (q (w 0x24ec32f86d71536 0x256c3cf859b0172 0x1f3c2e682910fc6 0x10443988a19147e) (w 0x1f641f68387094a 0x2a2e5228a8b11ae 0x1f3c2c185cd0fc5 0x2a2e5228a3f1516))) (q (q (w 0x2a6e1f680b91275 0x2abe2a9854d1121 0x1f6454fca9f11ad 0x215c3088685143e) (w 0x28642d986db0dc2 0x160c2cd83870e62 0x2a7a558ca45091a 0x2ace522848d0b06)) (q (w 0x1f64234837b14d5 0x153432a86471566 0x160c2468ab10a9e 0x291450c87d10faa) (w 0x1f8c2e68a9c9563 0x16ca558cab11567 0x1f8c4ad859b0a9e 0x28fc3e78ab58b9a)))) (q (q (q (w 0xfb449d865f0dae 0x161c25284111432 0x21a43e94ab7948a 0x166c2a785b30db6) (w 0xa443f1895b0f3e 0x7b425284110b9a 0x2a2c0f887e10b0e 0x23643ec41ed948a)) (q (w 0x7c43f08ab70fa7 0x2a2e5458ab10eda 0x153c3f08a3d1315 0x286425a889b0cfa) (w 0x1652558c7e3094a 0x16ac28886c9147a 0x1f8c2a785610fc2 0x2a7e54f876c947b))) (q (q (w 0x215c49d87d911b2 0x2ac451e8a390db6 0x28642e687e30b06 0xfcc244859f094a) (w 0x28f654e8461148a 0x2aca558c5cd0f9d 0x2ac2559c5ab0b36 0x12d425d895b02fa)) (q (w 0xf8c55986d30d0a 0x1cc450c846d0a6e 0x12945228411070e 0x2ac646c876c9433) (w 0x256c0f6c1ed153d 0x1f8c2c184a50822 0x291451f87cf0b9a 0x2a7c53687d8953f))))) (q (q (q (q (w 0x28641c387311516 0x29b40f687d89433 0x256c2c18a19147a 0x28fc3e785cd0fc6) (w 0x10441c38731094a 0x2a8c3ee41ed948a 0x87c28f41ed83da 0x14240da820a843f)) (q (w 0x28660f68592870f 0x1f8a51ec5790b55 0x166c3e78789142e 0x16ac51f896d05ee) (w 0x2a6c23486630d9e 0x11243ed87310fba 0x1bf42988439089e 0x286650c84250fae))) (q (q (w 0x28643ef81ed1321 0x60c18e8a929433 0x58c2e24a45831e 0x1f640f68a5e94db) (w 0x6d447d41ed9432 0x7b44d248fb8a62 0x123c244889083db 0x178e2f184b48913)) (q (w 0x16524d2c5cd10cd 0x5c41a04a198a1a 0x33408f4a8b85fa 0x144c4b34a938316) (w 0x2a7e28c859492cf 0x2a8e0ee81a50429 0x244a543c519150d 0x18ec20b4ab38b96)))) (q (q (q (w 0x2ae645a8730956f 0x1f6a55dc8b10e61 0x264c3cf4abd954e 0x135c2b581b504da) (w 0x1a6c34686ad0dba 0x290c278869910c6 0x14c40f2854f0992 0x145c28887df0fc2)) (q (w 0x166c2c28abb0a02 0x2ae43b681ed0f6e 0x2a74398844f152e 0x2ae60da8920952f) (w 0x2aee4c4854f1371 0x2afe05780b70bb1 0x128a4dcc9b90b69 0x2a440b5840908aa))) (q (q (w 0x2b062188a4f083e 0x22662db8899096d 0x2a5c3ee8a1d11dd 0x28762cd81ed0f6e) (w 0x2b0e2168469096d 0x12f654884bd0811 0x1edc166866b0ee5 0x254a3b9ca9703da)) (q (w 0xdec55f841714d2 0x3c415f81e503be 0xa5451d4ac5859a 0x19ac0768312958f) (w 0x7942c482cd057e 0x7140ec8a3a9593 0x174455a4a3b93ca 0x16640f687b70b12))))))) (q (q (q (q (q (q (w 0x1b7447d87df0a2e 0xafc31886330d1a 0x2a5c16687db01e2 0x7942c48a3f0f9e) (w 0x23ea2ccc1ed0f6e 0x21e242dc8bd10b6 0x39c34d841d0dba 0x16242be8a6709e2)) (q (w 0x1ef243cc54f03ca 0x133c4bf89f3061a 0x1b3c3b98a010b66 0x217c36b86b90bd2) (w 0x24ec32f86690cc6 0x10b42cd854f10f2 0x28bc54a87dd0fc6 0x1f5405c885b0fbe))) (q (q (w 0x2a5c16686fb0fa2 0x1edc2c48a3f0f9e 0x138a3b9c59903da 0x1ef631682ab034a) (w 0x153c1bb84f50d42 0xd9c2e687e31582 0x1f7c28b88a1145e 0x2a5c166810310b6)) (q (w 0x7942c48a3f0f9e 0x1f642cc81ed0f6e 0x166c2d545998ee6 0x9bc42f86cf1592) (w 0x2ae4345868f04f2 0xd9c3ef853111f6 0x2ac204840b08ba 0x1f543b987d90b32)))) (q (q (q (w 0x7b43db82cd0df6 0x264a2ccca3f152e 0x1a6c35686dd13f2 0x153c52184f110c6) (w 0x162451f87cf148e 0x166c0f687b703ca 0x165428b87df0992 0x16643cf8a950fc6)) (q (w 0x16662838a3f0f9e 0x1dce0788a711535 0x1d3c51d86430fbd 0xfb43188857133e) (w 0x10e43ed87730f3e 0x11243ee84430fb2 0x16240f28599084a 0x7b43db8a97059a))) (q (q (w 0x10e43ed80f1057e 0xb342c481e50b32 0x166654b81ed0f6e 0x1f6c2cc898d0fc1) (w 0x1dce0b580fa8c87 0x12d2101c2030229 0x153455787fb08da 0x105451c817b07e6)) (q (w 0x184434286dd022e 0x10ac31b86331216 0x77c2ee43f38b36 0x12407741e183c2) (w 0x1f5431b83f30c22 0x3c42c586fb0fa2 0x10444ad8595084a 0x2874187830d0fba))))) (q (q (q (q (w 0x17443218a1b0fc6 0x28fc3e785990b22 0x7b43db8a97059a 0x1f642348ac481df) (w 0x10942c587d10886 0x27a407787dd0b2a 0x1bec3ea85df0c8e 0x1f8c50e830f061a)) (q (w 0x16442e886431436 0x2a5c1668a3f0f9e 0x19ba077c1ed0f6e 0x110c0bd87d908d2) (w 0x17444ad87dd01de 0x1f3c2ca85911436 0x2a5c3218411147e 0x1f8428881ed0f6e))) (q (q (w 0x173453e40ef8b32 0xc3c0ad87cf0fc6 0x217c31d892f060a 0x1edc54b80ef0eda) (w 0x10942c943f383da 0x1f3c3f181170b9a 0x3b4182830f02a2 0x16660f687b7152e)) (q (w 0x25222eec5d10b2d 0x165c2e587e3092a 0x109421587dd0a3a 0x1b742c580ef0eda) (w 0x180c2cc892f0c66 0x7b43db8a9707e6 0x239c44787d88c6f 0x5cc0a987dd0e9e)))) (q (q (q (w 0x45408b80ab02ea 0xfcc30185990c6e 0x7b43db8a9701da 0x5ce2e5859282a7) (w 0x2a821f9c0ef1561 0x54c2fe459981de 0x3bc07041538b32 0x166628e85dc81c3)) (q (w 0x29721f9c3f30fb1 0x2ac15785fd852e 0xd2231bc0ef0eda 0x1d3c321c5d10322) (w 0x254c50884730fba 0x28cc31b83ed152e 0x7b43db80f10852 0x1f3c31b826d152e))) (q (q (w 0x1db455e83f3147e 0x265c3ed485b81de 0x1f8c2c2862f01e2 0x14645558a1b03ba) (w 0x1db451f87cf04da 0x2e40f687b701de 0xbdc3c48a9707e6 0xd02317c85b0f3e)) (q (w 0x5c455788799392 0x1b5c342894b1442 0x14c42d586c90da6 0x14742cb85cd0fc6) (w 0x15dc2bd835b0872 0x28444df84030fb6 0x1f443ea84691536 0x2e4077876d0df6)))))) (q (q (q (q (q (w 0x21a44af488f952e 0x18140d282610b36 0x464312807f0fc6 0x29bc0b88183064a) (w 0x1f5c37e83430692 0xbdc3c48a970172 0x25b432187dd08d2 0x28fc3e7885b0f3e)) (q (w 0xfcc13680ef0eda 0x18bc44787de84c3 0x190c3ee83f302a6 0x1f3c42d879f12da) (w 0x21e20a9c26d147e 0x4642d581710ac6 0x198c36b85e90d9e 0x16140a9865f0cd2))) (q (q (w 0x9842e687e30b36 0x2a5c05c81ed0f6e 0x25b432187dd08d2 0x28fc3e7885b0f3e) (w 0x1f7421683f304da 0x216c3cf896d0c86 0x9b41f98a3f0f9e 0x10b43e94153952e)) (q (w 0x986077876d152e 0x109413085990fb9 0x2aea2ccc0ef0eda 0x17743f08501150e) (w 0x3bc3b6844114f6 0x1772312c59b0ba2 0x254c3ed843501c2 0x11cc08c860510ae)))) (q (q (q (w 0x1f8c31287d90166 0xbf40b88197064a 0x190c1a183490e9e 0x2a5c3eb86fd0ba2) (w 0x26e221ac59902a6 0x1db42808a8712ce 0x1edc2c2859b01de 0x1f6c405862583da)) (q (w 0x18be17e87e3143a 0xaec0ee80e10435 0x217c42b8a110aee 0x2cc08c86030c0a) (w 0xc9453780910e9e 0xd2417e81710c5e 0x1edc3eb86fd0686 0x1db40a98a9703da))) (q (q (w 0x10d43ee859901de 0x18be2818aba8123 0x1db417e8a1d1579 0x190e2e687e301de) (w 0x291c08c860b0b55 0x2602305ca970c6e 0x2b0c510824b0a56 0x1a0403f85ab13e6)) (q (w 0x181c0c1818f10d2 0x2e408c896d0c0a 0xd040b8860b0f3e 0x17343f1859b0c86) (w 0x1f443ea84690122 0x2a5c3eb86fd0df6 0x1f4c21a87dd0b32 0x1712048c0ef0eda))))) (q (q (q (q (w 0x1734192834507d6 0x1f6221ac28b0506 0x17a446c81190166 0x98423785ab0daa) (w 0x61c0c187dd0e9e 0xa0c03f8a9702e2 0xa143c485390516 0x1f5c21a87e30b36)) (q (w 0x3bc3b680910dfa 0x181e31b879e8b33 0x1edc364885f0579 0x18942c8460b83da) (w 0x1f8c0a9834505fa 0x24437e87d7086a 0x16662cc80ef0eda 0x414507835b0a15))) (q (q (w 0x177c3fd864d1126 0x154c2a68aaf131e 0x25242da89890916 0x1bec3e887d50c16) (w 0xa0c03f814d02a6 0x7b43db85850516 0x180436486d704c2 0x1b4c3428a210da2)) (q (w 0x1e2429c84690b56 0x10d43f1859b050a 0x17443ee86fd0fae 0x1db40488a970b32) (w 0x12bc2b6410581de 0x276c557450b8b62 0x4644df850b0b66 0x142c05c86068a17)))) (q (q (q (w 0x18043428a21020a 0x1b4c36b85e90cc6 0x1b2436a86cf0da2 0x1f443ea84690b56) (w 0x14e40a98a970df6 0x1fc0a682850f12 0x16142cd828b0506 0x10d43f181ed0f6e)) (q (w 0x1db404886fd0fae 0x17443ee826101de 0x1772048c3f30b32 0x13f43f041058892) (w 0x152415f81dd09da 0x1b5c20c8a3906ee 0x54e2c2885f0c76 0x2a721f9c51d0209))) (q (q (w 0x10c420440918122 0x13b62e68a7e8833 0x902070c0e10b21 0x71c4548a7b0346) (w 0x25b417d879f0f12 0xc94537808f0e9e 0x173421a83490686 0x1bf43f18a3f0f9e)) (q (w 0x3bc3b681ed0fae 0x54a047c091008a 0x1edc3ed895b01e2 0x166c2d68a9703da) (w 0x23e55387dd011e 0xbdc3a789e50f3d 0x874142878905f6 0x3bc3b68a3f0f9e))))))))) (q (q (q (q (q (q (q (q (w 0xbdc2fe879e82a7 0x1f4a192c0ef0eda 0x2a5c31182ab0172 0x1e2446d879f034a) (w 0x28fc3e78153064a 0x24402280ef0eda 0x17443ee8261011e 0x1db451f87cf01c2)) (q (w 0x3bc3b6851d01de 0xc944f2874e811f 0x23c163879f05f6 0x2460f687b7152e) (w 0x84c12085130345 0x2b1c00f802511b6 0x1e2414281c7055e 0x1f3c077876d0122))) (q (q (w 0x23c163879f0596 0x23e0f687b7152e 0x24604380830971 0x38604280870ae1) (w 0x3be3538a3512ed 0x54e0c7818300fd 0x176a0f6c1b509b9 0x9342784261835a)) (q (w 0x56c2ef432584a2 0x93c25d84b70116 0x142e07a81228973 0x15362ac83230b85) (w 0xd7e2ea864506bd 0x10ce07b8433083d 0x1fc07ac0f50581 0x15661458283063a)))) (q (q (q (w 0x12da2ccc4cb1405 0xaaa231c4630916 0x16aa2d8c1b5015a 0x80c15f45d59272) (w 0x1ec03e83308407 0x17f62bd85b28663 0x1f9a303c5130b29 0x7c4556460b8eb2)) (q (w 0x724038828e8c4b 0xa6419d8357065e 0xe1410c821b0536 0x29ec0f8826909f6) (w 0x9a628985950c4a 0x28b2197c2eb0f5d 0x1cb43d685a70a6a 0x1ed43c287b10f56))) (q (q (w 0x29aa174c32f05d2 0x160c24680b908d2 0x1d7c3ad874b0eca 0x241c174875d0e4e) (w 0x724038828f0b9a 0x86410d88f701fa 0xe1422788d9138a 0x13ec1ab808f06ee)) (q (w 0x9a4160829b0532 0xa444c6829d0c4a 0x144c53d8595084a 0x24c10c426983e2) (w 0xa6c1ab4219842a 0xba62398952851f 0xcbe16782c50f71 0xcbc3b782c30ed5))))) (q (q (q (q (w 0xb3c16987328587 0x1dbc1688728859f 0x12b42d942cf859e 0x1b5c281854f0ca6) (w 0xe1636886010d92 0x147a0b2c16501f9 0x872256c7fb0aca 0x15c10e451f80aa)) (q (w 0x212c3ce46258a3a 0x190e46c87c28c6f 0x1ee42ee87c7085a 0x1cca322c4250e5e) (w 0x1cf2326c7a1058e 0x1a9e39d873f084e 0x1bee2168429106d 0x1bec417842b1059))) (q (q (w 0x10a43f746a78d4e 0x1a9c2ee87ed0e66 0x140c27845dd884a 0x39420a46fb8992) (w 0x1a7c34d86110dba 0x396246854f0df6 0x153c36488630df5 0xf7c1ee85c08d3f)) (q (w 0x18de16886368dfb 0x18de31b864d0f71 0x174a3acc2970d69 0xa5c33c476d8892) (w 0x1f4e175808e8fa3 0x1a7e2d585810d3d 0x1f563e282c70f59 0x1eb23f3c5311459)))) (q (q (q (w 0x174c2c8485b85a2 0x216c3f748798a3a 0x1474474887890b7 0x16543b6859090f3) (w 0x21e62d688788edb 0x1d6c246846f1131 0x1cea447c583105e 0x2a9c39e489391b2)) (q (w 0x236e2c089789153 0x1a7e298859b0d3d 0x1a142d585670969 0x23de36d86e110d2) (w 0x28e42b285630d95 0x158e2cd848d11ee 0x24ea2b2c84b0e5d 0xacc47742a7854e))) (q (q (w 0x123431d86d70b76 0xa7435e48f78b06 0x242e2648a76920f 0x17dc2dbc4910b6d) (w 0x242a4adc58513d2 0xb443f6495f8a62 0x1ebc16387c692cf 0x1f0c16387aa92ef)) (q (w 0x264e149808e931f 0x102420380c706a9 0x110c14b86c0933f 0x7340df851d0b2a) (w 0x1ed416387cc9373 0x216e553885a9393 0x2a6c4edca690b75 0x23a4f2c42d091a)))))) (q (q (q (q (q (w 0x27e617589f38532 0x1d7a500c1530681 0x265c4164a0385f2 0xbdc3c54a1d9062) (w 0x16ec08489529467 0x19f433f863b10ae 0x2a9c3e24109896e 0x28ee04385ea946b)) (q (w 0x42621584690211 0x43c08589db1275 0xaba084c3ed0212 0x30c3b0410b839a) (w 0xa443e3410f8d0e 0x290e1498a3e93b7 0x42a523c48d0211 0xa543524a5d81aa))) (q (q (w 0x264a534c29714ba 0x29a43ae8a6f85de 0x4a534c585148e 0x29c614b8a5d052a) (w 0x4145348a6f0ebe 0x290c55383f50bba 0x16b428e876d0a3a 0x20bc0bc888e8edb)) (q (w 0xa54502488f8eb6 0x1774416888f055e 0x23c18483f311b2 0x1db443c89b90526) (w 0x166c5218aa70a3a 0x1f1c52386428bbb 0x1f141f985830c8a 0x2a9c28e85dd0f72)))) (q (q (q (w 0x3543b245dd9486 0xa5c14a82ef0cf2 0x190e14982af011e 0x190c0df81cd0fa1) (w 0x1d62321c51d1436 0x1d42322c1bf039a 0x23c06a876d85de 0xa5c14a82930d6a)) (q (w 0x290c3218645055e 0x160c52345dd8bba 0x177614885dc8c8b 0x1cca3e8c0ab055d) (w 0x177428e8a1b1486 0x12d42b08a3890f3 0x1b3c34086dd0b56 0x109c234848d0b36))) (q (q (w 0x6fc0e68806911f 0x24ec403c0ab055e 0xfb4213888f0cc6 0x1d14553873d1126) (w 0x18ba43cc5dd10f2 0x1cfa317c59b0a62 0x17762ee887911d6 0x87243cc3c504bd)) (q (w 0x1cca449c05103a2 0x29fc2e689b985e2 0x23da523c5dd0e5a 0x236439d86a70b36) (w 0x1cf45238745094a 0x1cbc14d890691ef 0x265c28e889311ee 0x241e2d389f29127))))) (q (q (q (q (w 0xfb4449865f054d 0x129446c873b0d4e 0x265c39e85dd0e5a 0x177417b872c9127) (w 0x212c32682850e56 0x240a326c8930bba 0xa6c14e86bd06d6 0x193628e864d0e5e)) (q (w 0x212e281854f14c1 0x1a9c32f83ed054d 0x1cf446c88f70e76 0x1cbc39684a5154e) (w 0x221c2d542a78bba 0x14c4234856b110f 0x2a9c4e3873c9127 0x1cec2c084c90a9e))) (q (q (w 0x248c43a48f791b2 0x12341f689d10b06 0x1474553873d0d4e 0x7c446c873b094a) (w 0x241c3a088f70e86 0x291c3a2864d054e 0xa9c474873e854f 0x27e43d742a78a3a)) (q (w 0x18da326c5dd11d6 0x177428e8977020a 0x1eaa082c64d054e 0x2940b2464d92ce) (w 0x236417587aa814b 0xa7455386a482cb 0xbb43c248e98536 0x240e14288f785d6)))) (q (q (q (w 0x14410e81c911ed 0x191447449078a3a 0x5942168903120e 0x41415385dd13e6) (w 0x10b4322885a82cb 0x23a629384de90b7 0x59446c885b0c99 0x59615381050bba)) (q (w 0x1eaa326c42b0c89 0x2a9c3ea864d11b2 0xa9c2ee8165020a 0x2364326898e8fab) (w 0x5943ea82c7146a 0x41615385dd020a 0x147431b8a1b1391 0x59608282a70bba))) (q (q (w 0x1e84153c299147d 0x4143da851d1436 0x592082c5dd02ca 0x1282082c10513f2) (w 0x5962e185c102da 0x54a2eec6970ad1 0xc8e1a483430646 0x43e3b080d5021d)) (q (w 0x16ca34bc86509dd 0x159439947d58b36 0x4bc0a445658c6e 0x18de01684e28293) (w 0x216e16382d30ed5 0x216c3ce82cd0ed1 0xd1414181529207 0x14d448549078686))))))) (q (q (q (q (q (q (w 0x40c08241b98372 0x1a2c152895e9247 0x1dec21c841a854b 0x166c3ea8a39090e) (w 0x24a41bb854f0b02 0xb4c15288630dae 0x12340848778854b 0x16543bd84250886)) (q (w 0xa943bf89970a2e 0x1dea084c2d30b02 0x235c3bc864d131a 0xb4c08487810a22) (w 0x1a7c10288928213 0x1ec42a7859b08d2 0x16542808517142a 0xa9649181090ed2))) (q (q (w 0x8042b588b712bd 0x15aa100c531040a 0x1a34356895f0412 0x80437d869910c6) (w 0x1ec42c0854f0a62 0x235c2808517142a 0x4243b482a50f56 0x19143d642019246)) (q (w 0x109422184390f56 0x42649181090402 0x806246848b1499 0x81621183830839) (w 0x239a104c28b0a3d 0x159c256428b891a 0x440078678854b 0x40409143839056)))) (q (q (q (w 0x147e0388053095b 0x159e078842b14c9 0x82a322c6b90d15 0x27c09148b78c32) (w 0x25de28b884692cf 0xafa4c7c6390afd 0xe0a381c0b90e06 0x19e21c1c82b0012)) (q (w 0x52c0a28063025e 0xdfe021837e938f 0x2b1a51ac0431519 0x32c4f14a478526) (w 0x281606c8a0493c7 0x1b12526ca3f14a1 0x65c1f446c58542 0xfa616288bc832f))) (q (q (w 0x3ba45ec42d1535 0xcac53640ef8a1e 0x16c616985b08657 0x56239ac6ed0e69) (w 0xd341af4a518b9a 0x23ee28388fa86bf 0x1c0a100c3d50401 0x22ec3614703858e)) (q (w 0x22ee1ea89808d87 0x218243ac58310e9 0x160444248618592 0x26062c28a66910b) (w 0x12220f0c03903c1 0xf443fd448987aa 0x29861eb8aae8ff7 0x287a014c0290e0d))))) (q (q (q (q (w 0x277425c4707884e 0x3962c380e48973 0x243a3c6c2cd0f19 0xf544ff490f859a) (w 0x80e166820293bb 0xa922a5c9df0a95 0xd4403642a587a2 0xc464ea831080db)) (q (w 0x151a0bbc2cd02ed 0x8021a8c5450752 0xdbc0144201869e 0xdbe2c083848053) (w 0x5da1c2c34f13b9 0x4c422d41778a0e 0x15160ee89d088b7 0x7941f489ad09e5))) (q (q (w 0x1a522a3c4c90b12 0x14142a349ad8c72 0x6cc0d485da8a8f 0x2776112824093a3) (w 0x269e23e8477134d 0x277e42b88690ba9 0x9224f6c29513d9 0x11a420149ff80c6)) (q (w 0xabc14a8a24943f 0xa4c17687b6944b 0x28944f681d30f0e 0x299609a8a25852e) (w 0xb824d0c54f1341 0x5ec45d4a67862e 0x15842a984bb096a 0x9e413788ba896b)))) (q (q (q (w 0x29a6057897a8ac3 0x1d52242c3a90909 0x172c3f847558612 0x35c20547f78fee) (w 0x14c426e4a6d86d2 0x29f6178872c94ef 0x1e02543c9ad0cd5 0x2112546c77f0a06)) (q (w 0x2a3654685090a0e 0x29f254bc5410021 0x14fc54b4a9b82fa 0x2a6e54d8338952f) (w 0x262254ec2770ed1 0x11040b94aa18b36 0x70c54b8246955b 0x1ee454388fa848f))) (q (q (w 0x1dba543c7a10fe6 0xbc43d74aaf85e2 0x2ad60f2869e9563 0x1ee255cc2f10fe9) (w 0x9742af4abb85e2 0x27041bb8972957b 0x25ce43186d71252 0x51a560c5750575)) (q (w 0x174c48c4ac58796 0x1e84164879c958f 0x1174460432f865e 0x2b262c187ac9183) (w 0x234e2d588d30da9 0x11fa565c0b908d2 0x16143224acd92e2 0x6dc1ae8a76959f)))))) (q (q (q (q (q (w 0x6d43d94ad18a12 0x2a843e64ad3908a 0x2a8636b885f0cd6 0x1d02543c32f150d) (w 0x242a56ac8310172 0x55c08949a19342 0x3a607482be95af 0xcc256cc4211035)) (q (w 0xf7c27b43318dfa 0x26c15f4adb87b6 0x2b76162866a8137 0x2b7e0da82c50419) (w 0x1ea2570c2c51241 0x2a2c25b4ae38522 0x195a477c48d11de 0x27fa32bc1c103a6))) (q (q (w 0x17bc2ef49ff8392 0xa4c3d4404b8096 0x251e1ac89468bdf 0x2b6a37ec6fd1055) (w 0x1642545c8270a22 0x23f44134adb8a22 0x18cc40b86dd14f2 0x239e246892f11ce)) (q (w 0x1f0414c82eb0fad 0x249440f86fd11ce 0x246439c48e79036 0x164c21c88e711fb) (w 0x2b9628881f691cf 0xb02573c4cd033d 0xa6c14e80fd15ca 0x1f403d84110b22)))) (q (q (q (w 0x40c47382fd03fa 0x1ec21c881a80f7 0x3c44f2407b8b26 0x10e4221881b102e) (w 0x207a03ec7c10b0a 0x164c03d807d0892 0x23f203dc8fd0dfa 0x2b8c03dc07b05a6)) (q (w 0x239e06582ae8823 0x23f247ac8f50b55 0x23f620887c1059a 0x206c37e89a91325) (w 0x1ec3d485930872 0x246439c84110f82 0x24ae49589e5903e 0x1174264817712a5))) (q (q (w 0x1314413882302e2 0x11244e28917098e 0x1c241e783d907ba 0x206c21484110f82) (w 0x205c05989e51262 0x5de48c87391256 0x6441a282930661 0x10444f281770c16)) (q (w 0x1ea41d583ad0746 0x217c497407b80f6 0x1ce443f863f02ef 0x1f0437e8307089e) (w 0x1fac13b88fd0822 0x207c48d881b00f6 0xaba03dc593124a 0xb344f14331819e))))) (q (q (q (q (w 0xbbc4cc82af0c16 0xa5414b87d70cae 0xeac1d683a30526 0xf3e03d85cd1056) (w 0x1e3c208c2ed1325 0x1f021e7ca8b079e 0x1faa1e7c3cf0522 0x264a1e7c3cf1486)) (q (w 0x274432a44c59332 0xe8c17c860a8caf 0xf3c3d483ab075a 0x32402781248747) (w 0xf3c4fc87a88757 0x174417887ea875b 0x182e1e787a900f6 0x1bf61e782f10f51))) (q (q (w 0x108421e807d0e71 0xafc51c80e71036 0xf6c1ee885f0dae 0x207c1e787a9058a) (w 0x1f040f285890c16 0x20ac2a7859b075a 0x1ec37e87eb0b9a 0x83c02288aa8f1f)) (q (w 0xe8c0c5834104da 0x1ea41d687c1058a 0x3c456c43a3879e 0x39c1d1873900fa) (w 0xeb43e083db07ba 0x182c40f83cf0f52 0x1ec3f585cd1056 0x14dc2b0407d85fa)))) (q (q (q (w 0x122c3fd86530ade 0x18cc26786dd1382 0xc3c03e82bf1302 0x207c3fc8709061a) (w 0x7942c485070c16 0x1734415854f0b36 0x1ea41d687c1058a 0x1bf43f5807b079e)) (q (w 0x1f63c786ad0c26 0x1f41d1c87715b9 0x1fac2e6882b0b36 0xf3c3d4807b0dfa) (w 0x1ee54583ad0f82 0xafa03ec1e512f1 0x113c54f43ad926e 0x1ee03d8776879f))) (q (q (w 0x158651f82f10bdd 0x2a7a2f7caa700f5 0x251c39c460b887a 0x109c234870707fa) (w 0x215c03d83d907da 0x1b8434286110db6 0x153c2f7881b1472 0x1352370c59b1516)) (q (w 0x208c29884c90a06 0x110c1c7835906ce 0x147434686e1102e 0x17bc40d8a390db6) (w 0xf6c1ec859b0a9e 0x17021ecca8b00f6 0xf741ef882b0b9a 0x207a1edc5610fd6)))))))) (q (q (q (q (q (q (q (w 0x1ec1ed83d907e6 0xcc203dc5610fd6 0x43274331839a 0xf6e2468a8287b3) (w 0x235a1eec5131111 0x106441943df8a22 0x158605580b91076 0x20dc41f84391431)) (q (w 0x1b862888aa48bdf 0x135a37ec35911d1 0x5c408947098a12 0x1fd44c687ee8e73) (w 0x1dde17885830b02 0x15dc31585e71421 0x263441c478f8172 0x160c3c782ab036a))) (q (q (w 0xaaa3c7c0b905a6 0x6d4284853110ba 0x1b8441f47a98aea 0x160c3c787a91072) (w 0x17ba370c0b905a6 0x1ddc2c184d1145e 0xe043de45ef8dc2 0x15dc5088a190cd2)) (q (w 0xaaa3bbc50d0172 0x137c0d283591222 0x265427b85211336 0x14342f7842d0eee) (w 0x16b42bb80b90dc2 0x149c4cd45ef85a6 0x160c4db46e1834a 0xb4c3d445ef8bde)))) (q (q (q (w 0x265c42247778172 0x17bc41d88330eee 0x235a2f7c5830b02 0x265c41d47778a1a) (w 0x160c2c087770f1f 0x230420c47778bde 0x1ea429880ab09ae 0x1fbc3f981b50a12)) (q (w 0x20ea3dec5750ae6 0x160c2f7858107be 0x230426b43df931a 0x2a343d485310ac2) (w 0x15cc1ef8ad3108a 0x160c2c082a30aea 0xf7e3bb82d303fa 0x15863bd86071075))) (q (q (w 0x15822f7c5131305 0x16042c183df131a 0x160c553883a8ac3 0x16042b083df0f02) (w 0x158647a8a1087bf 0x1f123bbc4391075 0x16141ef85830872 0x7c20743df93f2)) (q (w 0xbe417887508f83 0x75c1b884e68faf 0xbc451943718a82 0x1fe6015814a8fd7) (w 0x205e032824112e2 0x50c0a584570265 0x207e17b879a9037 0x208e3dc858b0fdd))))) (q (q (q (q (w 0x209e3dc85890fe9 0x23a415c2f11045 0x1ec03f485d93fa 0x21de03d88c680ff) (w 0xc9a333c07b0ccd 0x1ec45f432780f6 0xc7603d831c90ff 0x1baa008c07b0021)) (q (w 0x1ec37846eb80f6 0x222603d88dc8de3 0x22007c07b001d 0x1ec4da400980f6) (w 0x22fe03d8a509157 0x54a0acc07b02b1 0x1ec50b415380f6 0x10d603d84349183))) (q (q (w 0x241a463c07b1489 0x1ec2ac48dd80f6 0x23a603d8a008ab3 0xc8a123c07b048d) (w 0x1ec54b432380f6 0x1ee03d88b891fb 0x1e523b9c7730835 0x149c29c899b0396)) (q (w 0x241e15080129173 0x20ea488c5870f89 0x2442495c7cb0b16 0x161c42249118b12) (w 0x161c41b49319072 0x161c3bd49479082 0x244449549798f02 0x10e422489469223)))) (q (q (q (w 0x20cc2c3882c9257 0x26062c487c6928f 0x1fb24dac2991499 0x17444a049b785e2) (w 0xbc43fb49d19086 0x20f24e8c9d10b9a 0x16242c58849131a 0x27961ef89f90f9a)) (q (w 0x260c3fa850d0f79 0x1ee441185890b16 0x27e4557885b05e2 0x16aa286c9e50b9a) (w 0x1fd43f982ab0dc2 0x16243d4862d0d9e 0x1ee43b786690cc6 0x10b417884691276))) (q (q (w 0x173428689b70172 0x216c2bb857313ca 0x1734421450d93f2 0x14344e846e18ba2) (w 0x17bc41e450d87be 0x1f342c4858b1092 0x260c2e688228bdf 0x27e428685130bde)) (q (w 0x2512286c3df05e2 0x1fda289c8270b9a 0x143428945ef8dc2 0xf7e1ef89f905e2) (w 0x1ea6495850d95b6 0x29d23dec3df14bd 0x25e405c83ff036a 0x15de2bb89471262)))))) (q (q (q (q (q (w 0x25e23fbc51d0f05 0x208e16981050872 0x251c234851d0aed 0x10942c884390a2e) (w 0x1ef428683df0b26 0xf7c2c981031046 0xf7c2c987a90a1a 0xfc021841e87bf)) (q (w 0x158623485608a1b 0x1032167c105059d 0xda41aa457781ae 0x4400486a28f53) (w 0x441aa47bd801e 0xdb41da8823801e 0x44009436d86e6 0xa3a42dc00f0012))) (q (q (w 0x4c442d428f853a 0x251e17587d89257 0x21723edc2eb0fb5 0x344147485d8546) (w 0x113c4c540d18866 0x10ce2278a18851f 0x3424bcc3df1371 0x2f435a40d181ee)) (q (w 0x16142c187c49317 0x16143e549439286 0x25164a289b98b02 0x25e628888b112f1) (w 0x274639e85870e85 0x13ea405c51d1015 0xa7c51b41f383e6 0x20ac1be851110ba)))) (q (q (q (w 0xbc4413482b936a 0xdb2413c9b51056 0x238c22d436d88ee 0x3c008868688b7) (w 0x3c35e482b8012 0x25e4553891091c7 0x250a413c9b5104e 0x20da4bcc5cd13f2)) (q (w 0x25e22c1c8430b06 0x25124bcc827131a 0x209c2e6897913f2 0x2b6c48d89d0904f) (w 0xf7e413891907be 0x209e0c9818500fd 0x7c60f885590435 0x86e004801111c5))) (q (q (w 0x15661ef8ac90f69 0x238e05e80c90d81 0x1e124bcc2f10ed1 0x238a4e8c2f105e6) (w 0x18c36048e3819a 0x261e1e9898693cb 0x4a500c0c90d65 0x59c0a14a1783a6)) (q (w 0x256403f481b9036 0x50a4acc00b025e 0x16bc27841818302 0x2f400945af8af2) (w 0x7340094a338192 0x122c22f4a45837e 0x1324282853c88bf 0x60609681808a7b))))) (q (q (q (q (w 0x27020cdc19b0245 0x218c36b84f10af2 0x258e055896294a3 0x4a26cc35d09b1) (w 0x68427d4a8383b2 0xf661ec837a8343 0x1ad24c5c0c91315 0x7643514a8b8382)) (q (w 0x6dc26c41c5838a 0xf04017839489b3 0x1b8c31c884e952f 0x16e6183854f0b72) (w 0x2622427c98d0f65 0x17fc0f285070b5e 0x19ac31986dd0c6a 0x18ce058897a8b5f))) (q (q (w 0x1e224bdc54f14a1 0xa7c35a4a5185ce 0x16ac34881ec954b 0x16e20f6c5310a12) (w 0x285c15745af8b5e 0x16ba2dcc9f5052e 0x2772164c2c9060e 0x2ec51845af84fe)) (q (w 0x1a4443784028d23 0x1d7205dc0bb06ba 0x2a9c3f7486f954e 0x1f463e883fe942f) (w 0x2abe20b864b06f5 0x25561ac81a512a9 0x298210bc1fb042d 0x12ea564c5b50922)))) (q (q (q (w 0x100a56cc46707c6 0xa643a64adb86b6 0x11e023811895c7 0x38a048c091022d) (w 0x9542784ae5813e 0x2ba645087ee89e3 0x174c25a87f31472 0x1ccc29585370a62)) (q (w 0x1fc437f87e5158e 0x19fc2cd8acb0b36 0xb3c23488530db6 0x1ccc05c87f1085a) (w 0x29a432b42cf958e 0x28b457444b5937e 0x2e425a46578b36 0x223c57444b5885a))) (q (q (w 0x14ac29b84b50cc6 0xa8c0da87f30cae 0x11a437f87e50fd2 0x195c29384e0896b) (w 0x1fb43f887330a32 0x14c45168a168a57 0x12d43b7852b0fe6 0x6942cd82a30ba6)) (q (w 0x1ccc3f887ed059e 0xe3a167c2f1158e 0xf041ba8059012a 0xc044f9879c896b) (w 0x213c3d64307860e 0x7340e38a268a57 0x108229bc295055e 0xce232bc6a50872))))))) (q (q (q (q (q (q (w 0x9ee13d83e50c82 0x1d9a19cc9230ed5 0x75c48a4641820a 0xb540828768909f) (w 0x11e05b804685ab 0x1e4a491c43910e1 0xb543964ae9954e 0xb3c521830685ab)) (q (w 0xc1e2d6833307ea 0x226424689230f59 0x1cb40be842d060e 0xb3c234859b158e) (w 0x290c2d6833307ea 0xc1c14987ae860f 0x16b419983f5059e 0x15142da4307947e))) (q (q (w 0x151642f86d70eaa 0x1d9c0e981c10ced 0x6fc0e686729247 0x26820e3c923038e) (w 0x1ec2491c1b10a6a 0xd4c2774aeb914e 0x27141834aed869e 0x280605e8a00938b)) (q (w 0x1da2577c0530249 0xe42161c2c3065e 0x2ae43d94af186ea 0x248e283892295e7) (w 0xccc1648abb0f39 0xa9c521833315e6 0x1d1c4e789788593 0xb2616482f305ea)))) (q (q (q (w 0xb222ebc0490bad 0x4bc35942c9938a 0xa7c0a5814500c6 0xd341a984d4938b) (w 0xf5c1ea88749577 0x21d640c83ed07a6 0xb2616488eb060d 0x24542a0853f11c1)) (q (w 0x11c429d85aa860f 0x14ee13f807e88e3 0x15ac2b783bb07cd 0xf9e14889ec8777) (w 0xaea475c0cb1401 0xf7c15e49ed87be 0x144e4dc85129403 0x261a222c4451201))) (q (q (w 0x288c19c49018076 0x1c0e1ef87028673 0x2b8203ec58100f9 0x10f40684987836a) (w 0x7460e8863681a3 0x244a31bc29f138d 0xd4c2cc49138ba2 0x16662c0897a86a7)) (q (w 0xe12465c30d1195 0x140c4d043858076 0x175e01a85d692f7 0x248a0bfc17f04f5) (w 0xf442eb427b84ea 0x114e1f784528baf 0xa444a2898d1285 0x250e55387809247))))) (q (q (q (q (w 0x248c3d9898d0ab1 0xb242c085ad07be 0x251614a8a0a9247 0x1c424d0c12f0d45) (w 0x4bc16e80e30056 0xec01c84f29373 0x271e46c87288077 0x263e264898f0cd5)) (q (w 0x288e06280d70d79 0x1eaa53eca4314f9 0x26da570ca431246 0x2b841ef82c90666) (w 0x33423c89c495c3 0x294c17a874b031a 0xccc56382f30f0a 0x29f457082f10b5a))) (q (q (w 0xbc1aa49c59486 0xabc14a8a0494fb 0x2a140628354958f 0x11e44468af5880e) (w 0x2a16542899e911b 0x15da446c29f1119 0x4a0edc1db005e 0x23a2bbc0c501ae)) (q (w 0x52a180c301111a 0x2bd42044af781ae 0x1eac2ac82c895eb 0xccc16583388593) (w 0xce62c285448597 0x110452784bd1025 0x36c0638012897b 0x40c16882d4818f)))) (q (q (q (w 0xb561ed892e85a3 0x16b41edc33310e1 0x145c46b45458886 0xb3c2d682c88ab3) (w 0x1f02164c5ad0666 0xe3c04a80590986 0x22343a542cf872a 0xbc451f82f50dea)) (q (w 0x1f0657084491486 0x290c3e085450591 0x16401088d48593 0xd9c1ca838f012a) (w 0x7cc07c87a8812b 0xdf446f82cf097a 0x10e4286851114f2 0x1d2c180862e81f3))) (q (q (w 0xbd454e87b30f62 0x14344cb80f905e2 0x27140818a4315c2 0x10e41ed82c90872) (w 0x1a8a07cc5ad0592 0xb3e14f81f38542 0xc0622185170129 0xb521edc29f011d)) (q (w 0xb2216ac0f10856 0x21ea07cc0f9154e 0x79c49b42c98856 0x7a615d82bd03d2) (w 0xaf600580030d79 0x1eb225ec46513f5 0x1a8a286c7b306fa 0xbcc5284545853e)))))) (q (q (q (q (q (w 0x1ea62cd89d48c5f 0x114a110c22115cd 0x1262229c59f08ca 0x29c43be44998b96) (w 0x15d40ce82be8f83 0x20043898890833b 0x204e2e589248aeb 0x14f40d888b70d29)) (q (w 0x20642ba453d8a0a 0x2afc0ce85f48aeb 0x98c12e88f08beb 0x204043807f0ada) (w 0x180408b85f50bee 0x19b433885e90c72 0x15242dd89a30cea 0x3c42c584870936))) (q (q (w 0x170c03183ed0852 0xc1435987ad0b8a 0x12642e582a10606 0x1e8c3a5879d053e) (w 0x274437a87a70de6 0xcd419b82f505e2 0xccc081856505fa 0x28ea040c08f1486)) (q (w 0xafc2b5856d040e 0x17a431c8601022e 0x15242fd86750ce2 0x5421480f1090e) (w 0x1acc3d685c50b86 0x12642e58303060a 0x1e9c3ce829f0542 0xcd419b82f10b52)))) (q (q (q (w 0x159417e80810ae6 0x23c52183330206 0x21e178879c8103 0x1404281850d071d) (w 0x12f41ac83611126 0x81e3d684970872 0x3c42c5819d0bf1 0x17642a4820707da)) (q (w 0x17dc2e4867b0c92 0x288424383e10bc2 0x29a456184bb15b2 0x1b4c42f86630d0a) (w 0x1e9c07c86c90d9e 0x11a421687a30de6 0x14c442787b0833b 0x15940ce85ab0a4e))) (q (q (w 0x11a404383330206 0xa8435980150f5e 0x6764e882f1053e 0x155404684eb1411) (w 0xe842f886a900ba 0x245202ec8910ca2 0x23843d8853f14b6 0x127402e83b706b6)) (q (w 0x1724243866f0f5a 0xff42b685710a92 0x217c42b89df0c02 0x19f4344867f0d06) (w 0x167c2d487fb0976 0x6742b9857b0b3a 0x10b423486b3002a 0x1bcc3d187af0542))))) (q (q (q (q (w 0x274414f86f50f4e 0xcdc17a82f305e2 0x21c1818305066a 0xbf407c808f0102) (w 0x290c19981030aca 0xbfc171879c80bb 0x1761538a4300ba 0x1ed2040c15115ad)) (q (w 0xccc521805d1282 0xfbc1ff405d81f2 0x1494131855c810f 0x5462338ada811b) (w 0x215c0cec0b305d1 0xf842b442078c0a 0x191c1bd841684c7 0xa9e1a9865501d6))) (q (q (w 0x17aa171c91d12a5 0x15e4384427184e2 0x9dc43042e98b56 0xc0e0e5830685ff) (w 0x18c02885af042d 0x237c15086b30392 0x85e21c851d053e 0x1442d781fb1149)) (q (w 0x106c1be86c700c6 0x1bd40e58303093a 0x150a028c439053e 0x57c1208523158a) (w 0x3ec0e4806313fe 0x21f402882a10d66 0x1572028c29f042e 0x172420d822906fa)))) (q (q (q (w 0xc9c24f812d05c2 0x144143827f00fe 0x294c4e881030872 0xbc417a874b0dea) (w 0x9c454d405192f2 0x40c301863f022e 0x123c05b817702fa 0x11a40bf866f05c6)) (q (w 0x3c440987af02fa 0x17402887ad0852 0x146178879d0f4e 0x217c49782ff0a55) (w 0x1ebc0be8a9b0c7e 0x1e7402882771026 0xa64178805d0206 0x135a028ca4314a6))) (q (q (w 0x354513405d947a 0xb2c14882d082ef 0x30c33c405180a2 0xb9c3f1417d81aa) (w 0x5fe07c80510526 0x250210bc2a10cf1 0x1440bf87b50666 0x6ec130405181f2)) (q (w 0x98652189d082ff 0x9c623e847710b5 0x85610c853b0429 0x1eaa10cc5311061) (w 0xccc4db80511486 0x138213fc8d900a2 0xdb420442878a7e 0x8a412042cb8816)))))))))) (q (w 0xa603180310052 0x28fc13f829312f1 0xac013814285a3 0x1e2c17687ce804f) (w 0x79443642e38c5e 0x10c420342ff90be 0x20d402887448607 0x30581f2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(2,954862087519273109),(4,128657491853445),(7,128657491853459),(8,128657491853475),(9,1008895386771816544),(19,743181909983707269),(20,4320616288351617907693424473079941),(29,13208400238713586335751),(35,693273021504043192437245681669),(37,193132549882357630730099539972),(38,1188972292932182020),(40,5704785945),(44,756688309946753156),(46,114861087431616193937244196),(54,3791262811320206461029392480079714459777548292),(61,869292046204256390),(62,13208440770560342286377),(63,95668115996806),(64,84628054283738580041015316),(67,12544200351321898524692),(70,16040902827),(71,1523770),(72,58491711129414101500490109144608718865),(74,70126147119328881896915096),(77,93696104703966974746730515),(78,15975249677297043800083),(82,117658147291287),(93,30528771542542449430142981),(99,8265100711259184210016),(104,118211795673241),(112,1657384043479703561),(114,314467903545020866963161006102),(116,93696104703966974746763283),(119,8523427204578195865762),(122,855784545655709849),(124,1040449),(125,819742003801809042),(126,963857191877664914),(127,963870386017198226),(128,963870386419851410),(130,11342643257),(132,810717758425079833),(133,99517144924293),(135,8412530538214551486492),(164,8117409651884117090444),(167,12986944727638819987479),(168,102762421346443917250895892),(169,869290396399935622),(172,9445881489758753128582),(178,9445881514501187780822),(185,17114603736),(187,6678496062889744572460),(190,9371761230047985442942),(191,119989614136321549866778630),(192,6899798442230055862412),(196,8117346601489669456017),(203,8301904123015673815176),(205,4543794599349214674518097890771080),(206,1531271707766267929),(207,15237451980739866558499),(208,8560329690579020873893),(209,126456052408487),(220,1603338098971156525),(222,6899875012220888047756),(226,8486533697737938059366),(227,815242252061605928),(232,1044961018973954181),(237,564567156693335925661856186525),(240,1582191373794258791636246970105860),(244,421969743184182849975524089497321610543108),(245,6494042136800291741832),(246,4501460468129593729065),(248,574474000815766656490729963654),(249,1035930729505128550),(250,819750800968704162),(251,1035923583082487970),(252,1035927981128999074),(253,1035927981531652258),(256,4685950429615417294919),(257,51513264203534960211449011569676173332),(258,128108004565142),(259,1265559329751408665),(260,1044941227764777105),(266,70124080872297603135684742),(267,1144017120562020478),(268,125358553538644),(269,1053962173263577112),(271,562195986370959680856852267883732960378914),(272,68627439702931985981920765758104961059),(291,8449590665596907053196),(303,123159329734800),(304,1409089),(305,1657439569220305000),(307,140754602549415),(308,127005875314844),(312,8634085154322931490912),(317,572013784303247401),(319,11341930521),(323,1058473471150235812),(325,314466089639728553464271659033),(327,1892505),(338,4605269957576641661647759859619637851299495942),(339,17174873765241182329879011983244102324146964523722427502477316),(350,89070643503128),(353,864791196094234681),(356,106390158035981836828803097),(357,8634107669572289274004),(359,126456387633254),(360,4362403865),(362,314472436869225418940884639769),(369,12886425772),(372,114861087431614544065404964),(383,15237474506435725697046),(384,1031441425945133208),(385,120960709206212),(386,139652205051969),(389,1720444884563222575),(392,34897455101275552323140190044093742336648392548358),(393,2555776748051376657561661292544006),(398,869299743725060230),(401,9445881489758954430598),(402,108203214755541699262816303),(404,14499618272979467206722),(405,1153061704621629599),(407,864791196093325353),(408,99517144965253),(412,8377209640306520406750568399700023),(421,89070240825411),(424,15906668716),(425,250093812170447533423001124868),(426,887298196832829572),(427,109412279795844),(431,25390246427773483714920452),(439,943348697831724533325943808089),(440,1044961021390069893),(442,1026937276964839556),(444,21878194247),(447,15436792007),(449,1144042962843959422),(450,314468810017993117254992379920),(451,89464237146016167670128678),(465,38387896242223311598559273),(466,923326993851793540),(469,972865490979594373),(470,3456776132010745006495470643389205384689483780),(471,986377388634980484),(472,1058434982672908420),(474,128657491853447),(477,111233572112016556949897232),(478,12544182333624451440660),(480,70126110225840184721735812),(487,15369314457),(492,30830228135087779023470596),(493,1335354),(494,127007888580761),(495,974901),(499,12147785782),(500,11363649243207575085076),(501,1004400035360940166),(505,15101075625),(520,1482797),(523,103367511405016791560798230),(524,120960709206164),(537,15504023705),(538,1148524019731210374),(546,14295441541),(549,1013416029299327112),(552,12544213862120780636180),(553,1932095923296051226),(557,549711573031194237276901245062),(559,106390158035981287140532256),(561,106390158035981287140098077),(568,1711434935388774477),(576,123160135106716),(578,129207650459860),(580,2150175607069896720337866078683142),(592,1008928926708973726),(593,1144037465621479582),(598,534854781217969167059611959432),(602,4706083593994918269281531493286020),(604,8032705742153564118512365650313222),(610,6678293368464141115433),(620,107598235323386772274356229),(630,17114341545),(632,886400735498763035597200678959),(645,7969817686545936883848),(649,1157551560286199872),(655,534854781218009700555769921681),(660,1603340298196131876),(663,13134563722822712401961),(665,7971868418978875625020946746196004),(667,99517144924204),(670,31133566349607561010159654),(674,1035930728431386726),(675,31133566412661804620914708),(677,61146678563865986124268795509522808838),(678,1153061707843117231),(682,13503584176538450182190),(683,1148547113166889158),(684,1876181),(685,139654017663206),(686,131407344877742),(687,139654017663150),(688,36876222431862009693937684),(689,4685909894469522219057),(691,693275741660924309344107044884),(698,529870376669163829950157144080),(699,8265100700813488201824),(703,1945622117152997458),(705,1144037465016688736),(716,15237582619218283315238),(722,14093884494345342271579),(727,6899870508621260685452),(728,11363649242107258019859),(731,115457101795695840645857311),(732,8264956591673061408796),(733,103367511432038939215175702),(735,1715941285204647998),(746,114860497135799237289353236),(747,237708971094752496350132379657),(748,14499438098204019703812),(749,14647012050793696116740),(750,292187098716354298092433571910),(751,14610172612439680614406),(752,15089787958356128956422),(753,2393564522011669832017055712936006),(754,3481897),(755,3514709),(756,3547417),(757,23575750763100529028571140),(758,1193500085842386948),(759,141295700672576),(761,3219725),(762,312072347167445620126229055127102645025457357493280774),(763,14462598659850004201478),(765,12617996332616766644249),(766,14093884494345342271571),(767,3481959),(768,3481969),(771,15503917225),(772,17281748935912820717339926705188552712),(773,125908511170713),(774,15101239489),(775,3350811),(776,3514711),(779,257508455088404769125328781332),(780,3547433),(781,3219755),(782,3547437),(783,1582186420220897410657437207363590),(786,96768365985945),(787,3449141),(790,3547445),(793,12544200349672429494291),(795,628940037776913478527738871934),(796,3547447),(797,3383639),(798,89070240825351),(800,774702702617002024),(801,106115020169342),(802,1607852145100210258),(803,3252551),(806,4685909891720541577241),(809,13577375654783514107984),(810,14610298737421724516418),(811,67102688628930720983711830),(812,15053020595190753755202),(813,732891636823294734149783724068),(816,2793753),(817,3449173),(819,1013416030708703366),(821,11437445230550160171049),(823,240188780772717486579109855257),(825,774708206148550700),(827,756693807639068712),(828,1144003375592931454),(834,3514721),(835,1026909785281298532),(838,3416421),(839,3449189),(840,11363649259700450926597),(843,107900983327660189825122374),(845,3449191),(846,729668911339962396),(847,572013784303632422),(849,1035916984536039526),(850,963859390498111574),(851,1008923978503487577),(857,810737003167514676),(858,864780198695960640),(860,1860053724232958034),(861,819744202422255670),(862,729666712316706840),(863,141303285129407),(864,954852191243370580),(865,70125962651879894840049796),(866,8117526761967103033476),(867,120409073696900),(869,36876222431866958167867472),(870,8412471988114417819676),(875,3383679),(876,527417468764034219185229938824),(880,141300197212256),(885,58337570662409229239976070),(888,58337570675921678262050950),(893,13208400242012121243686),(894,127558717644869),(897,25691703047370651400871958),(899,871613163358842744930745098265),(900,13134568224772870971428),(902,869299193298362528),(904,6494033130150792765585),(908,117659959255191),(922,415961757322706005379592093700),(924,84630747620963331917135892),(938,11437553315291949621286),(940,864790645130166336),(950,105563585773627),(953,65289927250954462520598674),(955,126458400653398),(966,51509978354137316664319499288317132804),(967,126459205959766),(978,1022615853110410780826313089049),(980,210015244697679),(990,1053968771273293926),(992,1008905832870182952),(1000,102765373127239085037625426),(1001,1523765),(1002,1720444884563640414),(1003,12886179893),(1005,117660227125301),(1011,628927946120316308841265012761),(1013,12886310965),(1019,139653614125096),(1020,8117310574342186303621),(1023,15973802150),(1025,123157450096736),(1027,815244451487350805),(1029,17181630633),(1031,17181761751),(1035,61963942288379895728021637),(1037,57733070796056225020788876),(1039,139649520484405),(1041,8634058123378244501636),(1043,869290396399902854),(1045,1053967671761666148),(1061,314473646200945482228935876656),(1062,13208337187768711438383),(1064,71333670855769177309012108),(1065,1878031834496139284),(1066,2150158270771006118228631549427716),(1067,3416405),(1068,3481957),(1070,12886425653),(1071,3383607),(1073,3383655),(1074,2941285),(1075,17181614233),(1076,3416445),(1077,8707732492637753811089),(1078,11437445227251558039574),(1079,92919202234396),(1081,3449175),(1082,7895778487776479715407),(1083,869299743993495686),(1084,130307161989264),(1086,100065961246871),(1087,105015240040582),(1088,3137893),(1089,314473646569911892749279019088),(1090,38387896264763852340985897),(1091,202868083490908),(1092,869292046472691846),(1093,17181761765),(1095,1891581668994244693),(1096,2150158270771006118235229424582662),(1097,36876296250372299023884336),(1098,17181630677),(1099,10957897435329520254998),(1100,2576168112700238546999185020272672),(1101,2576168112700718175857000131002448),(1102,17181769881),(1103,959366236701114504),(1104,17181745367),(1105,954858789118541908),(1107,1876184),(1108,92918933798936),(1109,9445602261084298018950),(1110,1876121),(1111,12544177830023884120084),(1112,1900697),(1113,1769641),(1114,1384601),(1116,8523427209525125292128),(1117,2576128492272046993798200480104454),(1118,12544222867120810532889),(1119,1148524019462701190),(1120,9408708772936878891142),(1121,869295345141858454),(1122,869295345141883030),(1123,77378373722802569438535814),(1124,257522056795314166893839196185),(1125,4686022464666782261289),(1126,70125667260751747770007684),(1127,1153061708312879287),(1128,15973802199),(1129,36876222409328066692415508),(1131,1900757),(1132,1745065),(1133,1612358492500041766),(1134,9445602264932320256134),(1135,127008090284182),(1137,729669461565677652),(1138,959353042561581192),(1139,99516809453721),(1140,7121298993149788790918),(1141,729669461565677620),(1142,17181253785),(1143,63477776684808270905388333564842147927),(1145,11437553315291949621270),(1146,187474920702044),(1147,12081004603),(1148,725165861937872960),(1149,1603338098971156521),(1150,1067479020399337635),(1151,1076457628526428294),(1152,459406197741830160),(1153,819754099502686233),(1154,15503909014),(1155,1008909131740905568),(1156,127558718095493),(1157,1603340847884836900),(1158,119859250946199),(1159,540417582215828345356596821566431277760518),(1160,126458199982199),(1161,15101075609),(1162,15839568036),(1163,17181745377),(1164,2097305),(1165,2097367),(1167,250093207596888775321025060889),(1168,267426182051991750787713015844),(1169,8523522113),(1170,2097377),(1171,17181761752),(1172,1612358492500041798),(1173,70730425507637967457575008),(1174,125907236102308),(1175,11437373172956122243097),(1176,1035953272983052388),(1177,15101255873),(1178,14899929238),(1179,1582191373794443236556237485244420),(1180,12544339963460102823956),(1181,12544222867670566584340),(1182,108864805871769),(1183,122060220317833),(1184,139650862661685),(1185,126458266435624),(1186,1035927430097584156),(1187,116560715481141),(1188,1720444884563509310),(1189,71284232806784039183714656296160665620),(1190,837765198806908986),(1191,7969961814378463568008),(1192,1044956624082018502),(1194,1044961014946766885),(1195,1153045212618399889),(1196,463042169349179571497212215443),(1197,65139919988403118505392991128179048454),(1198,1067476271821963476),(1199,195719982784548),(1200,311984466277949303550063656966),(1201,972865490710093845),(1202,886403455877005073690317479977),(1203,7969714099905545527432),(1204,1144019321196298385),(1205,8707908163811694452905),(1206,12483526709),(1207,1153061708246114494),(1208,995408229403304106),(1209,124829560836994051875856485),(1210,57733107761610763644657804),(1211,139653614125156),(1213,4685959440113609343012),(1214,732891937394475107832152924165),(1215,693275741697817789794676277265),(1216,1008906380075917408),(1217,1900759),(1218,13208332683067693391913),(1219,32644797613767974376046633),(1220,1720444884832018494),(1221,7084279393766033498176),(1222,1892567),(1223,2474746156628341608175289491709993),(1224,2097381),(1225,1482810),(1226,1144042963783704774),(1227,1876183),(1228,4685936897923196837929),(1229,129757876101284),(1230,38386973832960382882734105),(1231,66498890031610684440100996),(1232,69520134439794206617665638),(1233,19608019702233996458672799008914849812),(1234,140202028310681),(1235,8634071639123922493494),(1236,38386973832960382815510553),(1237,13134568225872584024105),(1238,2924855),(1239,8377209640306520406768162532155474),(1240,10330573028832560971783),(1241,841868748213791599531883995161),(1242,1573047),(1243,116561118134325),(1244,288591186260611489379531695316354353766545),(1245,6004182572265814688314935103266852),(1246,13577375654233758277680),(1247,12544222869320035377172),(1248,1720444884832018526),(1249,106114684551231),(1251,117108189233176),(1252,9371765743541136334873),(1253,99517413359749),(1254,99517413433477),(1255,815243902067245096),(1256,12081004609),(1257,564532698138107373520033136656),(1259,14093884496544901898271),(1260,1720480069539807335),(1261,123157449801782),(1262,6899875013320668119180),(1263,15385070996816963215380),(1264,8264956587270854148140),(1265,815240603533221912),(1266,64079451742694310860136532),(1267,13134568226422339739683),(1268,118479416146543790589607942),(1269,202317388120143),(1270,11437260579666835972134),(1271,1585320401323098191),(1272,208915397312589),(1273,1499194),(1274,8264956585624875040796),(1275,14093884496544902504510),(1276,1499189),(1278,12886376507),(1280,11437260579666835972118),(1281,123155772080181),(1282,815240603533221972),(1283,2941239),(1285,8486317514509389709340),(1286,1040454672580345942),(1287,36876222431862008754413588),(1288,12544222866021097349140),(1289,1042400220956592903248971210820),(1290,128105185067060),(1291,105564458369088),(1292,15504023768),(1293,17114661057),(1294,116554944135252),(1295,12544222867670566469652),(1296,1585320400852819985),(1297,7859042644861767557144),(1298,100067705274396),(1299,815246101426765868),(1300,1035934024013185110),(1301,125906229297196),(1302,628927946120347834038656606233),(1303,15369773249),(1304,11363649243757330726917),(1305,8264871014483444801632),(1306,15436816583),(1307,8560329690579020873890),(1308,14093884496544365551703),(1312,2892057),(1313,1482817),(1314,8264956589474239889504),(1315,12147785786),(1316,93998336402091954315771942),(1317,3991994022093162792976291258330381132134219782),(1318,12886425783),(1319,122060220833990),(1322,125906229469332),(1323,125908578640020),(1324,14295793812),(1325,8671001134076987064454),(1326,99517144998021),(1327,2097365),(1328,314470320990737138909272211462),(1329,8707908163813372436644),(1330,100067706118198),(1331,869297544165146778),(1332,12544200349672429264915),(1333,292182262422707962826025648148),(1334,118761551274117),(1335,1482781),(1336,1008905833675989088),(1337,15975411823378518294550),(1338,1535758262815981588),(1339,1603338648727093284),(1340,17181761749),(1341,17181761705),(1342,887299847174111366),(1343,2097321),(1344,103370499912668569821437974),(1345,69219268129524795267235936),(1346,8117540287061851127942),(1347,564558693068900454946734325801),(1348,103367511432038939215175750),(1349,58035117842070338286944320),(1350,126459139391593),(1351,819742003801809045),(1352,7969961822626277163157),(1353,7969952812676565639318),(1354,17114529985),(1355,70126110225840184721973384),(1356,990910679572979869),(1358,810740296265924657),(1359,15369699497),(1360,124830962640911667932102697),(1361,1044931881914916901),(1362,864793942591307840),(1363,1761449),(1364,14765695124),(1365,1031421083302305958),(1366,17114603733),(1367,970648358311206203257147531286),(1368,123157382692929),(1369,17114603673),(1370,4685936921015356940329),(1371,124825944703176459411832854),(1372,126456722931765),(1373,1603340847951945795),(1374,139654017663153),(1376,11437427216151650689062),(1379,99516809453652),(1380,4259615216634865357015042473605359731594100742),(1381,302090014161813569120965525529),(1382,67708000341201092217249962),(1383,13171547292858082541623),(1384,1603336998385688581),(1385,8486529193584326156325),(1386,8412670144302153113621),(1390,11437445230550093045801),(1391,732891939054745133107468615688),(1393,102814806622236),(1394,7822230218758794944644),(1396,94569342091308),(1397,118759336214580),(1398,13208400242012188368963),(1399,7969754636150751002769),(1400,564565947730748943468252430468),(1401,126456723570790),(1402,8117540287060576018566),(1403,8117526747124300087429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461438,get4 s2461438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25aa183c0b30acd 0x89453343278a32 0x1bc4122433582a6 0x18c36243378452) (w 0x167429685aa86c3 0xb8e14982e286db 0x1d4447381d31515 0xa5c14987cf05de)) (q (w 0x9bc44842e385c6 0x17d4508426f84f2 0x19b42fb863910ae 0xc3c186817b0cea) (w 0xb54078866f0bf6 0x16142cd848d07da 0x58440d437b88d2 0x81e103830682c3))) (q (q (w 0x26aa164c6810591 0xf7c26485050d2e 0xede539857e8743 0x1b4c05985e70805) (w 0xeda1ffc4730b56 0x83a1dbc4c903ca 0x78c27a440384f2 0xd5420341e38aa2)) (q (w 0xed40088009001e 0x106e4d682be876b 0x119e38082f10de9 0xda61b483631045) (w 0x21da07fc09f01fd 0x125e1a483430326 0x17aa24cc0f3083d 0x95410180190106)))) (q (q (q (w 0xaac08a81130102 0x18b42f4892f057e 0xf7c32f866910be 0x2aba00cc0f10172) (w 0x4bc35a408381d6 0xa7c0a5814500c6 0x21743f5829f1316 0x104c07583d8822b)) (q (w 0x172c43343d9882a 0xbe414987b28937 0x51a24ec2ef0fc2 0x17342e244bb866a) (w 0x135e0318af6897b 0x64423c829f03e6 0x2ae43cc87630fc2 0x13ae17b82f905d6))) (q (q (w 0xa5450589cb0d45 0x70435144f5852e 0x2514157450d83a6 0xabc06786a28a4b) (w 0x14b602786a28a57 0x14ee42480f90fe9 0x174442489230fe9 0xbec3cc45658b96)) (q (w 0x15fe06d86a28acf 0x5e423586630591 0xb2641d88411366 0x1f82235c5cd1091) (w 0xa5429545a985de 0xa5435145f1838a 0x88c11745f594ba 0xca4229805b0252))))) (q (q (q (q (w 0x22ec2f9861b0bb2 0xd6c2a983e512b6 0x279c53b88930ae2 0x1e04546852f15a2) (w 0x187434786010bea 0x1b3c36886d30dae 0x1e642d586c90daa 0x69428684690b36)) (q (w 0xa5c42085311092 0x1d8c2b285cd0a4a 0x1f2c412880d0e3e 0xd141a0826d0522) (w 0x114a02dc4d11066 0x22ec2ec8329024e 0x154c1f283e312b6 0x279c44989bd0ae2))) (q (q (w 0x203438f850915a2 0x1b2436b86d3104a 0x1b4430086cf0d1e 0x14c4239859b0b56) (w 0x1e041428566824f 0x17344208849024e 0x9b414887cb0aca 0x20cc1a2834100b6)) (q (w 0x149414b81c480b7 0x16c24e8129908a 0x71606d82ae80b7 0x36c1578a7d14b1) (w 0xa5414b87210d46 0x212202dc05b0447 0x2a54424422f891a 0x9d414887cb024e)))) (q (q (q (w 0x1d8c0ca8841089e 0x88c41987810316 0x117c1a9445380b6 0x11c534870906b6) (w 0x198c3478a130d0a 0x1b5436786d30bd2 0x11a4216859b0b56 0x5c4412871f08d6)) (q (w 0xa443e582cd00b6 0x2122023c2231066 0x26743bb445f8b86 0x117c14987e10b26) (w 0xd0c04b828d04ba 0x16c5468535008e 0xb340d8822b09a2 0xa443e584530e86))) (q (q (w 0x198418340478f02 0x25e252883b1366 0x114429783851091 0x1a342e38417077a) (w 0x1814243863b10ae 0x44c4d180490c06 0x9b412e8a8d0c12 0x2444078842907da)) (q (w 0x15944998a290686 0x64412587630166 0xb3402388410cce 0x1c840d884530e86) (w 0x16c0b882910f96 0x1e04111883309a2 0x10a42168a28808f 0x13d414985a88363)))))) (q (q (q (q (q (w 0x14aa023c0470f32 0x92e14b82950a1a 0x2fc08d81eb0d45 0x1a8a05fc2af019e) (w 0x46e0e681bf052e 0x1c844138283017e 0x66205fc04700b6 0x1ce03c80730aca)) (q (w 0x251208dc11b008d 0x20cc02d8073026a 0x46c15780bf0446 0x2a9c16440738686) (w 0x199c3b185cd1092 0x1c841a1807302a6 0x11c111883300b6 0xb22039c0bf0e86))) (q (q (w 0x1d8c21a88491016 0xcfc03d88dd030e 0x11c05f874300e6 0x88c419805b0e42) (w 0x11c4c88844808f 0x21244cb82c880b7 0x88c419805b0b9a 0x129402388450252)) (q (w 0x21042b2891680b7 0x88c419884500b6 0xa5c2f8405b808e 0x211402d874300e7) (w 0x1cc4224047808e 0xa5422286a280b7 0xa5419886a280e7 0x1c404984ac817f)))) (q (q (q (w 0x11341a4825b051a 0x46e0ca85d11266 0x14b2094c9190e85 0x113c0658125052a) (w 0x212441981270ec6 0xcf42e6807304ea 0x1e0408d88410252 0xa5c1258799017e)) (q (w 0x16c02382910f96 0xc6c424405b8e86 0x1ce2d0859b0fc2 0x143414a857f055d) (w 0x8bc2fd40bf852e 0x197c3c0863b09da 0x20ec04b89b3059a 0x246c42082910f96))) (q (q (w 0x255c43b85a8812f 0x11c02d8721012e 0x25e05f883309ea 0x226451084631591) (w 0x5e433f86db06b6 0x212442089df141e 0x173428985d10a62 0x6c40398473012e)) (q (w 0x13d405f88330166 0xccc148880d0e3e 0x1ce02d804705fa 0x1e6414982ed0fc1) (w 0x28bc422407380e6 0x145c271409780e6 0xa5414b86a3005a 0x2ce0398845055e))))) (q (q (q (q (w 0x244450d82d51091 0xb344cb85171076 0x210405981cf0f02 0xbf414887cb012e) (w 0x16c0398845008e 0x16e0828780808f 0x2a52039c5cd1235 0x8404c40978886)) (q (w 0x167c23085aa8167 0x11c17387f4817f 0x912023c2930fc2 0x54c19a82250272) (w 0x49e03181f28237 0x2682094c31b0685 0x5e614f814509ae 0x1a8c3de8063066d))) (q (q (w 0x1c84150847d08ee 0x3142a24195853e 0x12743b1419981ae 0xb4c02d41b18332) (w 0x16e3a180470f66 0x1f8402382eb0f65 0x250c41d41b18362 0x14c45658a2d15a6)) (q (w 0x1ecc424859b108a 0x198c45e41bf808e 0x265c0df41cd911e 0x73441d805b03d7) (w 0x1443fa85cd1092 0x1ecc0d888330e86 0x3242a241f3808e 0xbe43f08763017a)))) (q (q (q (w 0x88e02387b305d6 0x8be48c81f383e6 0x6442488c10f95 0x209439088bd039a) (w 0x1e6402887f5085a 0x11c3d9883305ee 0xd141448876839b 0x4dc19a424b8692)) (q (w 0xac4ba834684bb 0x4b409e80e31112 0x286002825d0142 0x18c09ec2a101c5) (w 0x1f843cc80a10976 0x1ecc39082eb05ee 0x1fd4023800503e6 0x20cc117874300a2))) (q (q (w 0x10ec4a740058362 0x22440bf85288363 0x14c42ea41f38bbe 0x7242d7422f88d2) (w 0xa360238af28507 0x21dc09688890681 0x1e640c58189028a 0xbac17b87630fc2)) (q (w 0x11c3d9872105f2 0x76a0c4c28d000a 0x1a8c12081d70392 0xcfc0a98149044a) (w 0x11c390817906c2 0x75c4ee4179853e 0x52c351833f02a6 0x52614f87210292))))))) (q (q (q (q (q (q (w 0x6fa093c29f024d 0x5e441981270292 0xbdc3b187e10f32 0xa342e682f905d6) (w 0x1d0c00280470f66 0xd0a0a4c18900b6 0x5740c7888910ee 0x1e6409384bb0296)) (q (w 0xbac17b87630fc2 0x1ecc3908ab905f2 0x160a48005008e 0x1e64125813b0669) (w 0xbac17b87630fc2 0x1ecc3908ab905f2 0x24e20a4c005008e 0x1a4c174415d8bce))) (q (q (w 0x9e42b841798da6 0x75c272418987ca 0x20ea0dfc6c7005a 0x20cc2e681cd03d6) (w 0xbe43b18149032a 0xbac3f082f70f32 0x1414680470f66 0x150c0e6878e8293)) (q (w 0x1d8c25283f5090a 0xf2c02387b305f2 0x29620e6c0050292 0x1bc41208a7d0332) (w 0x11dc15087bd0a46 0x5241e581cd1066 0x1f843cc829f024e 0xbe417582f70ec6)))) (q (q (q (w 0xa3402387b30e42 0x26403f4149800a 0x11fc11280210786 0x12940ca82450492) (w 0x1c844448127000a 0x90401086d8832b 0x22241e587bd0452 0x6544ae87210532)) (q (w 0x60414f812f0d46 0x49c0a18457094a 0xbac3f082f70f32 0x1417c87630316) (w 0x11c3d98ab90446 0x5260a48743000b 0x3dc0d888c5104d 0x1402d40f780ae))) (q (q (w 0x172c29d40058292 0x16e00288410ba2 0x2860a580a10975 0x90443b8021032d) (w 0xb3c11486f1068e 0x28423d84750f7a 0x1f843cc8191024e 0xbac17b8ab90ec6)) (q (w 0x1ecc39084eb05f2 0x16c0028841008e 0x1ecc1998ab880b7 0x244c02d4047808e) (w 0x1442080470fea 0x1bc14c894c800b 0x11e37c807700ea 0x107a02dc00307cd))))) (q (q (q (q (w 0x286021803f085e 0x11c02d82eb0de9 0x16e28b871c808f 0x242093c0b51461) (w 0x1194043409182f6 0x113c02882bc810f 0xd9426f41498d82 0x23ec52386f4832b)) (q (w 0x1a8431c80030eaa 0x79446d86990d1a 0x113c1e04197808e 0xb3437a86e7113e) (w 0x65438e8197058a 0x11c01e8003007e 0x10427e80050e4a 0x1dc1d4855f0086))) (q (q (w 0xb340cb805a8083 0x1f5202dc725008e 0x1c5434d848d0dba 0x113c38e842111b6) (w 0x112c00984a30a2e 0x153c0f2805b0dce 0x34001803f0016 0x161403a8043007a)) (q (w 0x1c8202dc0470e4a 0xe9c020805b0a22 0x16e18d85c28083 0x1644288855d02c9) (w 0x1cc2e683a700ee 0x2a52039c3a90082 0x10602080730892 0xcb2039c44f1529)))) (q (q (q (w 0xac403b85c90526 0x1d425080f90cf2 0x3400580030d6a 0xf0c2034165808e) (w 0x228c1b184430722 0x1bc021803d00a2 0x119a0cac07700ea 0x157420f83a702ca)) (q (w 0xf401f86c30a22 0xea403b806f0086 0x1ad40ca86e7089e 0x2acc006800b0006) (w 0x3e433c81950dce 0xc00580410d6a 0x2acc3734041801a 0x1b0407c80510cf2))) (q (q (w 0x596006800b0006 0x6560b283f30e01 0x1ad407c8aad0cf1 0xc00581950c1a) (w 0x65602086ef001a 0xc28e84390d85 0x6660378043007a 0x6c602086ef032a)) (q (w 0x41450d837b0e49 0x110c22786c1057a 0x6c438a851d0d86 0xf4382870b0066) (w 0x1bbc023806f0086 0x2c0ca80130082 0x5220cac00d0006 0xc00586c30886)))))) (q (q (q (q (q (w 0x1bc021803d001a 0x111c472819a8293 0x1d4037803d007e 0xb4445a86e68337) (w 0x10437781950d6a 0x10600680030016 0x10c01e844f0721 0x1b9c02083c50792)) (q (w 0x3942e08678832b 0x157438e80f103ca 0x1c5425086ef000a 0x163428e85110a2e) (w 0xe441c984250872 0xc0058013032a 0x1d4021803d001a 0xea41d3804700ee))) (q (q (w 0x39602083c50792 0x10c01e84490721 0x39402083c50792 0x39644580048083) (w 0xdfa0cac4e903f1 0x13a42ad41b189d2 0x76e27b8004839b 0x120f5c4fb0009)) (q (w 0x13f400241f989f2 0xa3627f80048447 0x15720fdc4e903f5 0x13a40fb42bd89d2) (w 0x68e27481a283ef 0x12164c50f0009 0x145400242cf8a22 0xc1e1be800485d3)))) (q (q (q (w 0x12196c8df0009 0x203c0024331920a 0xdfe2ab800486fb 0x121c2c9bb0009) (w 0x283400243bd9336 0xf2651b80048783 0x1220bc9af0009 0x29ec00244219432)) (q (w 0x114653c8004888b 0x12077c0ef0009 0x26540024453931a 0x118e2748a3488bf) (w 0x12134c2690009 0x13a454644678a9a 0x1276303800488d7 0x12256c7ff0009))) (q (q (w 0x234400243dd87ba 0x7c60f8800489bf 0x12219c4330009 0x13a449844eb9172) (w 0x6860d0800489eb 0x1227bc9270009 0xa3c00243398672 0x236274808c800b)) (q (w 0x1ad407c81730cf1 0x5ce001800d0016 0xa4c359428f952a 0xb340cb44e9811e) (w 0xfc01e844b0d7a 0x11c006800b0006 0x13e65178172832f 0x65c16784510969))))) (q (q (q (q (w 0xa3c33c84f90d0e 0x2c33b80410086 0xf42258003001a 0xfe0b985d1007e) (w 0x126c33c417387e6 0xb4407c81650d7a 0xfc0fe81730d6a 0x112400680030016)) (q (w 0xf412f8390807f 0xfc020806f0086 0x291c2d083b682cb 0xb3416780470006) (w 0x1acc1f680f10b16 0xfc0098047123e 0x16440058003001a 0x1d445186770d0e))) (q (q (w 0xc005806f00ee 0x5920b9c991001a 0xc02083750872 0x2c0b986a51142) (w 0xdd20b9c003001a 0x113c44e81650a2e 0x5cc35e80410006 0x596006800b0006)) (q (w 0x97c0b9c51715e1 0x14435e844f0292 0xf400680030016 0x228c01f80410086) (w 0x65e037807700ea 0xf400181730d85 0xfc037825f0086 0xb341bd41738082)))) (q (q (q (w 0x10e422786a50d7a 0x1ad42e6867902e6 0x1c143858033032e 0x2c01f8013008e) (w 0x1d4451800d0006 0x19dc0b2806f00ee 0x596001800d0016 0x59401f89a50335)) (q (w 0x34001800b0cf2 0xb3c4c384e882e7 0x52413b853105ce 0x19dc33c85cd0d6a) (w 0xc04343803f008e 0x2c021816502e6 0x59452f8003001a 0x1a1c2ff88da8293))) (q (q (w 0x1b0c3ea85170dbe 0x10c01e81e50a9e 0x11c2c5867700de 0x284352848d0886) (w 0x52401f801302ca 0x286006800b0006 0x110c05082cf0d85 0x10c01e800302ca)) (q (w 0x1af2050c03f00de 0x2c35a88b105a2 0x2840fe800d0006 0x1a941bd88a28293) (w 0xcc082819911b2 0x1d403787050e16 0xfc009804700ee 0x52435e8a1b0cf2)))))))) (q (q (q (q (q (q (q (w 0x3400580030142 0xf422783968007 0xfc037825f0086 0x28428e80030082) (w 0x152424385bc8007 0x39c14686a50846 0x23cc335892f03ba 0xd5c42f86d70eaa)) (q (w 0x107a005c5a70612 0xbb4339400d8ee6 0x173c06f819102b2 0x2bd2019c0030cf2) (w 0xca01ec4790882 0x372019c679155a 0xc52380e3007a 0x2ab436040338066))) (q (q (w 0xcc35a86bd00a2 0x102c50284830cf2 0xe941aa83af133e 0x1b0407c82f10d66) (w 0x110c001810300a2 0x117a019c0510d82 0x275c25b403d8b1a 0xa7c3db403f8922)) (q (w 0x222416f88168083 0x10e001812d0276 0xa2023c2c909c5 0xbc01183511112) (w 0x8e00180d706e6 0x21da014c00300fd 0xc1f5406f8006 0x1de00188fe80eb)))) (q (q (q (w 0xc7203fc00310fd 0xc37540a18006 0x52600183a481bb 0x1b1a0b2c0030de1) (w 0xc1d841738006 0x66600188cc832f 0xd520cdc003075d 0xc444428f8006)) (q (w 0xb7e00188aa85a3 0x56218ec003117d 0xc52d41598006 0x54e001815286a3) (w 0x231a1aac0030869 0xc47443738006 0xc8e001832286eb 0x7c203dc00300f5))) (q (q (w 0xc41341f18006 0xe96001845a8723 0x8521d7c0031509 0xc24b42158006) (w 0xfae0018a7c8763 0xd821b4c00306d1 0xc19a43618006 0xcde0018336866b)) (q (w 0x46a1f9c0030975 0xc125411b8006 0x976001825c8497 0x3da0dfc003037d) (w 0x61416840038006 0x178207bc24b0762 0x193c1928adf0092 0x18a41bc88630bca))))) (q (q (q (q (w 0x185c07880ed0c46 0x2e438182ab0a8e 0x79426482c507be 0x93c042804a830b) (w 0x2b740ab865b15be 0x79416283df057e 0x21614a89f48097 0x2b3c3844325855e)) (q (w 0xa440d287c10f8e 0xf7c32243b1855e 0x10d415484da886b 0x2ac3af83b10f5e) (w 0x14c41fe840108e6 0x10e44b984528803 0x11062848184886b 0x241a225c44f09ed))) (q (q (w 0x3d403d4451853e 0x270c15d40f58676 0x57c1a342bb83ba 0x71207dc0fb02d2) (w 0x57e14b8013148a 0x12620e2c42f0659 0xb3c2c8432d860e 0x125e0d8830088b7)) (q (w 0x265c0d888b30601 0x126622181030842 0x110c24dc2cf0b29 0x200c06389ca896b) (w 0x290c3f840c7852a 0xa540af44b7952a 0x31c3ca415f8efa 0x12dc421815f04f6)))) (q (q (q (w 0x110c25a8499107e 0x14427687f0818f 0x57e3be80c7105e 0x126623988f50339) (w 0xfb40ce86b90cbd 0x29c43af8aa7106e 0x166c26480c7105e 0x1df40af88430b02)) (q (w 0x29540e8880282bf 0x1df40af883f0a32 0x11c1ac83fe82bf 0x29c43af81cf09d6) (w 0x17bc2cd849d084a 0x1443be815f088a 0x20da0cec0c7105e 0x14c40e8c4530932))) (q (q (w 0x17bc2cd819d107e 0x29c43af815f088a 0x31c41780510efa 0x31c0e8882e82bf) (w 0x2dc0578352833b 0x179c23288af0802 0x1b3c34985ab08e2 0x1c5c40e8a1314ee)) (q (w 0xfb4298815f0a12 0xa9a057c0c7105e 0x2141d840b78996 0x1b3c2d58465016e) (w 0x160c38b8805103a 0xd6c1ae83ed0b9a 0x20dc08186a7015e 0x69422d85ef08a6)))))) (q (q (q (q (q (w 0x14c40ce875f064a 0x31c41780510fe2 0xf6424980b6810b 0x21434789e70e12) (w 0x142438b8805103a 0xfb42e6858302be 0x1a9c057835b06ba 0x17bc22988370206)) (q (w 0x67419281a508b6 0x20bc02887f10a62 0x2240884085818e 0x15c41858a610bae) (w 0x1c5c137812b0ad6 0x207440286590c1e 0x12540aa89488113 0x2154075809d0112))) (q (q (w 0x279c294846507f6 0x1a3430086dd02f2 0x19c443986110bd2 0xd6c04286750cda) (w 0x1a9c1f680af06ba 0x173422988370b06 0xc940d2845b0bde 0x1c5c402881d033a)) (q (w 0x14c40af85090206 0x31c41780510fe2 0x2262d08992810b 0x1d42e24085810a) (w 0x9b429e87950502 0xd0c1a282cd03ca 0x246c41b409d93b6 0x2604166898f07da)))) (q (q (q (w 0x27417e83210f8e 0x1b84044815f010a 0x20bc02887f11086 0x21413d809d818e) (w 0x4d42dc40af82be 0x2ad43e340b7852a 0x2dc3af84730522 0x21404e80af0f2a)) (q (w 0x216063882f02be 0xa443e382cd0989 0x2be4cb8836813b 0x2a0a04ec09d02bd) (w 0x286a05bc325052e 0x27442180eb8a2e 0x31c41780510fe2 0x2da04ec085107e))) (q (q (w 0x2de042883f052a 0x278429c8499015d 0x27407285ef0b36 0x2dc042883f00a2) (w 0xf22057c0c7105e 0x2bc02382910702 0x10840af81fd052a 0x21441f809d0592)) (q (w 0x27645a873e810b 0xabc14a83eb0815 0x2be14b80d3088e 0x200c0e984110f29) (w 0xabc0678802816f 0x216042873f016e 0xb44119812d07e5 0x15dc4dc40b782ca))))) (q (q (q (q (w 0x52c1f989f51466 0x1bc030829f031e 0xac0b940c78ebe 0x15dc16c8711159a) (w 0x31c3af829f00de 0x12b455086c881a7 0x7d43d782c50b56 0x1afc0e481d30efa)) (q (w 0x214400987110a4e 0x34c0a1895905ba 0xa7c03080c708ba 0x1f1c18c831705fa) (w 0x1d7c037818f062a 0x31e18d88430b36 0xe62069c2f70f29 0x7c2088c3c70786))) (q (q (w 0x2bba095c2e900ae 0x1242ef41558326 0x1eba0afc90f041e 0x34e069819d810a) (w 0x67204ec27f0139 0xa0c00941d185d6 0x54c19a812f0272 0xd020f8c0d3053e)) (q (w 0x1f740f88349018e 0x1fc4142813503a2 0x27650180d3013a 0x6720f8c3071521) (w 0x694312409d813a 0x9ee0e5862484df 0x1f1c14c81d10fb9 0x1df404287af058a)))) (q (q (q (w 0xcdc4954283813a 0xd0a153c0d30286 0x60c0a982d1062e 0x1ab41dd42d98496) (w 0x178449b865d05fe 0x5ba16ec54f0a0e 0xbfc2cc80e7090e 0xb74024820f0c26)) (q (w 0x9240318450841f 0x25743fc42dd81a6 0xb8409781310026 0x1f7414f8237047e) (w 0x31a11bc0d303a2 0x188a063c0d30676 0x1f1c1f480f1156e 0xddc23183c10532))) (q (q (w 0x1df42ca8393084a 0xf7c0e887dd013a 0x1ebc417873f0172 0x14240c282cf010a) (w 0x75c010802f107e 0x1cfc43c8241034a 0xdd447c818f044a 0x1df440e87170682)) (q (w 0x31c04287af013a 0x248c3f8813505b2 0x34c2288063105e 0x7443ee82990f8e) (w 0xbc11a8164805f 0x1fc40e887dd01a6 0x1ebc501882f1246 0xbe43d7402f810a))))))) (q (q (q (q (q (q (w 0x83a11fc085026b 0x79430b81b30352 0x141c14c87c71196 0x1df440e88050e2e) (w 0x1ebc2cd8283013a 0x53413680c7010a 0x50c519873f0156 0x59411982d1025a)) (q (w 0x248c3f882d9067e 0x7443ee829f105e 0x83e11f875f01a6 0x16ac36a86190709) (w 0x14c428481b5059e 0x2af410783bd107e 0x9b405b845d090a 0xa0c04e877d05ba))) (q (q (w 0x2143d7859b0b5a 0x8fc069875f005e 0x1f7441789230fe2 0x8c40b2420f83a2) (w 0xc2c08d83408617 0xb64063820f062f 0x1fc4017823f0ebe 0x1f7441780d31246)) (q (w 0x10c153402f83a2 0x18c08d814b004e 0x9e069802b0616 0x1cfc0c285cd08cd) (w 0xa6447c81530f8e 0x20fc2848027046e 0x6940e981d70f5e 0x2743be881d0e2e)))) (q (q (q (w 0xa840098333105e 0x210c069831b053e 0x9e0e887dd005e 0x60c0a982d113b9) (w 0x54e0b28240818f 0x54c112823506e9 0xa840098063004e 0xbc421831b053e)) (q (w 0x6160e887dd01a6 0xdf431187a5106d 0x14c40da892107d2 0x139439f883f0bde) (w 0x1ebc0558a33005a 0x1f1c09682930286 0xb7414c802904da 0x54c112818510d6))) (q (q (w 0x4c0318027018e 0xa0c04e877d0542 0x34c14f8333105e 0x7443ee802f1086) (w 0x9c09a875e804f 0x2145584027810a 0x9e01387f1005b 0x31a017c447114d)) (q (w 0xd840a5845103ae 0x9c069829f0aee 0x28c1a88286810b 0xd440b28242826b) (w 0x9c415082290a7e 0x21601380d3010a 0x1cfc0ee82790759 0x201445881f9070a))))) (q (q (q (q (w 0x14244f38283103a 0xb3c298809d0efa 0x218c30c868f00fa 0x1b2436a86cf10be) (w 0xa0c2cd88cb0b56 0x20fc0da853107be 0x117404e877d010a 0x148414c87c7002a)) (q (w 0x8a40b28063048a 0x4c01687f104e2 0x1d7c14f80270542 0x34c17587dd05f2) (w 0xc6c2e6896e802b 0x18c12280151086 0xa84114801302ca 0xb43f8802704e2))) (q (q (w 0x1f7417c875f053e 0x1032009c0d305d6 0x135c0c1811b0046 0x4c2288015816e) (w 0x1d7c3ee829f0aee 0x9c06982f905d6 0x4e0ce802d0fe2 0x2a92011c0810b6d)) (q (w 0xc2419c40278542 0x21626485dc805b 0x27641480f90fd1 0x2494069c5cb0ba2) (w 0x5962cd889a8237 0x2084042c5310109 0xf4c1e885010a32 0x594414418587ae)))) (q (q (q (w 0x206421c85970b9a 0x10b423480b914d6 0xf5c1e983d107be 0x236440a416587aa) (w 0x4c1ef818502ca 0x208429883a0830b 0x6761eb83d30a2e 0x67446b81651029)) (q (w 0x46c0c287750026 0xbc43f4411b8e6e 0x208208dc11b02cb 0x173444e4185915a) (w 0x59608d819d02ca 0x1b6c34688fb0309 0xf7c0b288290faa 0x59608d83d507ae))) (q (q (w 0x4c23483ed0bc5 0x10f422688151032 0xf4c1e88425088e 0x1dd20c2c59507aa) (w 0x46e08d8165116a 0x46c17483df0309 0x20a436b87a882cb 0x1fa44f785cd0cfa)) (q (w 0x34c009805108d2 0x67646b8814830b 0x74641485cd0fd1 0x6120fcc2e911ad) (w 0x7e440a8185885a 0x4a0fcc0d30026 0x7e4222420f8892 0x46c1ef81650e6e)))))) (q (q (q (q (q (w 0xf442cd888282cb 0x112a0fcc3d507ae 0x7e441482378b9a 0x22b441085310a12) (w 0x46c1ef82f10fd2 0xb3a0b2c1650eea 0x4a0fcc5910236 0x674069c0d3030a)) (q (w 0xf7c0b2873703f2 0x7aa08dc11b059e 0xf2c5314165860e 0x1e403880dc830b) (w 0x67621f801281bb 0x4a0f5c5cb0025 0x174400941918322 0x8fe226801283f3))) (q (q (w 0x4a121c4bf0025 0x11e4009418d831a 0xa0e23d801284e3 0x4a143c4c30025) (w 0x130400942a7886e 0xb7623a801285b3 0x4a0c3c1870025 0x12942404013898e)) (q (w 0xc9625284a08613 0x97a19cc4a50945 0x129423f425f894a 0xd86252848286a3) (w 0x24ba1bac4a50ba5 0x10ec196437d858e 0x78e28381e2865b 0xf216ac58b05a9)))) (q (q (q (w 0x14c40bc403d8b9a 0xe162c483b682f3 0xdea00cc2c70031 0x16240f4437b8c9a) (w 0x2e2c2800a83d3 0xc1c1bf83690815 0xdfe11f859286d3 0x2121c9c307149d)) (q (w 0x2161eb83d307a2 0x2721d0c19d0b25 0x114a04ec1f903d6 0x25e04b88290b02) (w 0xda21d6c5870935 0x1efc23b8589059e 0x1d5c06c82910832 0x1fa407c882905ea))) (q (q (w 0x19c1d68575012e 0xe741cd806b00d2 0x110c08d87a7073e 0x20842828084812f) (w 0x22cc3ba8453132e 0x2121b4c0970886 0x25c22185950a02 0x125a04bc4430936)) (q (w 0x25c4e9842111b2 0x1a4033810306d2 0xe7c1ce839b00d6 0x2bc39b40678886) (w 0x19e08d87a700ce 0xb3c41085870109 0x20642c885010a2e 0x221c4f540699236))))) (q (q (q (q (w 0x208404285310ae6 0x11a42808517059e 0x19c40a8069013a 0x14443a81d080d7) (w 0x165439b84250872 0x19c40a85731162 0x1cda042c06b00d2 0x1ac04280d31162)) (q (w 0x19e033881500d2 0x1a639580510f15 0x35406182950d79 0x1ad2035c0cb00a2) (w 0x30c06a806b052a 0x21624689c080d7 0x24da04bc0670bd5 0x19c4b0409d80ce))) (q (q (w 0x32e03385de8187 0x17da069c0670ca9 0x19c2f0411b80ce 0xca6033832883a3) (w 0x27a21b4c0670a65 0x19c036439b80ce 0xe76033878c80db 0xc4a1cfc0671495)) (q (w 0x19c0f0431380ce 0xeb6033895a83c3 0xd4a1d8c0670c3d 0x19c0f4435380ce) (w 0xede033885483d3 0xdea00cc0670031 0x19c0f9437b80ce 0xeee033844083e7)))) (q (q (q (w 0x57a025c0670095 0xb344cc406780ce 0x1362f6804c82bf 0x5140a5812f13c9) (w 0xe621e0c8e3053e 0x7da1e3c44f059e 0x2b7a0fbc2c10536 0x40214dc3df112e)) (q (w 0x90c1538345062a 0x150a121c11d024a 0x1d6a153c3a70766 0x1b040e98ac705de) (w 0xa4c3ec8295052e 0xcac16883428583 0x83c2c9432b8642 0xb041768790874f))) (q (q (w 0xb0414987d88583 0xf4610785968583 0x23b43bc43d38a3a 0xf5e040831287ab) (w 0xf6606480bd0cf1 0x321e9c1f907a5 0x12420143fb852e 0xffe1ef82be8093)) (q (w 0x1006138819d1531 0x2b2a0dbc1b712f9 0x6d4298817902ba 0xb4c21684690172) (w 0x2b2c53a893882bb 0x100e21684690172 0x3bc2a88507073d 0x80c040883d013a))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c3e6839d0032 0x7f405c83df1022 0xa640d981a905a6 0x3be05c85791272) (w 0x5d4036837903c5 0x252c33180470c9e 0x1b4c1ac80010872 0x283c1f8883d0d9e)) (q (w 0x3bc2b08a2d0b56 0x100c0d281a90366 0x18c434c860512fe 0xf7c408872313be) (w 0xa7c21684690172 0x211c17587e305a6 0x85a000c7b502ba 0x3be14f824900c6))) (q (q (w 0x5d623e84770705 0xa7c09780430cf1 0x24d2021c1310706 0x24fc04c420388aa) (w 0xe0c14183c30672 0x217c1be883d0406 0x1d144e482ab0c46 0x1ed433c80bd013e)) (q (w 0x50c055817d0056 0xc6418a80610f9a 0xc2c18b82fd00de 0x10c19a829f034a) (w 0x57448a88468407 0x3bc14287830506 0x6fc0ae8846842f 0x1d1410b838305ba)))) (q (q (q (w 0x50c0be87b507b2 0xb8414282330f06 0x80c435806f01de 0xcd40ba8835053e) (w 0xaec55540ef8086 0x54c11a80010f06 0x277c2018631034a 0xf7c21689c9054e)) (q (w 0x5041ec87b50e8a 0x117414f80ab02fa 0x10c19a8175106a 0xa643e682dd0a4e) (w 0xe9407783cb0706 0x3bc1e5838308aa 0x20d2000c043066a 0x211c3c1801502ba))) (q (q (w 0x74c0eb81c90f6a 0x1d1409780c70cf2 0x62c19a81910272 0x56000829f0c6e) (w 0x8941e280990051 0xac40b801f0492 0x51c097812d0cf2 0x5ca021c29f00ca)) (q (w 0xe0c09883f300c6 0x2dc00a825d0086 0x5743a240018002 0x18dc41a818b0322) (w 0x211c1f5802b081a 0x74c3da83370a7e 0x18c0a981c90f06 0x415086790452))))) (q (q (q (q (w 0x4ec19a4015853e 0xb3c0fc858e8087 0xd441dd8099841e 0xa643e6872307ea) (w 0xcdc29f8847034a 0x7243c181d30f6a 0x19e4114806302a6 0x41d483b30542)) (q (w 0x20d205bc015053e 0xfac01580b714b2 0x19e4114806302a6 0x2de14f80010542) (w 0x1d1436c83510485 0x8400a8043016e 0x19e403181530056 0x8a4150829901ba))) (q (q (w 0xa7c00083a90766 0x13641ad83b68003 0x279c2d5857909aa 0x2d4155401586da) (w 0x43b240218366 0xbac17c881f0fc6 0xae512879c8003 0x77415a8a810445)) (q (w 0x1c9c14f8a228087 0xa7c1e040b78e62 0x3d402b8212818f 0x1894285807a81df) (w 0x3bc0f7839100ae 0xed203dc8ed089e 0x65c0cd814906c2 0x113c0d88a9681df)))) (q (q (q (w 0xc28e88d9115a 0xe03d812b00ae 0x1d6a03dc1eb0b25 0x3e43c540f591c6) (w 0x83c27b412b8f36 0x7ac0fc812a8283 0x109c24684168257 0x22b43cb415387da)) (q (w 0x6ce05789d082eb 0x153c0688a390f25 0x39c10241ef8f36 0x1e4c16282ff1306) (w 0x7bc51c84870f0e 0x153c2d686d71382 0x23ec017879683df 0x1d9c00281ef0d16))) (q (q (w 0x1e12017c1f90b36 0x3e43c5802f015e 0x6cc3c5402f916a 0x1cac017879b134a) (w 0x1caa017c72b10ce 0xc8425e41b39232 0x257c0ff856a83df 0x180424d854f11b6)) (q (w 0x1b4422788630d1e 0x14242d586c90d9e 0x11a445a87670a62 0x166c395802f0f22) (w 0x9843c585cd0f36 0x4ac39581750366 0x67403d402f8366 0x1a407c87910f36)))))) (q (q (q (q (q (w 0x1a601781030f16 0x1e1203dc1f907a1 0x7e42c9412b8522 0x1a40cec20f02eb) (w 0x6ce52f879080d3 0xe12101c1e507fd 0xfb401780f10112 0xb3c0958787059a)) (q (w 0xbc0ae87850b22 0x1e4c53f876700d2 0x158c42540898366 0x246c044412b8b36) (w 0x2244c887968113 0x10b400c88bc8113 0x6ce2ac87908033 0xd7a102c8f713e5))) (q (q (w 0x1a3426e89e7024e 0x812093c5b10a12 0x290451042058522 0x265c3cb421792fe) (w 0x1a400c815d0f26 0x88e1028787005e 0x219446d41b38366 0x12d411ac1e511f6)) (q (w 0x1e6c11187910f2e 0x8143c380890b9a 0x6ce3c281b30f0a 0x23643c8801915d1) (w 0x8143c3802f00d2 0x287c4aa85d48447 0x188c32f86c90556 0x88c3b3424388d2)))) (q (q (q (w 0xef20d9c7850366 0x76c22f81a10a42 0x88e28389648343 0x6ce3c281b30fd5) (w 0xa540bb425d94de 0x5de3a481b31456 0xa4c3c482cf0059 0x1e1c52e876700fa)) (q (w 0x1b244318749040a 0x1e6c2cd85310b56 0x6cc12e81770f2e 0xb414a8a26805b) (w 0x26a43c9402d8366 0xa4c0e384190f12 0x11a43c88ac701b2 0x1d2414b802d08ba))) (q (q (w 0x8143c3802f04ba 0xb60d980690f36 0x40c01682cd0c81 0xb61028787005e) (w 0xb42e68a430f15 0x49a016c0890366 0xbac188402f8a62 0x1f604583b080d3)) (q (w 0xc442b58569049e 0x15ac03e85688113 0x5c00e820c80fb 0x16742cf80d2802f) (w 0x22e0ab80c2803b 0x186c2ec817f0441 0x27b40ab811b0196 0x15a2061c85f07fe))))) (q (q (q (q (w 0x9e406140d38952 0x217c1c3809b002e 0x9601280e2802f 0x169204dc25909e1) (w 0xd5419140c38916 0x96c014411b8b9a 0xd141a4896902d2 0x11a420387aa824f)) (q (w 0x13542d5835908ba 0x14c44b9868b0d92 0x236a0abc59b0992 0x1a342ff895f03fe) (w 0x212c51c86db0dbe 0x166c2a781570f5a 0x14042e681f90f6a 0x1da43d885930a62))) (q (q (w 0x165450a851d0a2e 0x16ac2cf801482af 0xd6420d84d4802b 0x13c090803101ce) (w 0x1eac028872d11d6 0xa84359806314da 0xb417a829f0e96 0x14f4490808f034a)) (q (w 0x1da416181e505ce 0x1e843ce85890a3a 0x140c29884c902ae 0x22cc54e8aeb0b2a) (w 0x2934018c1570f42 0x126c018829902ae 0x1240db809c8063 0x110c0184121856a)))) (q (q (q (w 0x55e3d080510f56 0x16aa0b4c8cf0f39 0x11a42d083fd0dfa 0x55a0bbc86910ae) (w 0x16841c241b381d6 0x1ec40b482cd01e2 0x173402d879f0366 0x1eb43d583ed02ae)) (q (w 0x5ac0fb405b8ed2 0x3f203cc32100f2 0xaf413388c3014e 0x7bc03c83250766) (w 0x145c0bb40798b9a 0x18d42ff86fb0f62 0xc92053c2bf0c62 0x37417085c508b2))) (q (q (w 0x1d2c053808f0636 0x240c07881e5040e 0x152404680790f3a 0x1734081876900b6) (w 0x161c3d583ed02ae 0x55c2e68a7f0f5a 0x16e21c8443084a 0x16c50a8a1b02ad)) (q (w 0xc202dc031041e 0x16c3968079889e 0x1ed42cd87e680b7 0x1e4396820f00b6) (w 0x10e43d684430f56 0x1bf41fe408d8062 0x166c2348663145a 0x1e43968425111e))))))) (q (q (q (q (q (q (w 0xfb4107805b0f6a 0x110c3d584390f5a 0x2343d885170062 0xc3c0f082be8063) (w 0x11a42d5405b8b0a 0x23616481a080f3 0xb2053c52103b5 0x11b44f840dd85be)) (q (w 0x55e177808e81fb 0xe342cb41698496 0x4e11f81230026 0x1c9a091c9990281) (w 0xb440b6801302d2 0x5640938349068a 0x18c0cb41418496 0xa5c4f181610436))) (q (q (w 0x4c0a082dd0506 0x92c0ac8127052a 0xd141a482d102da 0x58411d82ae8027) (w 0xb4414a829713c6 0x49c1848012824f 0x4e1a283490496 0x48a015c2ef0055)) (q (w 0x55c3a38765059a 0x8ec0a14123811e 0x2af41464127855e 0x3540cb83571332) (w 0xa5c166812702fa 0x8ac0158123139e 0x92c04781590546 0x7d41a282d102ce)))) (q (q (q (w 0xa541a482850502 0xd42009c2df0026 0x354091c1490336 0x4c1848297024e) (w 0xd241688167052a 0x3640934013868a 0x36c20280ee824f 0x3be4d486a481b7)) (q (w 0x74c33c86bd07ce 0x8ac06d82af038e 0xe840a0c297052a 0x4c0578895024e) (w 0xd14168808f02ce 0x4e0ac83490496 0x74c52384bd0281 0x61c0c180db055e))) (q (q (w 0xb44140807f00ea 0x1d614b80af052a 0x5240cd83610741 0xa5c14a82af03a6) (w 0x1fc202859280ff 0x19e407786bc80ff 0xc8c04781c703a6 0xdcc1498a65158e)) (q (w 0x225403a807f0322 0x8ac1fa80af052e 0x48a03ac013052a 0xa5c09f82af03a6) (w 0x164a03fc2950322 0x1d403f830905b2 0x273409140138026 0x1d614a8309052e))))) (q (q (q (q (w 0xfd41578ac701b5 0xb34005407f852e 0xa4c4d386c9011e 0x166c1b085ab0522) (w 0x19e40cd86bd0a62 0x71c0a481970d0e 0xa5c03f81d303aa 0x7e42e68075015e)) (q (w 0x8ac22e82950026 0x1af401986b48017 0x1cca009c0af052e 0x2c009403385c6) (w 0x2b1a009c1c103a6 0x2c009876d07ea 0x4e5218293011e 0xa14454842711dd))) (q (q (w 0x1b5c34282f7005a 0x14c42d586c90da6 0x46c3a2859b08d2 0x1ccc4cb80758e82) (w 0xd64496407f8e76 0x72c447866307fa 0x109c1f682f7005a 0x1c9c03a807f0e7a)) (q (w 0x11a41fa873305f2 0x24ec403872c80eb 0xfb4447866300ea 0x1d619988a9084e) (w 0xb203fc5310255 0x3040aa40db8396 0xe5c12f81930a3e 0x147449e805706c6)))) (q (q (q (w 0x259c0aa40c18886 0xe5c12f81930a3e 0x113c49e805706ca 0x8bc41640578a3a) (w 0x1b3c2c884b503f2 0x1c24349868f0bce 0x6ac26682cf0a62 0x9dc083810d0fde)) (q (w 0x2740d5820b041a 0x20041668049036e 0xb2024c50901e2 0x176c00e40138026) (w 0x240078356803b 0x70c016400f8022 0x9e013885c8023 0x211c077c0f90fe5))) (q (q (w 0x46e1f5840c821b 0x133c45d820103c5 0xf8c2468491073e 0x49e283854f07ca) (w 0x4ae2b882510ad1 0x4fe0ec82c91211 0x25020a0c2c10f55 0x168c4fb40018002)) (q (w 0x556120802c8293 0x55e12b825913d9 0x5d20acc2250059 0x3cc08f4161847e) (w 0x3ce0c580bd087a 0x19a060c1b10181 0xafc076809d04e6 0x79407481af04b2)))))) (q (q (q (q (q (w 0x3c41bc4067834e 0x19c56082b909e6 0x6bc0d385d90c96 0xb2033c1e501d2) (w 0x75c016409d8512 0x47e0e9802c81db 0xb20b3c1c10059 0x92401641698392)) (q (w 0x5de2a0802c82db 0xb2032c0650059 0xa140164187848a 0x686113802c8327) (w 0xb2031c0630059 0x8a401641a78a7e 0x6be140802c8357 0xb20d9c2330059))) (q (q (w 0x8ec01641b78462 0x70e11e802c8383 0xb20e3c2390059 0x184016405f80be) (w 0x6f60de802c80c3 0xb20e4c9710059 0x1c3401641cb85a2 0x75618e802c83a7)) (q (w 0xb20ebc2470059 0xdc401641d991fa 0x78611587ea83b7 0xb20f1c2150059) (w 0xc9c01641ef8b5e 0x7fe19b802c83eb 0xb2100c24b0059 0x3dc01641bf837e)))) (q (q (q (w 0x4d609a802c81ef 0xb2102c32b0059 0x2c01640c7818e 0xb613d802c8017) (w 0x1fb2106c2cd040d 0x7642704215860a 0x86e173876c83b3 0x1d62110c20f0b29)) (q (w 0xabc08f816703f2 0x1ac3a8416785ce 0x100410d422585de 0xb8c0b38225042a) (w 0x59e4c982e703f2 0xabc14b811f0cf1 0x59c1d34215852a 0x59c0f583a682cf))) (q (q (w 0x86e22183ae82cf 0x7c620c843103e1 0x4e14a80130435 0x1d6210dc5171211) (w 0x290c14a82af023e 0x1b3c347890a844b 0x11a429885ab000a 0x4c0b386c10b42)) (q (w 0x1a1c0d28293011e 0xabc08f8a2b052e 0xa2c32b4227852a 0x60c17e82150672) (w 0xd241a1832301f6 0x4c360829102ce 0x1af416683570336 0x47c33b83e7044e))))) (q (q (q (q (w 0xa5429b8297055e 0x60c0a540fb844a 0xabc07d81c10396 0x1a92005c2250016) (w 0x2c34e82071236 0xb3400986c102ce 0x19dc1f382270d7a 0x47c14b82950a6e)) (q (w 0xf424d400b855e 0x2c2e6821502be 0xd5c0cb82270d7a 0x47c14b867707ce) (w 0xa5414982af011e 0x32005c2250a6e 0x19e41bd86a50872 0x18f41ab806b0b9a))) (q (q (w 0x37c14a8a050696 0xac4005801302ce 0x10d4416400d8206 0x354537875a81bf) (w 0x4c0058297001a 0x47e08f821a81f7 0x2a9c229815f0efd 0x211c047837b1072)) (q (w 0x1c6c3f985cd0526 0x47c02881671012 0x47e14b800d01f6 0x1a644b989850fed) (w 0x14c42d589df0d92 0xfec1bb84690b42 0x2ac21c84530b2a 0xbbc3ae415f8562)))) (q (q (q (w 0x168429885608337 0x85605583ed040f 0x173410a815f0335 0xa5c00680d50206) (w 0x59c07d842d0016 0x1443b6411f823e 0x3406a811f02bf 0x23c07d800b052e)) (q (w 0xbbc393400d8526 0x3400580d5019e 0xa5c177869c819f 0x34005829513c6) (w 0x23a006c993019e 0xa8c14882930056 0x57c4c9400d801a 0x4c160800b00d6))) (q (q (w 0x190c015ca430066 0x20f4106876480d7 0xa443c1817d0f9a 0x81c1f6819a819f) (w 0x72a07dc2c10156 0x23c07d83230306 0x59c06781d50526 0xa5400982c10016)) (q (w 0x33e035800d0056 0x33e067800d1235 0x20e43bf820d0f91 0x3ee48d8517021e) (w 0x2c0b381d5040a 0x164414a80130582 0x33c035800d0056 0x342c880cf12ee)))))))) (q (q (q (q (q (q (w 0x1f140f2877a8057 0xa44234807f0d3e 0x10b42c882cf0a3a 0x3401582c11236) (w 0xd0a015c1670026 0x1a2c13686d713b2 0x3ea035c90b12f6 0x59c15885910a3a)) (q (w 0x4c00682c10016 0x1f22009c02b052a 0xa4415683e70436 0x4e005802b0026) (w 0x4c4f18a6f0e4d 0x3448c800b052a 0x361678a1a8017 0x4e3bd80190e51))) (q (q (w 0xbb4015c00b0061 0x1d4c1bd40cf85d6 0xba07dc75d0dd2 0x25b2017c2d3036a) (w 0x25b2087c2f701ee 0x53c480411f95c6 0x53e2448a89082a 0x57e2cd85311095)) (q (w 0x73c01882f701b5 0x9fc45a872682cf 0x29c1de417d8ea2 0x29e21080e5007a) (w 0x1c9c0fa85271459 0x166c016838910de 0x64c10e8a1b0eca 0x1d3c149803105ee)))) (q (q (q (w 0x59c46c875b019e 0xf4c54f851902fa 0x2a8c46d402d82fa 0x1b7c34685ff1216) (w 0x57c51c826d0db6 0x286c3b2859b0a9e 0x1d84298851d10de 0x3ec393402d805a)) (q (w 0x2a9c50d88b50eca 0x9a425a874d0eb6 0x5f41e9851d005a 0x3e404c8750805b) (w 0xc1c04687608133 0x1d1c04c80fb02ba 0x1c9c3a68765005a 0x23450d8750811b))) (q (q (w 0x235c393875b00a2 0xa7434e4099889e 0x26417b80ed0022 0x1d6a04cc2c90842) (w 0xb243a8805111ae 0xe0405340518e4e 0x26402388ad00a2 0x1652023c2c90842)) (q (w 0x121c211405188c6 0x90c17f859901ce 0x141c3a680fb03ca 0x1d1c16980b9085a) (w 0x11c0288765005a 0xbac3a782990a2e 0x14404a40998e4e 0x2643ad85170886))))) (q (q (q (q (w 0x1ea023c047005a 0x1f5c07580470a2e 0x8d408f4047915a 0x11c3b0802d0e8e) (w 0x12d43ad40958eca 0x29e14c896c8133 0x254053808d0131 0x23404a8004811b)) (q (w 0x1f5c2e6810e811b 0x343eb4095811a 0x9b4094400d811a 0x1d34006896d1242) (w 0x2342e685310d9a 0xb4c02387610fae 0xb43a380950e4e 0xa4c3a7400d814e))) (q (q (w 0x34018800b05da 0xb613281fa801b 0x27b40cf8253002d 0x6d442f84cd03be) (w 0x11e04b8116802f 0x27b2042c59b0109 0x55c2b5824d049e 0x2560678992811b)) (q (w 0x1ed204bc1910019 0x462000c0950002 0x3204cc17b01c2 0x1174237840f019a) (w 0x12bc32384b8814f 0x30c2b4854b06f2 0xfc27785b31312 0x1b5c300868500fe)))) (q (q (q (w 0x1b4c1b7803910c6 0x16ac34f86c90da2 0x166c1ac834d014e 0x1324298854f0b02) (w 0x34c2d5407f8a06 0x1b5c36786b10b66 0x1fc26a868b0d1e 0x166c29884c90a06)) (q (w 0x30203fc54f0b02 0x30655383dd0006 0x218c30081270add 0x153c2c086c90da2) (w 0x18c0c040d38a0e 0xa6415081010d4a 0x2a4c06687db053e 0x2c01882f9001a))) (q (q (w 0xd9c05340e18a72 0x1804093856881cb 0x16ac36486d110c6 0x20042cd80e101ca) (w 0x141c2a785810e26 0x3942d540eb8842 0x1b6c43480e10b36 0x20e421080eb1382)) (q (w 0x12d2070c59b0ef6 0x39636486d7010a 0x3ae00587d30061 0xa840cb82cb0d0d) (w 0x2432075c0eb053e 0x18c004814303fe 0x102423e847701d6 0x149c066818b1526)))))) (q (q (q (q (q (w 0x39400040eb8a72 0xbe4075800c81cb 0x3ae29c800b0062 0x42cd80e50b55) (w 0x4941c588b081cb 0x32066c0cd0316 0x29e05380cd08de 0x38405380eb01c9)) (q (w 0x29e1ba80c10002 0x80c00680e71525 0xb14371863905f2 0xddc5248202819b) (w 0x121c20e8a4f01ce 0x166c16280cd0b66 0x153c2c089830a02 0x2bc01840cd83ca))) (q (q (w 0x3443bf87c9019a 0x29c4c182cf115a 0x29e1ba80c10002 0x29c000807f0969) (w 0x29e149803080ff 0x3422e818b018d 0x166c17c85ab05ee 0x21447d8a1c815f)) (q (w 0x1b2436786d70d1e 0x22b410c80ae810b 0x29c3bc849b010a 0xdd403f80cf011e) (w 0x124403e40858002 0x13244e081b9109a 0x180424e854f0a06 0x1b4443186d70d1e)))) (q (q (q (w 0x86405786c90d9e 0x7f4387859b1062 0x3e405380030f86 0x182c0288056814f) (w 0xc05384330a32 0x1fc067808f010a 0x3da001c00106ea 0x3e43f6814105ee)) (q (w 0xc0a08001128e 0x502001c00310ce 0x219a028c1f910ce 0x6d4035405783f2) (w 0xb3c28b88310432 0x165c02b80010b36 0x146001805103f2 0x14400181f907a9))) (q (q (w 0x14600181f910ce 0x1e8202bc15b00f9 0x407c82e30fae 0x9c40c6811480d7) (w 0xb8c3f687a100d6 0x407c800300a2 0x62c4b14003889e 0x21cc006893b0b76)) (q (w 0x123444782f90cc6 0xf7c00083ed084e 0x1a1c17583da80a3 0x22b4079818b0756) (w 0x1ac17c800c80d7 0xc45680511072 0x1e4069888480a3 0x1ae13a859b0a72))))) (w 0x22d438d88090efe 0xc445680050016 0x584000800300a2 0xa3)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2080894),(1,17046904916),(2,1253478),(4,128657491853445),(5,1482796),(6,1277980),(7,128657491853511),(8,125905155678252),(9,529889117306813666386657058856),(10,517288350556396652471996916615156494123014),(11,20741358696745744985229127842321144217852674661626976049209350),(12,3579060210200169848857),(14,37177273155505319286194180),(16,11363446580124026347525),(17,519997982211214556927826553360643860406292),(18,7822230218758660702349),(19,105561975160885),(20,11678236816),(21,426028),(22,860287595594399847),(23,8458527406315422701611823002755078),(24,1474612),(25,105565263495192),(29,13208400238713586335751),(30,9482680415509814976614),(31,7748752016770491319457928920629279),(32,100066497347638),(33,465545827186529631992651023750842288627751),(35,381130873595333553532128223816323623419908),(36,49185776532267364175423467641679061015),(37,3457018417376734261552372058804909469046194180),(38,25390246427776782115610628),(40,1144033065561170020),(43,500913923183321218248241297211069785505798),(44,756688309946753156),(45,421971237815191811447017868160227461955588),(46,114861087431616193937244196),(47,79724056453164),(48,86321394720812),(49,86321126219820),(50,112710479093804),(51,2194765611098926191771400491362907364396854521328241418246),(52,34897455101275552323140190044093742334449302183942),(53,314467903397392859080509693958),(54,462800636147486130590527714933782005989380),(55,106115691405456),(57,17114341529),(58,58336906480519740366954520),(59,131403519107230),(60,1711434935858634837),(61,15570837600),(64,84628054283738580041015316),(65,7951551351285401217082552576319507),(67,1531273906991308820),(68,2341928568337607267378499066603240957905664653631351406598),(69,38083487868849825580769286),(70,911217564650025141159321837615),(71,1523770),(72,7140101456227307312071546056654865),(74,181),(75,106113677393948),(76,61150167148221636757310647594874208273),(77,108203214755541699262930991),(78,106114751537196),(80,106115691372688),(82,117658147291287),(89,62870636617056572025176197),(91,7858997604461138116632),(93,30528771542542449430142981),(95,208914457829467),(97,14093884494345342296155),(101,1783450743219552262),(103,59),(109,125905424130092),(110,1153027619761160236),(111,124829412866721944802345044),(116,93696104703966974746763283),(118,125905155432492),(119,125357211508836),(122,7822149154515123339292),(123,1153027620029538348),(124,1040449),(126,208915397353549),(127,963870386017198229),(130,11342643257),(132,810717758425079833),(133,99517144924293),(134,139653279121508),(136,1044956624082018440),(138,66498004349191171386900533),(141,8117526749873414766738),(144,3300651863630013577163862914628749452000829463),(145,8154415732770865184865),(147,59485528969579631764890265624804401158),(149,1657384043480219695),(154,1058473471150039084),(158,7822261759349416435844),(159,125906229174374),(164,1720444884563615806),(167,17678415029056564073721015143846975857169965232423073061404678),(168,102762421346443917250895892),(169,1022608594833284245517178167381),(170,792727003912568876),(172,102816082649132),(174,3726679198785985650713),(176,12953264224),(178,127557778587750),(180,92919806599212),(182,1062946280089681964),(185,14698373252),(186,14497095776),(187,130307497500716),(188,1927596172026126372),(191,119989614136321549866778630),(194,1044961022464073892),(195,1062946280492335148),(196,13577290084191100542993),(198,88521223381088),(201,106114751733804),(202,819747502366670951),(203,129203489095812),(204,8560262116790984835204),(206,1581152),(208,102815814148140),(209,100067035111527),(211,130307900350508),(213,129205167022124),(215,106114751782956),(216,14362927207),(217,97318255829036),(219,97318256025644),(220,1603338098971156525),(222,6899875010021461950508),(223,8707894647514650026028),(224,97317853175852),(225,130304007315500),(226,118211795402854),(227,130303604662316),(228,995408229403279404),(229,106114751643692),(230,139654017663079),(232,1841997538375368710),(233,869299193029853228),(235,8449590663947169660972),(236,8560320694373674410028),(237,1044961021389742124),(240,12885336109),(241,8560050449808729817132),(244,6287802012729674291898615865671684),(245,17249067104),(246,4501460468129593729065),(247,6899870506421901688876),(248,8117535783462290784358),(249,3969674219586419081429885365080316408299126790),(251,7010587002410225549415),(252,17248559200),(256,1153027620029595692),(257,93695551301644764466978838),(260,1044941227764777105),(263,1777760),(267,240186967125594011823696412689),(269,15369273477),(271,562195986370959680856852267883732960378914),(272,1900640),(273,108203546859985418938933289),(282,4685936921012873895977),(283,140200685805670),(287,14563876960),(303,114912656490593),(305,1657439569220305000),(311,96768365895717),(323,141302076940384),(327,108312768168068),(333,2109620679594700226072283042725896),(338,4605269957576641661647759859619637851299495942),(359,1908838),(362,38386973832962032150175769),(372,15637749862),(384,1031441425945133208),(385,120960709206212),(387,14430036070),(392,34897455101275552323140190044093742336648392548358),(393,311980235037580650697946431494),(404,1769972933713297474),(406,118207768846438),(407,864791196093325353),(408,14429634662),(412,1144036915529629793),(424,995415378645057633),(425,30529029805961730265759748),(427,109412279795844),(431,25390246427773483714920452),(436,973128469113632278444939690020),(438,208914390753372),(439,943348697831724533325943808089),(442,141304291393633),(444,21878194247),(447,17181122656),(457,122060220833894),(461,14462819345579271913478),(462,6287839150930852848795566630633476),(465,38387896242223311598559273),(469,972865490979594373),(470,7951650389209365051915210374381574),(472,158471136067117589551607054342),(475,262470491963644302907209203716),(483,936856484901355622),(484,8560181062994285052006),(487,15369314457),(491,3122275844730021576647270848406768853071298566),(495,974901),(500,11363649243207575085076),(501,108312969625746),(511,11437233557519181594646),(513,32644576180782045579214873),(524,120960709206164),(553,1761382),(557,2097254),(565,125355600715879),(580,2150175607069896720337866078683142),(589,1769574),(590,14496899174),(602,1744998),(604,8032705742153564118512365650313222),(623,15973671014),(634,1026938370771443812),(660,1603340298196131876),(682,13503584176538450182190),(684,1876181),(688,36876222431862009693937684),(728,11363649242107258019859),(735,1715941285204647998),(748,14499438098204019703812),(755,3514709),(756,3547417),(759,141295700672576),(766,14093884494345342271571),(768,3481969),(776,3514711),(780,3547433),(781,3219755),(787,3449141),(790,3547445),(793,12544200349672429494291),(797,3383639),(803,3252551),(809,13577375654783514107984),(817,3449173),(834,3514721),(835,1026909785281298532),(838,3416421),(839,3449189),(840,11363649259700450926597),(850,963859390498111574),(858,864780198695960640),(861,819744202422255670),(869,36876222431866958167867472),(875,3383679),(893,13208400242012121243686),(899,871613163358842744930745098265),(900,13134568224772870971428),(908,117659959255191),(922,415961757322706005379592093700),(924,84630747620963331917135892),(1000,102765373127239085037625426),(1001,1523765),(1003,12886179893),(1045,1053967671761666148),(1062,13208337187768711438383),(1065,1878031834496139284),(1067,3416405),(1068,3481957),(1070,12886425653),(1071,3383607),(1073,3383655),(1074,2941285),(1076,3416445),(1078,11437445227251558039574),(1086,100065961246871),(1088,3137893),(1110,1876121),(1113,1769641),(1114,1384601),(1118,12544222867120810532889),(1124,257522056795314166893839196185),(1125,4686022464666782261289),(1129,36876222409328066692415508),(1132,1745065),(1133,1612358492500041766),(1142,17181253785),(1149,1603338098971156521),(1157,1603340847884836900),(1162,15839568036),(1165,2097367),(1172,1612358492500041798),(1174,125907236102308),(1187,116560715481141),(1192,1044956624082018502),(1199,195719982784548),(1219,32644797613767974376046633),(1220,1720444884832018494),(1227,1876183),(1234,140202028310681),(1237,13134568225872584024105),(1240,10330573028832560971783),(1242,1573047),(1243,116561118134325),(1246,13577375654233758277680),(1247,12544222869320035377172),(1248,1720444884832018526),(1251,117108189233176),(1263,15385070996816963215380),(1267,13134568226422339739683),(1276,1499189),(1278,12886376507),(1280,11437260579666835972118),(1283,2941239),(1287,36876222431862008754413588),(1291,105564458369088),(1296,1585320400852819985),(1308,14093884496544365551703),(1323,125908578640020),(1324,14295793812),(1328,314470320990737138909272211462),(1332,12544200349672429264915),(1335,1482781),(1347,564558693068900454946734325801),(1351,819742003801809045),(1362,864793942591307840),(1363,1761449),(1364,14765695124),(1373,1603340847951945795),(1386,8412670144302153113621),(1391,732891939054745133107468615688),(1394,7822230218758794944644),(1398,13208400242012188368963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x113c02888ad0219 0x8b424882a480a3 0x2bb404d80c30ad6 0x194c4e089890076) (w 0x1604264854f1216 0x180445a800508d6 0x1b4443186d70d1e 0x166c03c86c90d9e)) (q (w 0x584005853509a2 0xce07c81030066 0xc203ec18d0019 0xc019807f85ee) (w 0x9a042c0510002 0x3e43eb818d0756 0x14411f80330062 0x23a053c0010006))) (q (q (w 0x29c0fc80f7019e 0xf941d84085810a 0x194c2b584910136 0x23ec01d89c11312) (w 0x1324281854f0372 0x1b5c3478601000a 0x1b2436786d110c6 0x2142cd853100f2)) (q (w 0x3e4019803107be 0xe02880030002 0xa002c24f0ad5 0x10bc52b403380e6) (w 0x1ce06c800c80a3 0x1e2042c16903dd 0x216436787090af2 0x26e29886290c4e)))) (q (q (q (w 0x1a2c34a8619002d 0x2fc1b68015076e 0x11a4284853107be 0x6d404d83e90162) (w 0xf7c2c2879c802b 0x20b407887c2802f 0x2be23b800c814f 0x2c61df83b90d95)) (q (w 0x32060c5090e81 0x26dc01840c38296 0xba2063c3330016 0xb610e8213005a) (w 0x1bda063c2f3018d 0x33601b803907fe 0x1fb2068c0db1259 0x269400140c7818e))) (q (q (w 0xe11b800281a7 0x13206cc2c50405 0xb4c010401b8036 0x1362c082228043) (w 0x1f5a008c01103b1 0xb1414d40e1822a 0x2c623680b081cb 0x49a021c2b70085)) (q (w 0x57401740eb8b02 0x12e0da804a805f 0x2079c2b30241 0xc6c00040fb8b9a) (w 0x43624f80008203 0x2087c1eb0001 0x171400041158b86 0x45e2d681cc8003))))) (q (q (q (q (w 0xdd208fc5ad0671 0x4bc00641218b5a 0x4a609c800c824f 0x32096c12d0019) (w 0x4c4006412f8276 0x4e623e800c8263 0x32032c0650019 0x2f400640c5818a)) (q (w 0x4ee0c5800c817b 0x320a0c18f0019 0x3540064137826e 0x35e06b800c81ab) (w 0x32064c0c90019 0x184006406380c6 0x52e0c1800c80c3 0x320a2c1450019))) (q (q (w 0x50c0064147828e 0xbb414987ce801b 0x82c033856a8287 0x217c43186190c02) (w 0x141c32f86690cca 0x50c005406783ca 0x184c42f886c8287 0xa643dc415783ca)) (q (w 0x50c3d0801902b7 0x1e8442e8a170e66 0x8820afc3cf0286 0x22ca0afc15f0a32) (w 0x2242da4161841e 0x134c0f98a61011a 0x283c0a88a6903c2 0xaac01f89bf1442)))) (q (q (q (w 0x1a1405c842d05d6 0x18b4331868f0c02 0x1ccc082885f0dae 0x1b5436786d10da6) (w 0x4842d588ed0d92 0x1bfc23485310b36 0x50c3d083df0fca 0xfe0b0815f0fe6)) (q (w 0x13240f4884d07ad 0x7450740898a06 0x15b426980e907c6 0x93c12c808d04aa) (w 0xbac1ef80810626 0x18c420181ad0176 0x19fc51086af0c0a 0x11a4298842d13be))) (q (q (w 0x39c198401d8172 0x2884044801d1402 0x18c434c86050cfe 0xbac4ef80bb0fde) (w 0x41405c842d0032 0xfc3f286ff0e66 0x1fcc298816108d2 0x22d40a187a102be)) (q (w 0x744da87b8803b 0xda40418352803b 0x216404389ab0e12 0x18ac314863b0bce) (w 0x6d428483df0c46 0xd6c15584290172 0x1bfc21488c906ba 0x2e40da85090fca)))))) (q (q (q (q (q (w 0x1dbc0a187a105a6 0x26ac229403f803a 0x1fbc155862910b2 0xb4c05c81b5007e) (w 0x50c3d0801d0ede 0x1a44025403f8a62 0x1e8437f87b9065e 0xfc1bf87328097)) (q (w 0x26ac02783c68103 0x7b436783590d1e 0x38422e82870b56 0x14c417c807d004e) (w 0x1e8404085ef0b36 0x1ccc00e876f0286 0x4842cb4027807e 0x9c01f8733089e))) (q (q (w 0x109c209407d859e 0x4ac3f782790912 0xddc183857d0ae2 0xe54384852907c2) (w 0xd6c3478601078e 0x7b436786d106b2 0xf7c3f286ff00f2 0xfc399844f0a12)) (q (w 0x11a40bc86110a62 0x50c3d081b5004e 0x206167801d0ede 0x104c355848f03a1) (w 0x1fbc2aa8279084e 0xc1c2b485710256 0xf1c1ca83e106ee 0x113c28483df0dfe)))) (q (q (q (w 0x5e4308803f0e66 0x1f4167802708d2 0x1a3c358859d0af6 0x14c404085790e12) (w 0x1dbc0a187a1036a 0xa641e4407d803a 0xff421387ef060e 0x2042bd807d06b2)) (q (w 0x1ccc0278007059e 0x11a40bc85e7007e 0x50c3d081b5004e 0x12a003c01d0ede) (w 0x1a5442f86190532 0x217400388fb0d16 0x1e840da85090136 0xfc00e876f0286))) (q (q (w 0x53c3f74007804e 0x14a40ee827902ca 0x18040468adf0422 0x1b4442f86190d1e) (w 0xfe436486d50d9e 0xb141f4801507ee 0x14241ef87e50dfe 0x1a14308809b0a62)) (q (w 0xd740da846902f2 0x1f4022815b06b6 0xb3c00e876f06b2 0x21744fe802703c2) (w 0x2a9200ac1430f42 0xff421387ef065a 0x179c00a81ed0af6 0x6d442e846902f2))))) (q (q (q (q (w 0x743b781430f42 0x1c01f8733004e 0x18644da804a800f 0x1a2c34a885f0c5a) (w 0x743b785090286 0x1c47d8007007e 0x743b781430f42 0x56076821a800f)) (q (w 0x1fcc150829f0d6a 0x21743d04007800e 0x1e840f080070286 0x156406340078286) (w 0x2364063401d800e 0x5ac08f4027800e 0xb5402183fe807f 0x18ec42f80f1091a))) (q (q (w 0x10542a485fc8087 0x3c4246842b0086 0x10e36b863b07be 0x1e00384b5018d) (w 0x2a1c4c3808b01b1 0x217c26886ff0f72 0x2543d089ab0d16 0xbac3e782990a62)) (q (w 0x11604a87a10ede 0x166c11a854f00d1 0x1a3c36b86b1008a 0x1bfc3b789ab0d16) (w 0x140c04a87a107be 0x15c4c440458a62 0x1b5c300884d1382 0x153c36486d110c6)))) (q (q (q (w 0x9e01380448097 0x188430d821f0651 0x23437d827d03ce 0x13241ef885f10c6) (w 0x462022c5030ad6 0x257c26a82a90036 0x12cc02286030d16 0x13242b483e50962)) (q (w 0x2fc175850305ee 0x6e29885ab01fa 0xe541c7805504bd 0x9c00e87f2808b) (w 0x6cc1704007800e 0x1840a3401d828e 0x71401f8392804f 0x13e39c8340807f))) (q (q (w 0xf2c1e180b302d9 0xbc4018405580be 0xb943ef40578016 0x1dfa02fc00b0526) (w 0x55c1054069954e 0xb3c41c81e501e2 0x1f628082cd0872 0x1a1c08582fb01a9)) (q (w 0x2060058295052e 0x114c3a087071071 0x18ec33186850066 0x1e436486cf0da6) (w 0x202438d859b00d6 0x2c29c805f0fe6 0x1f42035c0810efe 0xb3403e8067034a))))))) (q (q (q (q (q (q (w 0xa4427a83ed0f92 0xb3c48d87411072 0x164c2c884250066 0x20c4234806b01f6) (w 0x9d429c88090e36 0x1fcc00580810efe 0xfac52c403380be 0xa5c03982af052a)) (q (w 0x1fcc0ce8a6f0066 0x504014403380be 0x19e093800c80bf 0x30a035c0630d0d) (w 0x452039c13900ca 0x71c170407d8202 0x4c4013814700de 0xcc17887b0804f))) (q (q (w 0x1fcc04b82008103 0xbac3d840818102 0x20604087df0066 0x20408781f901dd) (w 0x30c093806a8103 0x4b400e406b828a 0x31406b8686803b 0x20e2035c06b0107)) (q (w 0x1f240e58019021a 0xcc3d880dd068e 0x3dc3a081010002 0x1dc1a1408781f6) (w 0x40403e80870296 0x21e07d80811062 0x21c044c2eb0fbd 0x21e3f980330f62)))) (q (q (q (w 0x100a045c2010fe5 0xd0a046c527034a 0x5040a5806f0396 0x1ec404487f30116) (w 0x684091408b8066 0x166c1d18002812f 0xcc3d882990f92 0x2f4033409b85fa)) (q (w 0x14c01681690d0e 0x18404d877f037a 0x4ec14c833b00de 0x32405e8122805b) (w 0x6840d9800d028e 0xd040e5812d05c2 0x20401680538276 0xb601987b10112))) (q (q (w 0x20e42cd83a308a5 0x1ec43a087c90032 0x6441c80690066 0x20417e83150f92) (w 0x1ec401687411062 0x15404b40678066 0x4c409383510392 0x15603080c3001a)) (q (w 0x214c01081a900d9 0x1a8434c862d10ae 0x1b6216821680d3 0xde4034804d08a5) (w 0x232c03680cb0c8e 0x64c0e5877f029a 0x1f2400c88390682 0x1ec456a859b0e36))))) (q (q (q (q (w 0x1d0421680330212 0x19c0408831005a 0x2340c340198532 0x564170812902aa) (w 0xcfc0a0814b0052 0xbac0478019067a 0x22c01687410212 0x20c43f980330f62)) (q (w 0x3200cc081010e 0x1fcc037806105b6 0x4b40e58340805b 0x20ac0d5802d05c2) (w 0x1fcc00c8073015e 0xb414f806a805b 0x6414f80830032 0x4bc09b8aa8805b))) (q (q (w 0x136014815905c2 0xb419e81410296 0x22404580190fe6 0x1c6200cc0330f62) (w 0x24c092811d087a 0xb60308055001a 0xf34031817306a1 0xbc400c4067801a)) (q (w 0x1ec417b80330f62 0xbe43d840198066 0x1ca200cc0190066 0xbcc02b40338006) (w 0x1da034c00700af 0x41a2834302c6 0xbac047810100fa 0x1ae04a807e8003)))) (q (q (q (w 0x164202fc14b00bd 0x3ec000406d81f6 0x172000c0690062 0xba02ec8690d1a) (w 0x18b402e80cd08da 0x1ab435b86af10be 0x14c428482d3036a 0x1ce09482e080d3)) (q (w 0x6035800b0001 0xe4c05784590289 0x504037403f807e 0xca03bc3490686) (w 0x1a019c5090a06 0x83c00080f902ea 0x1a3c137895e80fb 0x42cd80790d9e))) (q (q (w 0x14c4003806b0326 0x6f407a40818032 0x74c037806100aa 0x20417c813b128e) (w 0x1ac0c9800b0062 0xc00080f9000e 0x20600080f9000e 0x12bc319817f0971)) (q (w 0x26244e0895f0ad6 0x1a14329854f06de 0x1b5c331868f0c02 0x1b4436980330006) (w 0x11a403c86c90d9e 0x1dc437687790a62 0x2c018859b0102 0x1c03580190206)))))) (q (q (q (q (q (w 0xb82019c00101f2 0x16d2040c02902b2 0x26453081f3000a 0xfbc1f889b10046) (w 0x1804269834d06b6 0x158436b85e90d1e 0x1b3c3688403141e 0x42405c86c90daa)) (q (w 0x166c03a8079085a 0x14c4035800b0002 0x37a002c3df0032 0x6c35686d71472) (w 0x1324281854f0096 0x64298859b01f2 0x2c08487fd0e1e 0x127203ac00100d6))) (q (q (w 0x180c0274083884a 0x20b416a804305fa 0x13e1588001014e 0xd040488171008d) (w 0xc3c18686030cfa 0x123402180b505fa 0x29c416804f05aa 0x147403a8083154e)) (q (w 0x1439d81090326 0xcc07c80070062 0xac4000806b0016 0x1414c8946808f) (w 0xc400280470f86 0x3e4003806b0016 0x26f2002c0330002 0xedc39a8149049e)))) (q (q (q (w 0xfbc1f880230132 0x6ec0d684d306b6 0x158436b85e90c02 0x1b543688403141e) (w 0x42405c83df0d92 0x14c40188079085a 0x1dc437687790e52 0xcc2cd8005012a)) (q (w 0x9aa002c0010032 0x35c35d402382b2 0x49c1474033818a 0x30c207814500c6) (w 0x13e07c8006808f 0xe6a023c29f008d 0x17640a489bd04f2 0x1d60008019076e))) (q (q (w 0x72a041c12d028d 0x14c4469401d803a 0x21e000859b0032 0x2261fa800500f9) (w 0x1bc01680ab010d 0xbac04780530532 0xc40da807d08d2 0x64044806b0016)) (q (w 0xfd407c80070276 0x3ac4e0402d8002 0x1a6435786db0ca6 0x14c4284805d0006) (w 0x1f4234859b0dee 0x6d400080f9000e 0x224035800b0062 0x27e401840538032))))) (q (q (q (q (w 0x236035800b0117 0xb1404687bb00a5 0x2c0188089005a 0x98c1c7402d80d6) (w 0x10e426f83070a92 0x23ec16781530e7a 0x1b2436786af0d1e 0x7b403c805d06b2)) (q (w 0xbe401680c10a62 0x1f423480010b36 0x1ac0058031036a 0xc40ae80190112) (w 0x1ac00c80890016 0x12d439d402d80fa 0x7b2001c02d0006 0x1064205845d06b2))) (q (q (w 0x1cf405b80538862 0xc401680190e76 0x42cd806b0016 0xc411a800480f3) (w 0x1ac00080190016 0x22601687c300fa 0x2aa2048c00301a6 0x16ac175845d016e)) (q (w 0x8d429885030096 0x1324035800b0062 0x42cd80190dca 0xccc04480910e5e) (w 0x251c01840898006 0xa64016806b0016 0x1e2044c0d30112 0x1a2c06786d71472)))) (q (q (q (w 0x1f42cd801911f6 0x153c035800b0062 0xb439d89c70002 0x3ca001c0030112) (w 0x1a3c1ce805b13ce 0x2d436786310c2a 0x21c2d5805d015a 0x14240da85310b0a)) (q (w 0xb342cd88cb0032 0x14a4194405d8002 0x18a436b8859075a 0x1f400080190c46) (w 0x77c0838ade80f3 0x1b6c03a839d00b6 0xfa42d886310c2a 0x11b403c802f0042))) (q (q (w 0x232c0c4805d08c2 0x14c40da850900d2 0xb342cd800b0062 0x1c3c3e180050b0a) (w 0x1f403580010032 0x110c0234005805a 0x217c066404780d6 0x42cd862300f2)) (q (w 0x16c15a804880eb 0xbc3188615073a 0xb4c2cd88cb07be 0x1f402e846d0002) (w 0x8600c85b10042 0xdc01a803901c9 0xfa405580530042 0x174230846d00ea)))))))) (q (q (q (q (q (q (w 0x6d4169859b1196 0x14c428480690312 0x8603e80010032 0x1b3c1af868f13cd) (w 0x16ac05680b50162 0x166c016808703da 0x6d4169807d0002 0xbe00c85090a62)) (q (w 0x4a4093811b02a9 0xa4037815905c2 0x11c0a581410396 0x10ac246802f08ba) (w 0x10401980530f8a 0xbac04780210dee 0x42cd806b0032 0x61a010c00300fa))) (q (q (w 0x1bc014815900e6 0xbe0a581410396 0xac00180210009 0x8d4000402180d6) (w 0x220418840358032 0x1a4175854f0e12 0x6d401a86f70a62 0x1f42cd80030666)) (q (w 0x141400085810992 0x1ac010802b0032 0x1f401f80008043 0xd446c877a806b) (w 0x16ac36482cf0086 0x42cd804708ba 0x14c400182c700fa 0x101424d40358032)))) (q (q (q (w 0xbf400e8340806f 0x1ac03e800105aa 0xa7c3524039858e 0x31401b803903e2) (w 0xc081803501ae 0x504037804c806b 0x1f4c03580350296 0x14010800b0062)) (q (w 0x44a01ac00300d6 0xad425384ab0552 0x236c4c489c112be 0x218c36b85e90d1a) (w 0x6c35686b70d5e 0xb4035804b0b56 0x1324163807d0b36 0x153c00c85030a62))) (q (q (w 0x281c01d401b8002 0xb1c281801b019a 0xccc01a80190992 0x840058031002e) (w 0x5e000806b0006 0x117417e85bf0b55 0x42cd80470682 0x1aea00dc0190a62)) (q (w 0xb840948127010a 0x50419e802902b2 0x104019801b0296 0x1ac0c982d700ee) (w 0x6c17587b68037 0xc400b876b096a 0xc00280210016 0x1ff2001c08d00d6))))) (q (q (q (q (w 0x2aea002c02d096a 0x14281892910ca 0x64001834f0a62 0xbe4000804f0002) (w 0x145c000c0950062 0x1628d80008007 0x200bc3670001 0x139c000401986ca)) (q (w 0x860bb80008037 0x2014c36b0001 0x69c000402d89c6 0xd64cb80008067) (w 0x201bc1db0001 0xc040004039922a 0xfe0df80008077 0x2020c1850001))) (q (q (w 0x4d40004043915a 0x12609f8000808f 0x2008c0110001 0x36c000404b83ae) (w 0x13e0768000809b 0x2028c0510001 0x54000405381a2 0x5609881468003)) (q (w 0x5040a5806f0101 0x6600c801a80b7 0x7200dc04106a1 0x2200ec09d00de) (w 0x13c0164009806e 0x14c1e4402d8052 0xa8414f828f06ae 0xb3c01687d3059e)))) (q (q (q (w 0x10601882f70062 0xa5c0cb83570079 0xb3c22d82950b2a 0xbcc003403d8092) (w 0x104005c00b007a 0x62005c00b0116 0x1602680050042 0x17c03781cb0045)) (q (w 0x51200cc1410296 0x560988015004a 0x35c062801106ad 0x6c41818051015e) (w 0x8600580170006 0x8401d80050089 0x1600180170886 0x74c104806f0fa5))) (q (q (w 0x2b9200bc003009a 0x860a3814500c6 0x7c01b825f0731 0x2a3c07180710052) (w 0xd4009401f813e 0x1400b87790ed6 0xbac04782990062 0x115400d40138062)) (q (w 0xb8407f81b702de 0x72c00e812d00ce 0x10e41a087d3002f 0xd5a00dc0050006) (w 0x514061812700c6 0x8e013803e803b 0x3c08f80650105 0x3e00e80470046)))))) (q (q (q (q (w 0x4b4098811f0839 0x3c20f401d90fa 0xb840d08021083a 0x7e001801e801f) (w 0x44401b807100b1 0x107422a8351023e 0x740078067003e 0x662007c0050006)) (q (w 0x4c4031801100b2 0x1540a280c3024e 0x5605180148023 0x11c00a80090279) (w 0x2600280030022 0x25441a8802d02e5 0x3c0d880170012 0x6c00580050006))) (q (q (w 0x4c175808f03fa 0x215c45e40098062 0x1cbc3e187c50db6 0x2c2cd83a31312) (w 0xc400482fd006a 0xe2004c013000a 0x7da007c1c10386 0x2c1a081af014a)) (q (w 0x3400080e28023 0xd0414e800f0022 0x2a40994001806a 0x3600680c308ae) (w 0x3414e802d01c5 0xc54050831f00c2 0x4c0fe80090002 0x1f4a000c0050006)))) (q (q (w 0x68c0aa812900b6 0x72c001804d03c6 0x62002c00b0296 0x4a40258117032a) (w 0x16c0ac80330262 0x14175808f005e 0x44fc800b00be 0xc036807f0062)) (q (w 0x10c001807b012a 0xaa001c2f90003 0x1c000800305f6 0xae) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461438 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R Z2141 u58 58),Z3410⟩,⟨Z334,Z1210,(R Z2378 u126 126),Z3760⟩,⟨Z545,Z1557,Z2647,Z3910⟩,⟨Z785,(R u100 Z1846 100),(R u57 Z3010 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1047 u5 5),(R Z2221 u123 123),Z3546⟩,⟨(R u65 Z418 65),(R u121 (R u89 Z1280 89) 121),Z2430,Z3792⟩,⟨(R Z596 u92 92),Z1586,(R u101 Z2729 101),Z3930⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3112 57) 62),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4148,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),(R u124 Z2261 124),Z3618⟩,⟨Z470,(R (R Z1392 u92 92) u123 123),Z2474,Z3854⟩,⟨Z696,(R (R Z1653 u92 92) u94 94),Z2798,Z3954⟩,⟨Z895,(R u101 Z1932 101),(R (R Z3258 u123 123) u125 125),Z4040⟩⟩,⟨⟨Z287,(R u71 Z1169 71),(R u62 Z2332 62),Z3708⟩,⟨Z489,(R (R Z1497 u94 94) u125 125),(R (R Z2589 u113 113) u122 122),Z3885⟩,⟨(R u71 Z739 71),(R Z1735 u36 36),(R u56 Z2862 56),Z3974⟩,⟨Z922,Z2011,Z3328,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R (R Z2166 u105 105) u122 122),Z3436⟩,⟨(R u7 Z343 7),Z1222,Z2383,Z3764⟩,⟨Z549,Z1566,(R u56 Z2660 56),Z3918⟩,⟨Z795,(R u100 Z1859 100),(R u57 Z3014 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z2227,Z3568⟩,⟨(R u89 (R u65 Z430 65) 89),(R u30 Z1305 30),Z2437,Z3824⟩,⟨Z618,Z1595,(R u56 Z2754 56),Z3940⟩,⟨Z866,(R u101 Z1892 101),(R u62 (R u30 Z3167 30) 62),Z4024⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R Z1128 u94 94),(R u124 (R u100 Z2266 100) 124),Z3641⟩,⟨Z477,Z1399,(R u57 Z2490 57),Z3873⟩,⟨(R Z703 u94 94),(R (R Z1658 u92 92) u94 94),Z2806,Z3961⟩,⟨Z902,(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125),Z4044⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1175 71),(R u62 Z2341 62),Z3715⟩,⟨Z496,(R u30 Z1506 30),Z2594,Z3897⟩,⟨(R u71 Z748 71),(R u100 Z1753 100),(R (R u56 Z2880 56) u64 64),Z3981⟩,⟨Z935,(R u100 Z2055 100),Z3339,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,Z996,Z2170,Z3477⟩,⟨(R u71 Z365 71),(R u121 (R u89 Z1265 89) 121),Z2392,Z3780⟩,⟨Z568,Z1574,(R u124 (R u100 Z2681 100) 124),Z3922⟩,⟨Z800,(R u100 Z1866 100),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4008⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,Z1103,(R u124 Z2252 124),Z3574⟩,⟨Z450,Z1341,Z2446,Z3828⟩,⟨Z635,Z1605,(R u62 (R u56 Z2764 56) 62),Z3944⟩,⟨Z877,(R u101 Z1899 101),Z3231,Z4028⟩⟩,⟨⟨(R u100 Z183 100),(R u7 Z1139 7),(R u37 Z2278 37),Z3661⟩,⟨Z481,Z1406,Z2541,Z3877⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2813 56),Z3965⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),(R u124 Z3309 124),Z4051⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1191 56),(R u62 Z2346 62),Z3721⟩,⟨Z503,(R u62 (R u30 Z1513 30) 62),Z2616,Z3902⟩,⟨Z758,Z1757,(R (R u56 Z2885 56) u64 64),Z3985⟩,⟨Z952,(R u57 Z2074 57),Z3372,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1020 u92 92),Z2195,Z3515⟩,⟨Z386,(R u121 (R u89 Z1274 89) 121),Z2414,Z3786⟩,⟨Z572,Z1582,(R u124 Z2688 124),Z3926⟩,⟨Z806,(R u100 Z1870 100),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4141,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1112,(R u124 (R u100 Z2257 100) 124),Z3579⟩,⟨Z456,(R Z1362 u25 25),(R Z2460 u64 64),Z3833⟩,⟨Z680,(R Z1631 u64 64),(R u62 (R u56 Z2768 56) 62),Z3950⟩,⟨Z882,(R u37 Z1906 37),(R Z3235 u64 64),Z4035⟩⟩,⟨⟨Z188,(R u7 Z1149 7),(R u101 Z2317 101),Z3670⟩,⟨Z485,(R u89 Z1484 89),(R Z2565 u58 58),Z3881⟩,⟨(R u7 Z723 7),Z1712,Z2850,Z3970⟩,⟨Z910,(R u101 (R u71 Z1988 71) 101),Z3319,Z4056⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1201 56),Z2368,Z3756⟩,⟨Z535,(R u62 (R u30 Z1519 30) 62),(R (R Z2642 u113 113) u123 123),Z3906⟩,⟨Z771,(R Z1787 u36 36),(R u57 Z2923 57),Z3990⟩,⟨Z967,Z2132,Z3385,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,(R Z2143 u58 58),Z3432⟩,⟨(R u7 Z339 7),Z1213,(R Z2379 u126 126),Z3761⟩,⟨Z546,Z1558,(R u56 Z2648 56),Z3912⟩,⟨Z787,(R u100 Z1852 100),(R u57 Z3011 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u5 5),(R (R Z2222 u105 105) u123 123),Z3563⟩,⟨(R u89 (R u65 Z421 65) 89),Z1288,Z2432,Z3795⟩,⟨(R Z597 u92 92),Z1588,(R u101 Z2736 101),Z3937⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),(R u57 Z3116 57),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),(R u124 (R u100 Z2263 100) 124),Z3620⟩,⟨Z472,Z1395,Z2475,Z3861⟩,⟨(R Z699 u94 94),(R (R Z1654 u92 92) u94 94),(R (R Z2800 u120 120) u126 126),Z3955⟩,⟨Z897,(R u101 Z1933 101),(R (R Z3259 u123 123) u125 125),Z4041⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2333,Z3710⟩,⟨Z490,(R u30 Z1501 30),(R (R Z2591 u113 113) u122 122),Z3886⟩,⟨(R u71 Z740 71),(R u100 Z1749 100),(R u56 Z2863 56),Z3975⟩,⟨Z924,(R u56 Z2025 56),Z3333,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨(R u7 Z344 7),Z1225,Z2385,Z3775⟩,⟨Z552,Z1568,(R (R Z2671 u36 36) u60 60),Z3919⟩,⟨Z796,(R u100 Z1860 100),(R u57 Z3015 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2230,Z3569⟩,⟨Z440,(R (R Z1312 u25 25) u58 58),Z2439,Z3825⟩,⟨(R Z623 u5 5),Z1598,(R u62 (R u56 Z2755 56) 62),Z3941⟩,⟨Z868,(R u101 Z1895 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4025⟩⟩,⟨⟨(R Z163 u36 36),Z1129,(R u100 Z2267 100),Z3644⟩,⟨Z478,Z1400,(R u57 Z2493 57),Z3874⟩,⟨(R Z704 u94 94),Z1659,(R u56 Z2807 56),Z3962⟩,⟨Z903,(R u101 Z1939 101),(R u124 Z3296 124),Z4045⟩⟩,⟨⟨(R u7 Z316 7),Z1177,Z2342,Z3716⟩,⟨Z497,(R u62 (R u30 Z1507 30) 62),Z2601,Z3898⟩,⟨(R u71 Z749 71),(R u100 Z1754 100),(R (R u56 Z2881 56) u64 64),Z3982⟩,⟨Z944,(R Z2061 u120 120),Z3351,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),Z2191,Z3508⟩,⟨(R u71 Z366 71),(R u121 (R u89 Z1268 89) 121),Z2394,Z3782⟩,⟨Z569,Z1577,(R u124 Z2682 124),Z3923⟩,⟨Z801,(R u100 Z1867 100),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4009⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z1105,Z2253,Z3575⟩,⟨Z453,Z1347,Z2450,Z3829⟩,⟨(R Z651 u69 69),Z1606,(R u56 Z2765 56),Z3945⟩,⟨Z878,(R u101 Z1901 101),(R Z3232 u64 64),Z4029⟩⟩,⟨⟨Z184,(R u7 Z1143 7),Z2299,Z3663⟩,⟨Z482,Z1408,Z2557,Z3878⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2815 56),Z3966⟩,⟨Z907,(R u37 (R u7 Z1971 7) 37),(R (R Z3314 u120 120) u126 126),Z4052⟩⟩,⟨⟨(R u71 Z321 71),Z1194,(R u62 Z2348 62),Z3722⟩,⟨Z523,(R u62 (R u30 Z1515 30) 62),Z2618,Z3903⟩,⟨Z759,Z1758,(R u57 Z2919 57),Z3986⟩,⟨Z958,(R u57 Z2076 57),Z3373,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1021 u92 92),(R (R Z2217 u105 105) u123 123),Z3519⟩,⟨(R u1 Z389 1),(R u121 (R u89 Z1276 89) 121),Z2418,Z3787⟩,⟨Z583,Z1583,(R u100 Z2689 100),Z3927⟩,⟨Z808,(R u37 Z1873 37),(R u62 (R u57 Z3106 57) 62),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1114,(R u100 Z2258 100),Z3610⟩,⟨Z460,(R Z1363 u25 25),(R Z2461 u64 64),Z3835⟩,⟨Z682,Z1641,(R u62 Z2770 62),Z3951⟩,⟨Z884,(R u37 Z1908 37),(R Z3236 u64 64),Z4036⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3689⟩,⟨Z486,(R u89 Z1485 89),(R Z2566 u58 58),Z3882⟩,⟨(R u7 Z725 7),Z1729,(R Z2853 u120 120),Z3971⟩,⟨Z914,(R u101 (R u71 Z1997 71) 101),Z3321,Z4057⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1202 56),Z2370,Z3757⟩,⟨Z540,(R u62 (R u30 Z1520 30) 62),(R (R Z2644 u113 113) u123 123),Z3907⟩,⟨Z776,(R Z1788 u36 36),(R u57 Z2924 57),Z3991⟩,⟨Z969,Z2135,Z3386,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z975,Z2156,Z3433⟩,⟨(R u7 Z340 7),Z1219,(R Z2381 u126 126),Z3762⟩,⟨Z547,Z1559,Z2651,Z3913⟩,⟨Z790,(R u100 Z1853 100),(R u57 Z3012 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,Z2223,Z3564⟩,⟨(R u65 Z424 65),(R u30 Z1299 30),Z2435,Z3801⟩,⟨(R Z598 u92 92),Z1589,(R u101 Z2742 101),Z3938⟩,⟨Z864,(R u101 Z1890 101),(R u57 Z3117 57),Z4021⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,(R Z1126 u94 94),(R u100 Z2264 100),Z3632⟩,⟨Z473,Z1396,Z2482,Z3866⟩,⟨(R Z701 u94 94),(R (R Z1655 u92 92) u94 94),(R (R Z2801 u120 120) u126 126),Z3959⟩,⟨Z899,(R u101 Z1934 101),(R (R Z3260 u123 123) u125 125),Z4042⟩⟩,⟨⟨Z293,(R u71 Z1172 71),(R u62 Z2335 62),Z3712⟩,⟨Z492,(R u30 Z1502 30),(R (R Z2592 u113 113) u122 122),Z3895⟩,⟨(R u71 Z742 71),(R u100 Z1750 100),(R u56 Z2869 56),Z3979⟩,⟨Z926,(R u56 Z2031 56),Z3335,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,Z994,(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨Z360,(R Z1231 u120 120),Z2388,Z3776⟩,⟨Z555,Z1571,(R u124 Z2675 124),Z3920⟩,⟨Z797,(R u100 Z1863 100),(R u124 Z3095 124),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,Z2236,Z3570⟩,⟨Z443,(R u89 Z1322 89),Z2440,Z3826⟩,⟨Z628,Z1600,(R u62 Z2758 62),Z3942⟩,⟨Z873,(R u101 Z1896 101),Z3211,Z4026⟩⟩,⟨⟨(R Z164 u36 36),(R u7 Z1135 7),(R u124 Z2268 124),Z3645⟩,⟨Z479,Z1402,(R u57 Z2497 57),Z3875⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),(R u56 Z2808 56),Z3963⟩,⟨Z904,(R u101 Z1940 101),(R u124 Z3297 124),Z4049⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1182,(R u62 Z2343 62),Z3718⟩,⟨Z499,(R u62 (R u30 Z1509 30) 62),Z2613,Z3899⟩,⟨(R u71 Z751 71),Z1755,(R (R u56 Z2883 56) u64 64),Z3983⟩,⟨Z945,(R u57 Z2067 57),Z3352,Z4070⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R Z1018 u92 92),Z2193,Z3509⟩,⟨(R u71 Z367 71),(R u121 (R u89 Z1270 89) 121),Z2401,Z3783⟩,⟨Z570,Z1580,(R u100 Z2683 100),Z3924⟩,⟨Z803,(R u100 Z1868 100),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1106,(R u124 Z2255 124),Z3577⟩,⟨Z454,Z1358,(R Z2456 u64 64),Z3830⟩,⟨Z652,(R u30 Z1608 30),(R u56 Z2766 56),Z3947⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),(R Z3233 u64 64),Z4033⟩⟩,⟨⟨(R u100 Z186 100),(R u7 Z1146 7),(R u101 Z2304 101),Z3665⟩,⟨Z483,Z1411,(R Z2562 u58 58),Z3879⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),Z2832,Z3967⟩,⟨Z908,(R u37 (R u7 Z1973 7) 37),Z3317,Z4054⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1195 56),Z2359,Z3724⟩,⟨Z525,(R u62 (R u30 Z1516 30) 62),Z2619,Z3904⟩,⟨Z765,Z1763,(R u57 Z2920 57),Z3988⟩,⟨Z964,Z2117,Z3382,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1022 u92 92),(R (R Z2219 u105 105) u123 123),Z3534⟩,⟨(R Z410 u25 25),(R u121 (R u89 Z1277 89) 121),Z2420,Z3789⟩,⟨(R Z593 u92 92),Z1584,(R u124 (R u100 Z2693 100) 124),Z3928⟩,⟨(R u1 Z827 1),(R u37 Z1879 37),(R u62 (R u57 Z3110 57) 62),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1118,(R u124 Z2259 124),Z3613⟩,⟨Z467,(R Z1364 u25 25),Z2464,Z3837⟩,⟨Z683,Z1642,(R u62 Z2771 62),Z3952⟩,⟨Z891,(R u37 Z1910 37),Z3237,Z4037⟩⟩,⟨⟨(R Z272 u5 5),(R u71 Z1165 71),Z2329,Z3696⟩,⟨Z487,Z1487,(R Z2567 u58 58),Z3883⟩,⟨(R u71 Z733 71),Z1732,(R Z2855 u120 120),Z3972⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3322,Z4058⟩⟩,⟨⟨(R u71 Z332 71),Z1203,Z2373,Z3758⟩,⟨Z541,Z1553,(R Z2645 u123 123),Z3908⟩,⟨Z777,(R u100 Z1799 100),(R u57 Z2926 57),Z3992⟩,⟨Z970,(R Z2138 u58 58),Z3390,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R (R Z2164 u105 105) u122 122),Z3434⟩,⟨(R u7 Z341 7),Z1220,Z2382,Z3763⟩,⟨Z548,Z1560,(R u56 Z2654 56),Z3914⟩,⟨Z794,(R u100 Z1854 100),(R u57 Z3013 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,Z2224,Z3566⟩,⟨(R u89 (R u65 Z427 65) 89),(R u30 Z1300 30),Z2436,Z3823⟩,⟨Z606,Z1594,Z2753,Z3939⟩,⟨Z865,(R u101 Z1891 101),(R u57 Z3118 57),Z4023⟩⟩,⟨⟨⟨Z155,Z4157,Z155,Z155⟩,(R Z1127 u94 94),(R u124 Z2265 124),Z3633⟩,⟨Z476,Z1397,Z2486,Z3868⟩,⟨(R Z702 u94 94),(R Z1656 u94 94),(R (R Z2805 u120 120) u126 126),Z3960⟩,⟨Z901,(R u101 Z1936 101),(R Z3262 u123 123),Z4043⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1174 71),Z2340,Z3713⟩,⟨Z493,(R u62 (R u30 Z1504 30) 62),(R Z2593 u122 122),Z3896⟩,⟨(R u71 Z745 71),(R u100 Z1752 100),(R u56 Z2875 56),Z3980⟩,⟨Z932,(R Z2033 u36 36),Z3337,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,(R Z2169 u122 122),Z3449⟩,⟨(R u71 Z362 71),(R Z1232 u120 120),Z2389,Z3778⟩,⟨Z558,Z1572,(R u100 Z2676 100),Z3921⟩,⟨Z798,(R u100 Z1865 100),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1099,(R u100 Z2251 100),Z3572⟩,⟨Z444,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2444,Z3827⟩,⟨Z631,Z1603,Z2760,Z3943⟩,⟨Z876,(R u101 Z1898 101),Z3225,Z4027⟩⟩,⟨⟨(R u100 Z182 100),(R u7 Z1137 7),(R u124 (R u100 Z2269 100) 124),Z3651⟩,⟨Z480,Z1405,(R u57 Z2499 57),Z3876⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56),Z3964⟩,⟨Z905,Z1958,Z3300,Z4050⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z1189 56),(R u62 Z2345 62),Z3719⟩,⟨Z500,(R u62 (R u30 Z1510 30) 62),Z2615,Z3900⟩,⟨Z754,Z1756,(R (R u56 Z2884 56) u64 64),Z3984⟩,⟨Z948,(R u57 Z2070 57),Z3353,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,Z2194,Z3512⟩,⟨(R u71 Z368 71),(R u121 (R u89 Z1271 89) 121),Z2408,Z3784⟩,⟨Z571,Z1581,(R u124 (R u100 Z2687 100) 124),Z3925⟩,⟨Z804,(R u100 Z1869 100),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,Z2256,Z3578⟩,⟨Z455,Z1359,(R Z2458 u64 64),Z3832⟩,⟨Z679,(R u30 Z1609 30),(R u62 (R u56 Z2767 56) 62),Z3949⟩,⟨Z880,Z1905,(R Z3234 u64 64),Z4034⟩⟩,⟨⟨(R u100 Z187 100),(R u7 Z1148 7),(R u101 Z2311 101),Z3668⟩,⟨Z484,Z1447,(R Z2563 u58 58),Z3880⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),Z2843,Z3969⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),Z3318,Z4055⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1200 56),Z2362,Z3739⟩,⟨Z529,(R u62 (R u30 Z1518 30) 62),(R (R Z2641 u113 113) u123 123),Z3905⟩,⟨Z769,Z1765,(R u57 Z2921 57),Z3989⟩,⟨Z966,Z2126,Z3384,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1044 u5 5),(R (R Z2220 u105 105) u123 123),Z3545⟩,⟨(R u65 Z415 65),(R u121 (R u89 Z1279 89) 121),Z2427,Z3791⟩,⟨(R Z595 u92 92),Z1585,Z2722,Z3929⟩,⟨(R Z833 u25 25),(R u37 Z1880 37),(R u62 (R u57 Z3111 57) 62),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4147,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,(R u100 Z2260 100),Z3614⟩,⟨Z469,(R Z1365 u25 25),Z2473,Z3841⟩,⟨Z691,Z1652,Z2786,Z3953⟩,⟨Z892,(R u37 Z1911 37),Z3246,Z4039⟩⟩,⟨⟨Z285,(R u71 Z1167 71),Z2330,Z3707⟩,⟨Z488,(R u89 Z1490 89),(R (R Z2588 u113 113) u122 122),Z3884⟩,⟨(R u71 Z736 71),(R Z1734 u36 36),(R Z2856 u120 120),Z3973⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z3327,Z4059⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1209,(R Z2376 u126 126),Z3759⟩,⟨Z543,Z1554,(R (R Z2646 u113 113) u123 123),Z3909⟩,⟨Z778,Z1817,(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3993⟩,⟨Z971,(R Z2140 u58 58),Z3399,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
