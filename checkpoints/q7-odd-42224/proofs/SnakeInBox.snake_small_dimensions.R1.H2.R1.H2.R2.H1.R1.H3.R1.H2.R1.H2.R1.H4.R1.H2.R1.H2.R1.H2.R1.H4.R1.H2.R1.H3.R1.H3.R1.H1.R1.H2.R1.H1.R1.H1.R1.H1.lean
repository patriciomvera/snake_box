import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2482298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 68723570810909) (lf 139103053652125)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (lf 56627600613411) (lf 110514274869385) (lf 13060772241828668530722)) (node (node (lf 117108257235077) (lf 3277151) (lf 117108257235077) (lf 117108257235077)) (lf 2213825486369090469900) (lf 14698569875) (lf 860201)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 1466515) (lf 119311441764505) (lf 69826438291503))) (node (node (node (lf 13221568645) (lf 563017030879117372) (lf 13221568645) (lf 13221568645)) (lf 15235063971) (lf 17114325151) (lf 12913288357382577635358)) (node (node (lf 11879587985) (lf 3277089) (lf 11879587985) (lf 11879587985)) (lf 26940786663433) (lf 1925325) (lf 486445941139210276)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (lf 1062944631225090188) (lf 121510330785941) (lf 7449960491)) (node (lf 86322065875085) (lf 828761849185206420) (lf 8255168603) (lf 60480387940400))) (node (node (node (lf 9740205152083120300036) (lf 572022031244836926) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 29139809902597) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 10403111059) (lf 3326269) (lf 10403111059) (lf 10403111059)) (lf 8560118005452542083208) (lf 13758931085) (lf 4353927054535982596134)) (node (node (lf 84122774184073) (lf 126455112319016) (lf 84122774184073) (lf 84122774184073)) (lf 11745452199) (lf 135804653084887) (lf 59930565189677)) (node (lf 4228128799) (lf 12416622761) (lf 53332555816989) (lf 2023635))) (node (node (node (lf 24740957888517) (lf 17249042656) (lf 24740957888517) (lf 24740957888517)) (lf 125905692598437) (lf 179227241136199) (lf 141302345441489)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (lf 129204227498147) (lf 123709085556881) (lf 7047274597)) (node (node (lf 17044376608787) (lf 1638472) (lf 17044376608787) (lf 17044376608787)) (lf 97318524526761) (lf 53332287348761) (lf 139104127590605)) (node (lf 14966579351) (lf 138001528610971) (lf 105181121517887267174711324) (lf 17114783975)))) (node (node (node (node (lf 1335429) (lf 17114816747) (lf 1335429) (lf 1335429)) (lf 725166411895472272) (lf 11658900734476825231388) (lf 1826911)) (node (node (lf 3288473609) (lf 3178773) (lf 3288473609) (lf 3288473609)) (lf 96218610196643) (lf 128107668906181) (lf 15772475619)) (node (node (lf 117110136348821) (lf 3228003) (lf 117110136348821) (lf 117110136348821)) (lf 97318390292645) (lf 51132995624981) (lf 128108608659625)) (node (lf 18143888236565) (lf 33538661834789) (lf 123709622493385) (lf 140203773452463))) (node (node (node (lf 13221666949) (lf 141304224653533) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (lf 468396903785332744) (lf 5436448837) (lf 130307766132933)) (node (node (lf 14429659287) (lf 109961363914776) (lf 14429659287) (lf 14429659287)) (lf 4228259887) (lf 990910679573217476) (lf 15906726115)) (node (lf 121506840682645) (lf 12819308711) (lf 14832853203) (lf 974947))) (node (node (node (lf 92919001325701) (lf 141304358887615) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 117111747289221) (lf 436900847076180000)) (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (lf 32438747504683) (lf 8707854109071898083468) (lf 131407277777095)) (node (node (lf 119307817394327) (lf 102266661453876) (lf 119307817394327) (lf 119307817394327)) (lf 16040452263) (lf 9076798002144061571270) (lf 7315693613)) (node (lf 4228112407) (lf 101716906541208) (lf 53332555767885) (lf 2056371))) (node (node (node (lf 95117487743109) (lf 3227907) (lf 95117487743109) (lf 95117487743109)) (lf 99517413499013) (lf 15436792007) (lf 8302034753247350751392)) (node (node (lf 46732801122309) (lf 3293515) (lf 46732801122309) (lf 46732801122309)) (lf 129205167055019) (lf 1728595) (lf 7047274569)) (node (node (lf 10404224882845128286226) (lf 1867876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1466419) (lf 53332287332425) (lf 1135037413930598604)) (node (lf 18144022470681) (lf 1126004372998078618) (lf 139103053766869) (lf 2023655)))) (node (node (node (node (lf 1409359877) (lf 16846119099) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 1432179320012783646) (lf 69825498701911)) (node (node (lf 5436219409) (lf 3326231) (lf 5436219409) (lf 5436219409)) (lf 127005338443943) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 130303739125925) (lf 414379549934633028) (lf 128108541542568)) (node (lf 51129505521685) (lf 32988906012692) (lf 1008925627905638600) (lf 139654017630382))) (node (node (node (lf 22541666164741) (lf 139105000063196) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902627) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (lf 101716705222823) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 963857191877664914) (lf 98966515908636) (lf 963857191877664914) (lf 963857191877664914)) (lf 7449468971) (lf 990910679573102740) (lf 16040943787)) (node (lf 8117288054694580748428) (lf 12013854871) (lf 16846151899) (lf 1007699))) (node (node (node (lf 110511187435657) (lf 9445881521099734106302) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552483) (lf 954875284611965060) (lf 123710025212065)) (node (node (lf 29139004465171) (lf 3195205) (lf 29139004465171) (lf 29139004465171)) (lf 58827831861283) (lf 6510223437) (lf 9076870068535266394310)) (node (node (lf 119309428072601) (lf 125356405981236) (lf 119309428072601) (lf 119309428072601)) (lf 26941189365801) (lf 9076798002144061472918) (lf 68726792429645)) (node (lf 10805829787) (lf 67624059232283) (lf 53332555702301) (lf 1126035161941164210))) (node (node (node (lf 95118293049477) (lf 3326211) (lf 95118293049477) (lf 95118293049477)) (lf 6641602578041397330052) (lf 44535120437257) (lf 9445746396616225063072)) (node (node (lf 117108257235091) (lf 3244369) (lf 117108257235091) (lf 117108257235091)) (lf 1053944579064430763) (lf 6107619411) (lf 57731273269289)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 3959840803) (lf 48933972287513) (lf 7449960551)) (node (lf 53328528777241) (lf 33539064504365) (lf 139103322218709) (lf 8389615723)))) (node (node (node (node (lf 4630683653) (lf 68726792364093) (lf 4630683653) (lf 4630683653)) (lf 3615787041520735256611) (lf 17114325179) (lf 69825364451359)) (node (node (lf 14026940557) (lf 3326235) (lf 14026940557) (lf 14026940557)) (lf 15503581351) (lf 745549) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 792728653582860428) (lf 414379549934518292) (lf 7449976939)) (node (lf 2213753419977885646860) (lf 99517816152213) (lf 1794139) (lf 7315529777))) (node (node (node (lf 40134926016521) (lf 572024230805094494) (lf 40134926016521) (lf 40134926016521)) (lf 55528894275619) (lf 11953940565911115702276) (lf 1144036915530088606)) (node (node (lf 10134659219) (lf 3195197) (lf 10134659219) (lf 10134659219)) (lf 128105521225897) (lf 14832771277) (lf 61029808365639)) (node (node (lf 396334361072549908) (lf 102265856147496) (lf 396334361072549908) (lf 396334361072549908)) (lf 11879702699) (lf 4353854988144777773078) (lf 7315742821)) (node (lf 990879889489035404) (lf 1107989974287270038) (lf 9224371956933029675162) (lf 679987))) (node (node (node (lf 900803498022609028) (lf 9408965512754617893054) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692565667) (lf 1630279) (lf 141302345490593)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 96218878664867) (lf 6510223377) (lf 9076870068535266164902)) (node (node (lf 7969822186296669536392) (lf 123157785346106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3288703017) (lf 5973401685) (lf 110016824868412175078228012)) (node (lf 10671579287) (lf 4501284810151336165402) (lf 68725718556701) (lf 974935))) (node (node (node (lf 385041) (lf 3326217) (lf 385041) (lf 385041)) (lf 8412526040113556504708) (lf 3837319128084159971336) (lf 6778806307)) (node (node (lf 86321931657349) (lf 3244381) (lf 86321931657349) (lf 86321931657349)) (lf 33538393350181) (lf 14698586323) (lf 7047258185)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 12148170915) (lf 6510288921) (lf 7449927727)) (node (lf 10625756950164884652048) (lf 68723570860077) (lf 139103322218653) (lf 8523833435))))) (node (node (node (node (node (lf 286739) (lf 16980599019) (lf 286739) (lf 286739)) (lf 123705863938201) (lf 68723570745373) (lf 9298167940976811344076)) (node (node (lf 11678236816) (lf 3260687) (lf 11678236816) (lf 11678236816)) (lf 56628003282983) (lf 128107132035271) (lf 15504023779)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 3984766962290204688420) (lf 981902380739747986) (lf 7047028777)) (node (node (lf 981886983952629915) (lf 126459138850916) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550824099) (lf 123709622509769) (lf 13503584176538450182190))) (node (node (node (lf 11074117765) (lf 68726725247036) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 1144019321196232862) (lf 123710025195735)) (node (node (lf 14027071633) (lf 3326241) (lf 14027071633) (lf 14027071633)) (lf 26940786647049) (lf 1925339) (lf 130307497681093)) (node (node (lf 10268893331) (lf 98966247473176) (lf 10268893331) (lf 10268893331)) (lf 1062946280693858444) (lf 117112149942421) (lf 7181459499)) (node (lf 121506572230805) (lf 99517749035156) (lf 6376087579) (lf 60480119504944))) (node (node (node (lf 84122371432581) (lf 141304358985951) (lf 84122371432581) (lf 84122371432581)) (lf 55528894308389) (lf 117111478853765) (lf 53332689952801)) (node (node (lf 14161207443) (lf 3211583) (lf 14161207443) (lf 14161207443)) (lf 8560118009301034123400) (lf 15906611405) (lf 4353900032388126785574)) (node (node (lf 101715094462613) (lf 138549740404776) (lf 101715094462613) (lf 101715094462613)) (lf 12819226795) (lf 122610110881943) (lf 68726792478765)) (node (lf 6375612447) (lf 12416622745) (lf 68725718605909) (lf 2023603))) (node (node (node (lf 42334217805837) (lf 3162371) (lf 42334217805837) (lf 42334217805837)) (lf 99517145063557) (lf 127008023060679) (lf 141302345441441)) (node (node (lf 29139004465157) (lf 3195211) (lf 29139004465157) (lf 29139004465157)) (lf 129205167038635) (lf 123709085524113) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 1736788) (lf 32437539397651) (lf 32437539397651)) (lf 97318390276241) (lf 5973401673) (lf 139104127590573)) (node (lf 14966841503) (lf 138001260044443) (lf 123709890978005) (lf 17114783959)))) (node (node (node (node (lf 1335443) (lf 17114816731) (lf 1335443) (lf 1335443)) (lf 1008894837821505680) (lf 1564735) (lf 53332690034775)) (node (node (lf 5435957257) (lf 3211543) (lf 5435957257) (lf 5435957257)) (lf 11342766243) (lf 128107668971721) (lf 15504007331)) (node (node (lf 117110136283269) (lf 3260771) (lf 117110136283269) (lf 117110136283269)) (lf 97318390292621) (lf 46734814781461) (lf 128108608430249)) (node (lf 51129505521691) (lf 29140480991253) (lf 123709622493337) (lf 139654017663206))) (node (node (node (lf 13221798021) (lf 1153060609606910172) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (lf 468400752277372936) (lf 6241787981) (lf 130307497435301)) (node (node (lf 10671546515) (lf 116558433779736) (lf 10671546515) (lf 10671546515)) (lf 7449485359) (lf 990910679573217428) (lf 16846266603)) (node (lf 121506840682637) (lf 12819308695) (lf 16846135515) (lf 974931))) (node (node (node (lf 110511187370117) (lf 141304358756543) (lf 110511187370117) (lf 110511187370117)) (lf 55528357404677) (lf 125907840311429) (lf 436900846807679008)) (node (node (lf 15944596496403) (lf 3326271) (lf 15944596496403) (lf 15944596496403)) (lf 32438613270563) (lf 1712209) (lf 131407277777063)) (node (node (lf 101715094446217) (lf 1474612) (lf 101715094446217) (lf 101715094446217)) (lf 16040583343) (lf 8191327264458147414166) (lf 8389501005)) (node (lf 6375596055) (lf 1531963) (lf 68725987057749) (lf 1859795))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 125906229502117) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 129205167022243) (lf 5839167571) (lf 7047274537)) (node (node (lf 10404368998033204142098) (lf 1884262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857203) (lf 6510288981) (lf 1067481769849749676)) (node (lf 53328528793629) (lf 1126004372998013082) (lf 121510733455517) (lf 2023639)))) (node (node (node (node (lf 2483101701) (lf 2072701) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 1432213954964602910) (lf 53332690001951)) (node (node (lf 9731940489) (lf 3162395) (lf 9731940489) (lf 9731940489)) (lf 15503532199) (lf 8560262138234951729288) (lf 59930162520133)) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (lf 130303739125901) (lf 414379549934632980) (lf 128108541313192)) (node (lf 51131384602653) (lf 29140413874196) (lf 1008925627905638552) (lf 7449976913))) (node (node (node (lf 40134925950981) (lf 140754468831452) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969251) (lf 55531042021381) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3309867) (lf 3422740499) (lf 3422740499)) (lf 101716168335497) (lf 7315628109) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 1277980) (lf 1253401) (lf 1253401)) (lf 4228243495) (lf 1761367) (lf 15772442795)) (node (lf 990879889489084564) (lf 12819161239) (lf 14967070875) (lf 1007667))) (node (node (node (lf 110512261177481) (lf 9445881521099733975230) (lf 110512261177481) (lf 110512261177481)) (lf 99517145063587) (lf 1026932878649892996) (lf 141302345490649)) (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (lf 10994520702001000833058) (lf 6510223433) (lf 9076870068535266394278)) (node (node (lf 6789122479188201341064) (lf 1523770) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3288719405) (lf 9076798001593970114710) (lf 68726792429613)) (node (lf 10805829783) (lf 2287666513556575436826) (lf 68725987057693) (lf 2023543))) (node (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113757855906) (lf 3837319128084159971396) (lf 1859683)) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (lf 1053944579064422562) (lf 5839151123) (lf 860261)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 3959840787) (lf 5973385241) (lf 8523735147)) (node (lf 53328528777233) (lf 33539064504349) (lf 123709890928797) (lf 8389615707)))) (node (node (node (node (lf 4630814725) (lf 68727664902236) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 10805715081) (lf 3178785) (lf 10805715081) (lf 10805715081)) (lf 1035923583082487970) (lf 876635) (lf 486445941139456068)) (node (node (lf 1252017190694215698) (lf 3342703) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1062946280693907620) (lf 121510599237843) (lf 7315742819)) (node (lf 88521223397525) (lf 101716973625493) (lf 6376104027) (lf 60480388137040))) (node (node (node (lf 40134926082057) (lf 572024230805094462) (lf 40134926082057) (lf 40134926082057)) (lf 29140078370853) (lf 117111747322053) (lf 1843297)) (node (node (lf 10403094675) (lf 3244349) (lf 10403094675) (lf 10403094675)) (lf 6789194545579406164104) (lf 15906513101) (lf 61029808365607)) (node (node (lf 396330512580509704) (lf 1376296) (lf 396330512580509704) (lf 396330512580509704)) (lf 11879702695) (lf 4353827965996922093590) (lf 8389501035)) (node (lf 1302559) (lf 1107986675349635222) (lf 1810525) (lf 549504032302579762))) (node (node (node (lf 900812294115631236) (lf 141304359002337) (lf 900812294115631236) (lf 900812294115631236)) (lf 125906229436579) (lf 56630687899719) (lf 141302345474265)) (node (node (lf 46731190542357) (lf 3260743) (lf 46731190542357) (lf 46731190542357)) (lf 102816082665643) (lf 12396644407632368042000) (lf 9076870067985174806694)) (node (node (lf 7969822190145161576584) (lf 125356808634426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3288702993) (lf 48934106603545) (lf 139104127639781)) (node (lf 12819095707) (lf 4501275802401721630746) (lf 68725718491165) (lf 8523800679))) (node (node (node (lf 148437157003280) (lf 3178765) (lf 148437157003280) (lf 148437157003280)) (lf 8412526040113757855876) (lf 3837319128084159954952) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 26941055082509) (lf 14295916691) (lf 7047258153)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (lf 12148170899) (lf 5973286937) (lf 8523735087)) (node (lf 88521357631641) (lf 68723570860061) (lf 139103053717709) (lf 8523833403))))) (node (node (node (node (node (lf 141839281831940) (lf 16980599003) (lf 141839281831940) (lf 141839281831940)) (lf 123705863938193) (lf 11658617006051033448476) (lf 8265136760400524181660)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (lf 1324083581899038754) (lf 128107668906183) (lf 15772459235)) (node (node (lf 99516339626117) (lf 3162467) (lf 99516339626117) (lf 99516339626117)) (lf 3984712917445207425036) (lf 1744981) (lf 7047028777)) (node (node (lf 981886983952621714) (lf 138553901154406) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824083) (lf 123709622509721) (lf 140203773485287))) (node (node (node (lf 13221601413) (lf 141304224768237) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 1613893) (lf 140202833862875)) (node (node (lf 14027202705) (lf 3178789) (lf 14027202705) (lf 14027202705)) (lf 468400752277372964) (lf 15705260236) (lf 130307497681061)) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (lf 1433647) (lf 121510599237829) (lf 4501501009324950700074)) (node (lf 121506572230797) (lf 101167217803412) (lf 4501428942933745877018) (lf 59380607877168))) (node (node (node (lf 92918464454789) (lf 141304358953183) (lf 92918464454789) (lf 92918464454789)) (lf 55528088969221) (lf 125907571875973) (lf 53332555735073)) (node (node (lf 14161240211) (lf 3244351) (lf 14161240211) (lf 14161240211)) (lf 8560118009301034107016) (lf 14832738445) (lf 4353927054535982366758)) (node (node (lf 119307280507029) (lf 102266124582956) (lf 119307280507029) (lf 119307280507029)) (lf 16040452267) (lf 122609976631495) (lf 8389501029)) (node (lf 2080595991) (lf 12416524441) (lf 51133398294557) (lf 2056419))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125906229469349) (lf 14362935495) (lf 141302345375905)) (node (node (lf 46731190509573) (lf 3244363) (lf 46731190509573) (lf 46731190509573)) (lf 102816082649251) (lf 114912656949392) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 1753174) (lf 50031738724379) (lf 50031738724379)) (lf 97318457409680) (lf 48934106505241) (lf 130307497500845)) (node (lf 8191210140627843104918) (lf 855786745484361882) (lf 139103322218715) (lf 2089207)))) (node (node (node (node (lf 10872832132) (lf 17114816699) (lf 10872832132) (lf 10872832132)) (lf 1008894837821472912) (lf 69823216705583) (lf 69825498701915)) (node (node (lf 3288604689) (lf 3227927) (lf 3288604689) (lf 3288604689)) (lf 127004935774371) (lf 8560262142083443769540) (lf 15772442787)) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130304007577771) (lf 48933972254741) (lf 128108474212521)) (node (lf 18143888187405) (lf 33538661720085) (lf 119311307448473) (lf 131407344877742))) (node (node (node (lf 7231862348606289805445) (lf 140754468946156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 46734143692805) (lf 140202833862815)) (node (node (lf 1812111379) (lf 3326247) (lf 1812111379) (lf 1812111379)) (lf 468400752277356552) (lf 7315529805) (lf 1062977070778040516)) (node (node (lf 14429642899) (lf 117657945423896) (lf 14429642899) (lf 14429642899)) (lf 3154468903) (lf 972894631594852500) (lf 15906726059)) (node (lf 121506572181645) (lf 16577454265) (lf 14832853147) (lf 974899))) (node (node (node (lf 110512261111941) (lf 140204578693311) (lf 110512261111941) (lf 110512261111941)) (lf 55528894275589) (lf 125908377182341) (lf 436899747296051232)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (lf 58827831877675) (lf 53331750395977) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 109963242962996) (lf 119309428007061) (lf 119309428007061)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 8389500973)) (node (lf 6375858207) (lf 34638710399019) (lf 53332555767837) (lf 1859763))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 125905692565637) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 86321931657363) (lf 3178833) (lf 86321931657363) (lf 86321931657363)) (lf 837765199746654370) (lf 6107603027) (lf 7047274569)) (node (node (lf 10404369013426501156891) (lf 2064508) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187619) (lf 53332287332377) (lf 1135037413930401964)) (node (lf 53328528793625) (lf 1126002723126591642) (lf 139103053766813) (lf 2056315)))) (node (node (node (node (lf 4630585349) (lf 68727732019293) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 12819325103) (lf 69825498701855)) (node (node (lf 10805715085) (lf 3195163) (lf 10805715085) (lf 10805715085)) (lf 11745419427) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 17044108140563) (lf 3211631) (lf 17044108140563) (lf 17044108140563)) (lf 130304007577765) (lf 396363501956268052) (lf 128108407095464)) (node (lf 51129237020685) (lf 270245118056103956) (lf 977398781112287384) (lf 7449976881))) (node (node (node (lf 22541666230281) (lf 2089087) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338083) (lf 11953868503918762827780) (lf 1008928926708973726)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (lf 128105521160357) (lf 3984911095072614285324) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 7449468967) (lf 52232641372183) (lf 9224444023324234498218)) (node (lf 990879889489084556) (lf 855785096216887446) (lf 14698569883) (lf 811091))) (node (node (node (lf 110512261243017) (lf 9445881521099197104318) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130211) (lf 1026937276696404100) (lf 123710025179297)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 10994736874783114616866) (lf 53331750363153) (lf 8781695141208057757862)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3288719401) (lf 1777753) (lf 59930162339885)) (node (lf 12819112095) (lf 4501284810151336230954) (lf 68725718556749) (lf 1040503))) (node (node (node (lf 918828891648401540) (lf 3178761) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412490009117514285188) (lf 3837283095438648967176) (lf 6913040483)) (node (node (lf 117108525670547) (lf 3342675) (lf 117108525670547) (lf 117108525670547)) (lf 1417261) (lf 12470404365078758055954) (lf 7047258185)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 1482931) (lf 6510288969) (lf 7449960495)) (node (lf 53328528744465) (lf 68723570860085) (lf 139103322218701) (lf 8389615675)))) (node (node (node (node (lf 10000343173) (lf 68727664902204) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 140200551866527) (lf 12913153249393756520478)) (node (node (lf 11879456905) (lf 3211553) (lf 11879456905) (lf 11879456905)) (lf 1384489) (lf 181426532859980) (lf 486445941139456036)) (node (node (lf 1252047977422454807) (lf 3252619) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 8707655931444491223180) (lf 119311307530437) (lf 7315742763)) (node (lf 88521223397517) (lf 101167217918116) (lf 6241869907) (lf 60480388137008))) (node (node (node (lf 9740061028098951421956) (lf 572024230804963390) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 24741763391493) (lf 125907840344261) (lf 53332690051161)) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (lf 8560118009301034123428) (lf 14832738501) (lf 56631493189671)) (node (node (lf 396334361072549896) (lf 109962437656616) (lf 396334361072549896) (lf 396334361072549896)) (lf 12819243183) (lf 4353854988144777674774) (lf 7315742765)) (node (lf 2214846491) (lf 1107989974287171734) (lf 53332555817045) (lf 2056439))) (node (node (node (lf 1155085) (lf 17249059068) (lf 1155085) (lf 1155085)) (lf 99517413531813) (lf 179226167279687) (lf 141302345474257)) (node (node (lf 29138736029701) (lf 3293511) (lf 29138736029701) (lf 29138736029701)) (lf 129204361732267) (lf 123709085556937) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 126456320278586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3288670225) (lf 53332287348809) (lf 130307900350637)) (node (lf 14966579355) (lf 4501284809600976371738) (lf 105180088500219139439820828) (lf 8523800663))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (lf 1368103) (lf 119310502125765) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3211615) (lf 117108525703317) (lf 117108525703317)) (lf 59927477755949) (lf 14698602707) (lf 57731139051561)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 1532083) (lf 123709622509781) (lf 69826438324327)) (node (lf 123705863954589) (lf 33538661785629) (lf 121510330736797) (lf 8255266875))))) (node (node (node (node (node (lf 1204357) (lf 16980598971) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 11658900734477227884572) (lf 9298154428528259072156)) (node (node (lf 2214731785) (lf 3326223) (lf 2214731785) (lf 2214731785)) (lf 1324114368627269666) (lf 128106595147913) (lf 15369789603)) (node (node (lf 117108525670533) (lf 3195235) (lf 117108525670533) (lf 117108525670533)) (lf 3984766962290204639244) (lf 51132995625029) (lf 128108608659657)) (node (lf 1286173) (lf 1482805) (lf 119311441666201) (lf 140203773485231))) (node (node (node (lf 11074183301) (lf 141304224768221) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 7674638256168252833928) (lf 3211559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3837138962656239321096) (lf 1679437) (lf 125909316706469)) (node (node (lf 10671562903) (lf 1245208) (lf 10671562903) (lf 10671562903)) (lf 3288719399) (lf 121510330671253) (lf 16040960235)) (node (lf 88521223348365) (lf 12819308723) (lf 14967087323) (lf 1007735))) (node (node (node (lf 110510650499205) (lf 141304358887647) (lf 110510650499205) (lf 110510650499205)) (lf 29140078338053) (lf 125908377247941) (lf 436900847076180048)) (node (node (lf 7748434236364146507923) (lf 3277119) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1400875) (lf 15906480269) (lf 128108608643271)) (node (node (lf 101715631349911) (lf 1409068) (lf 101715631349911) (lf 101715631349911)) (lf 12819226791) (lf 118211661586583) (lf 7315693645)) (node (lf 6375596059) (lf 101716973658265) (lf 68725718605853) (lf 2056403))) (node (node (node (lf 86321394720901) (lf 3195139) (lf 86321394720901) (lf 86321394720901)) (lf 125905424130181) (lf 15436677319) (lf 9445746397716005191888)) (node (node (lf 46732801187861) (lf 3260747) (lf 46732801187861) (lf 46732801187861)) (lf 129204361715875) (lf 123159329734800) (lf 860263)) (node (node (lf 50031738740763) (lf 1835104) (lf 50031738740763) (lf 50031738740763)) (lf 97318457376912) (lf 5973401625) (lf 139104127393965)) (node (lf 1318945) (lf 1126004372998078634) (lf 123709890977949) (lf 16577781975)))) (node (node (node (node (lf 1089541) (lf 16846250171) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 69823216705567) (lf 53332690034719)) (node (node (lf 5436088337) (lf 3277079) (lf 5436088337) (lf 5436088337)) (lf 11745435815) (lf 7969930299079227113608) (lf 1053968771944571042)) (node (node (lf 7822230218758660702340) (lf 3342691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 95119232770189) (lf 51132995510293) (lf 128108541542600)) (node (lf 33537319477269) (lf 32988906012708) (lf 123709622395033) (lf 139654017663150))) (node (node (node (lf 1122313) (lf 140754468946140) (lf 1122313) (lf 1122313)) (lf 24741763391523) (lf 55530236715013) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (lf 128104447402149) (lf 6241755205) (lf 1062977070778040484)) (node (node (lf 14429708439) (lf 138548666662936) (lf 14429708439) (lf 14429708439)) (lf 4228243499) (lf 990909030104334484) (lf 16040943843)) (node (lf 720662262378037388) (lf 12819259559) (lf 14967070931) (lf 1007715))) (node (node (node (lf 92919001391241) (lf 9445881521099734106334) (lf 92919001391241) (lf 92919001391241)) (lf 88255274378863047984037892) (lf 1026937276964864197) (lf 141302345490653)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (lf 32438747488291) (lf 5436448841) (lf 131407143297191)) (node (node (lf 101715631349897) (lf 116560312827956) (lf 101715631349897) (lf 101715631349897)) (lf 1450033) (lf 9076770979996205891734) (lf 7315497005)) (node (lf 3468267126628559306774) (lf 67624059232299) (lf 68725987057741) (lf 1728691))) (node (node (node (lf 112711552868493) (lf 3293443) (lf 112711552868493) (lf 112711552868493)) (lf 125906229436549) (lf 57729796874309) (lf 9445746397715736690848)) (node (node (lf 99516071190675) (lf 3211601) (lf 99516071190675) (lf 99516071190675)) (lf 1053937981860438178) (lf 5704933395) (lf 7047274537)) (node (node (lf 87421711769747) (lf 2080894) (lf 87421711769747) (lf 87421711769747)) (lf 3557187603) (lf 5973385289) (lf 1957999)) (node (lf 18143888220177) (lf 9224227823600260169882) (lf 123709890928845) (lf 8523849851)))) (node (node (node (node (lf 2483200005) (lf 68727731888189) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 12819325087) (lf 69825364451415)) (node (node (lf 11879456909) (lf 3244315) (lf 11879456909) (lf 11879456909)) (lf 15503515811) (lf 8560262142083443753096) (lf 55531981545509)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 130303739076749) (lf 414377900465750036) (lf 1925227)) (node (lf 51131384569877) (lf 32988905898004) (lf 1008925627905540248) (lf 7449747505))) (node (node (node (lf 40133852274697) (lf 69826438225983) (lf 40133852274697) (lf 40133852274697)) (lf 55528357404707) (lf 11953940561512800755716) (lf 1144037465621479582)) (node (node (lf 3025491222364862709779) (lf 3178813) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 128104447385737) (lf 14027432133) (lf 1892455)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 7449600047) (lf 4353854988144777773126) (lf 1941613)) (node (lf 990878240020267148) (lf 1107989974287270054) (lf 16846119067) (lf 811059))) (node (node (node (lf 756688309946753156) (lf 9445881518900173848766) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517413499043) (lf 1026937276964839556) (lf 141302345490641)) (node (node (lf 15944596496389) (lf 3211591) (lf 15944596496389) (lf 15944596496389)) (lf 10994736881380318601250) (lf 5436416017) (lf 9076843046387410583718)) (node (node (lf 7969822190145161576596) (lf 117660227125306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 26941055115281) (lf 53332287348821) (lf 68726792233005)) (node (lf 14966595743) (lf 4501284810151336230938) (lf 51132995575837) (lf 974951))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (lf 8412526037914533249156) (lf 3837319124235667931144) (lf 7181475939)) (node (node (lf 117110136283283) (lf 3195229) (lf 117110136283283) (lf 117110136283283)) (lf 26941055131685) (lf 14430150867) (lf 7047258153)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 12550840499) (lf 53332287234073) (lf 8523735143)) (node (lf 10625473221738958618640) (lf 33539064438813) (lf 123709890863261) (lf 8523833451)))) (node (node (node (node (lf 11074084997) (lf 68727664771132) (lf 11074084997) (lf 11074084997)) (lf 12013838499) (lf 17114325167) (lf 12913288357932669026334)) (node (node (lf 14026940553) (lf 3244321) (lf 14026940553) (lf 14026940553)) (lf 26940786663461) (lf 1794253) (lf 468429893160960036)) (node (node (lf 1252047977422446610) (lf 3187075) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1062946280693907596) (lf 121510330785989) (lf 7449960547)) (node (lf 121506840682651) (lf 101167217918100) (lf 6241869851) (lf 495455339618631728))) (node (node (node (lf 9740205143287027277828) (lf 572024230268092478) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528357437477) (lf 112713432342661) (lf 53332690051153)) (node (node (lf 14161191059) (lf 3309885) (lf 14161191059) (lf 14161191059)) (lf 8560081976655523119240) (lf 15906480325) (lf 4353927054535982596166)) (node (node (lf 396334361072533512) (lf 125355600674856) (lf 396334361072533512) (lf 396334361072533512)) (lf 16040468655) (lf 119311441748167) (lf 68726792478821)) (node (lf 2214846487) (lf 1107989973884518550) (lf 68725987057755) (lf 2023651))) (node (node (node (lf 24740957921293) (lf 17249059040) (lf 24740957921293) (lf 24740957921293)) (lf 95119098552453) (lf 179227241021511) (lf 141302345474209)) (node (node (lf 46730922074117) (lf 3342663) (lf 46730922074117) (lf 46730922074117)) (lf 102815948431523) (lf 114912724066449) (lf 7047274597)) (node (node (lf 1269787) (lf 139650460008506) (lf 1269787) (lf 1269787)) (lf 11215841098488869093392) (lf 6510288983) (lf 139104127639725)) (node (lf 12819095703) (lf 105015911211163) (lf 105181121531399715726917660) (lf 7986798679))) (node (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (lf 25841275035683) (lf 128106595147973) (lf 7181459491)) (node (node (lf 99516071190661) (lf 3244383) (lf 99516071190661) (lf 99516071190661)) (lf 59927477723173) (lf 14430134419) (lf 860233)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1466531) (lf 119311441764553) (lf 69826438324271)) (node (lf 123705863954585) (lf 68723570810925) (lf 139103053717661) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2482298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c00248d3923a234a5c4c0e101ce07da5c3c4d30f452e1638386d09707044c29d4b819046206c1c68ae096ff153c2a884fd0c6d2df60738b4f969e0e425bdc5ff16f314bc29884f70b2d2dde3fa8b758ba6207a475c8eb09392dce1bb83a296e3090c37b82ac96df1cdc4184b6d8bfe14aa159c3b905660efa5b5c5e90b712da62f985890a612d9e26a847894330eec1dc834714312d961fa8a2a96c714b43e783a296c30e843e7852c96bf038409f4b5d8f7a0eda410c7b310412d6e02a849296b319ec33e899c96af172c2894b558f62144a5a9c3f513612c762158b1c96a30e4c5a7c7b90a252d363048552969709f415548b5851627721afc35f116a01ea5a4c577164d2c2e2bb8b0a968f0fcc1c84b4590fe01ea5a1c45b168319d435f4b3f82060e7a59ec109073d2cee400896e967301cc1904b3780f623b448f887c966b0a4c1db4b138dc22c4a599c5cd0a252cc625d84b910652cbe2758512965b09ac1d14b2b89821aca594c0db16152c9e269864c964b04b41dd4b238f920e72590c8e509392c7e2758510963b19d434d4b1b8252153a58cc42b0dea1a82573c0c115cd2c5e0738b158b9a2c3a589c6750e921a72588c69f0f6a1452587c56908561462586c12907712c2e0f88b049613109428c4b078ae22c1601d813e96071f1438686ae960304a41e283b895ff08b41c94afd8e121aba57dc0e10a292be6073839095ef03841c94af58642057c16383da9493163c5244ab1948e200c3e38ab095e70fc41c84af185160eda577c4470d652bb611e82ac91cf23ec436c49d10da239a575c07306452ba61a0822305e52b9e0ec818495cb00ec2bd813a95c711143584ae18f5e1a7256fc3f106d626da56ecabb04ce0b0435786b1097e008422849bf83fe26fa56dc70315b3134c23c4ad782520eea56ac6830fce118c38386d691c31f743f78a5690f71a743d7881c80cb134426c849d00ca238448f887a957f17a455f427b81c20e5a139c273001209ea569c3ff071d2b46261872d09492b3e2d68180959b0ddc1ce4acb9106245c4634ac98e8a2072563c26705812b160eb88898142020a075c00501d6218c48f8888958709b4560c25900192afe27c852e957b1a0c22087070d612aee133844d0d612ae6116838e956f13e42944ab58d0a1ab2559c1010a592ac64d2843b0a512abe050833f0105219643288e109392ab609484630a9d2aae3bb8611107d2aa633a869c954f24844334aa589b21e92551c4690e161192550c7ef10392a7e393878f06960d141f34a9d88c628bc3e586d695371c6438f869a953307742d98636952f13ac29c4a9581c215c4420c3910f72145241fc8410f4e20fa549c7fb07a92a463d687b310792a3e39b831e951b1ecc40f4a8b94e22a260418a8782e2105c1f44a7185b629c2533c2db14cd2a162dd852e950711043564a818eee1e6a53fc36b072529f63f583b894f7118c2a94a7985b6020a53bc17513cd29d634386ae94e7238c24e4a71882a0f9a537c265074129b639183dc94d7106c20e808294d318a43f1885294b305c40d08a590105299e0b8808294cb094415d4a638f8e1532530c2df07d9297e07e8a5d8bfe13dc2954a5b86fa05c420b8a2894b30d8418c4a578c2220f251fc3e907da075451f4a5586c2020a529c41907712946147841507690c0618083070e3a0b5a527c7cb0a552936079839e9497080c4b34a4989ba19c2523c803100a1292522c5cb0c99290e147808294830e141c1800c947f0d0c0414a3d84aa0b0251dc6830d5928e612b83a2946f09ac51ac7630d5d28ce12b839c94630a4c16048db922e236a517c4630fce153a516c7ef0ea62072515c7f5103d1b3e367885894530ee43de83e8944f11043584a2592d6288e507896894430a2c1bf83ba943f0dd41ce43bd8f860ef250ec28b06fe0ed250dc33d143307540414a178e921e9250ac3fd072d284e129839c942325ac507c6750dc21a7a506c3790739282e27c852a9413125424984b708ad281e416883310062692502c7cb0d0e27b42964a0389d61452500c7e30a992256490889493ff0dec077839e93fb1d244fdc6f30d41278e4a589e312c527e6274851493ef1d8c41649f58b1a03c40ac49f38b9a15ac28c49f18f9220c24f7c3c7129527b6078800c93d713ac4f4c5590a29279e27d80c693cb216c4b348b1922e22c24f1c1030b1a05624f0c3c71275277e03d849d10fe248447149dd876e0eec0ef81308a3b1f2c28e86b093b717cc29549d98bfe20ba4ebc4f70a9d27560af83d693a7201c3e849d18d061c2436949cf8eee1e724e6c25b04de00324e5c5ff106127262fb85e7094925ce2b38972938f13dc2a449c58e6e20724e1c0f109f614aa4e0c5d9103d26fe1038082937b01ec020887d123e21d24ddc1090745221e46f887380f621cc44349b98ba619224dbc23b071d26d621285149367090c1c749b186d60e424d7c323063e087417949ad8a021f424d5c007001609d24d4c00500f6219c490887e90d70014434c86b10d1269e1b5838e934b17a44d1c5fb0949268606483a2933f10c44cec005093a266e434891d11c926663fa881c932f05e41f648b590fa247c45a4995840a07f40414993885614424c8c5ed0c0212924c7c4d10ba219324c6c5c10c1619224c5c55f0af224b24c4c4410a51261e37986e71305) (ReplayFast.packedGroup 6 0xf7e090892701c2068c2828387180224cc1ef8a671525300e09683b894cf0df455c8a67114a01cc18784a502f20f92533cbcf17ea299a600c0e1080217645c943df8242249c07081a30a0a0e1c1ef8a9396a6254a1efc415082e020c03583df114b06e40da802702ea043a090c12112a62a4c431c89714963002127c005049e218c48f88a4952704844a98a93180324cc2ec8b64952704844a9889712ce2a4c5accb5916ca2be62ea85c307ea0dac1c880e901aa142457c4b598fa61f543ec87d712de25944b581290b0a18a4500854b0f9e1f1c367c6cf077d2be61fa87f506d61eec40e838f042a1c6c4ce4a938242254c5b2840b0242254c1fa87f5034627545d8896f0faa17542e183f50fea0dac564839101d203542848a930f760e3c109872316b2300a4eac40b12a601ac1b58391019227540d8412182422fec1be8a4b040207ec2e58a8b01061fb4408880f05b612940398af8824304845fdc93311c717645fd487f8ad6259c20c8415082e217460080828243068c409887f12ce238c55c812117ea06d40dc817102f22ffc252880d0976217460248e38346105420b808300d6238c5c683df0e6e0324076822d1586303e4b48c0d8de6302e34e8c098f6e0e4a43fc1a30b9615ac604812117ea06d40dc817917fe21a43f6887f12d1302620a8417010601ac5c683df01922f42603c0a5099129660bc830d10d225a4121893b06c629625fcc5cb16ae1ec440d87370e761d2c1908bf905b624ec1b1808297eb01cc5fa4a6794ce06e40da831902f205d4396810f094a007425d80a6979f0c6c575832305be0b8c038800d094a29040ba881107d10c2e039830b00e22f3a602c6710cda161431c4c03800a1a0443888cd121d30062aa856f0ce2138c4b04bff81da03e40068a4117970b7c1f341218242238c5e5807300e20c3c5e74bcb979606d2471c06b171a0c7c07680f911c52fd60388313179f29041f583e702f22f12533c1b514ce0c62090c32300d60482568c80f07cd0486191831b15d601c416d82df05c62904041800d094a05c407681210a02031a53cc2e10455225e2e58b6490d31d943ae84a490af05ac0028869112d0f7e0da83df0631068e42b81a3128d272630485488b571fac09783b8898b16ac2d388528613130c262831e834b15cc18441a3834616ec5fd89328347068c4e48ad1034629e419e89c90b762f3c03581a506fa203c171841907da25bc0ba8bc30e6e1d141908bdd958625a25e7c5bb0106105c0d24bcd80aa057253cc1a3139229e4568cad11572254a568c5bb16c92ae61be880f05c60f9a53cc1a30bce16ec53c873715a22f0c4b784191762254c035836b07ea2ae418c4bc38fde206a53cc5bb1786069243fc745103512e60708390861303845a841a38b76068c0d2cb6512a5068e4098505034625bc3ea87ef06fa259c2dd881b0e6e1d143a5873b12d2069425c895f0c0612f42628607033e0f941f483090f8a1aca303c34f0fde15ac40d874512d21cec3a587371742181c4b0887f12761c045fc80c9071a06bc1568175005e2b0c016832111c70b7c006487f86c20d8c1308b0317b9181e1a7856b0dfe134c5fa86470f460c8435a86150c1a1ddc3bd82db093a25ac471870912420d9c43f808500f512e63f7840b082a105c5c7883b01061854306877b010a277a0d2c9670b76204c28281a312de1fbc2b587d510361d144b4873706fa2f3c0d2895f0c0613145758bcd045a29e20d2c7370fde102c20a84171076020c3c9806b148a079c5e641a386fa203420c83e707d22a2c4af82df15a2067c0d181a502ea180c00684bd0972181c184809d0059181e303832294f32d4453c80e1124d181e00f860697fb13b43dd4bfb8802039c5c94bd997b20ab25fccb510a2609041188bf789de13b44ce461b8c36185c4ef4bc393920b8c4078bc3063d2fd62b7822d16a203240d78175158625a437c842b17e72f042884bf188b22b6a5f7c6870d652f965f2807a97db191c236853697d7044c5724be98d061f9c36d4be780f607dc5f2c87d123e226a5e6c1af064605d45614a79835608040fd8a79063d2be65e6831e8aa3100457c454b8a961f042a84be38f6a144a5f0c7e708c615425efc0e10a252f76041817107d60fa41858a41035e003c0648b510a2614643d884ed10361a6425884370e762f6e43288ce97b300bc0aa4bd78e0e1ab25eac0c916112b2e565807a9107245c4414bd3903608b439b832297a308b45a843eb87d61f241f24bcf8b7603240d68b510a2608b43d88323179b1cdc40d4bcb94ce0c7a4afc5ab0b5a0fa24acc95912be18444ab4607814e13140358606979310045be4bc789d615642884bc5901e12925e1c071034a29041f64bc18f6a142c34f4bbf824a15325dec26117771a0c3584bb982262a5a5dbc3b9076e049c52145a98b52169c2a44bb5897a12e42464bb38f9e15324bbc9770e0a1bb44a04977927a1bbc4bb4bb1883e10840414ba98252056a42bc5bb1751215642b87bd10a92ebe0af81ae975b1ec42884bab89d614ea5d4c3ff17452e9e26987a4974b0ffc54689b6958f01345634ba38e9a208a5d0c7ef103d2e7e08986090a992e763f587d097371cc41774b998ade2c425cbc25105be0c625cac2df04552e4e5468390972313c43058536971f1fbc41e4b8d80d608040dc4b8b923e)) (q (ReplayFast.packedGroup 6 0x145264fcc8f0d423276218890a99372d14468886709de144c28a85c9086d3266212802c992f09a41d24c958e8e2c82649c7770fb620e2648c0bb021d323e39c86770d39323627685bd0a25322e3b987390f393226207883c97af10f45eb4c878ce61a72642c02304e9320e34e82a50ce609f43694c81810201f41b34c7f90061d6c4184c7d97b610d263dc40b18bd31e6419882f0e6e273c59d4c7789d6319263ac23b188131ce22c876f0da131c633a86e50d3931be3b0875b094931b611f869c98d71c9c3c64c69876e0eec0ef8c67817204c2632c56d01b62cca631c347053531863fd8a5698bf1fec4314c5d84d60e7262dc0d501d226725d3c3590e922e9a62cc42b0d3d315e2de85c911d531563b7879c98a713542668c4498a31dcc4854c4f88b211ca52bc7dd14ad218e3ed8862989b21bc46c845e989719d43614c498dfa10ac5884c4784421f42622c60d0c2a277a621c03503ea04fa620c03b0e060ab261fc2cb0cfa086261ec5cd0c9130ee1ab805f060d30e64018c37900a30d63b084a4986713bc2894c318ece1d7c2524c2f8e922c62526c37b149930b626889de9857153427e84a490ff1bf443f4c29800a22cc16a4c27837206d40798184984b1cdc3d249a1845a2682611c82f1066200c402876709492b6e01d857715b53086480861c983f0d643d24c1d910e118260dc7e10f0a1b4260cc7c70a55305e3c286890e6930561be82df04a20a2c11587bf07760edc09384150106013c1b182ba8ed31da41914c1386fa0ed41dc87bd0fd20f9c16f829a95a30b7c56884a49823138c0534c0f902216e24b9c81102fa188c2dc492d925a25cc494492d8ac615ec4964c078af215d44944c058a9615343f3846698031a143e84bff86da0dbc4354bfb97ea0c2418f8bf9898214ba5fac4c3097e14ba5f6c81112220fa25eec171082e0faa5e8c37d083220341f34b6b808a029a593c6770f7529ce33c87ba9243208c40e85c70bb61fc459049138b5a2044489891f87060fb248ec7c70a59245e3e7852e922720440068911070a0fb236ac6d50f7e1b62488c17d0019243e17184a4921b15d45934903900a2daa466c34b17a121c646688709197233446548c1919a2302456c8cd1159228e46688a29133233444c4891919a224243cc8cd10f11276481849c80f7240c03d40059206001246ec90311b9221648b8884920b247448248a9923a22a2446c91d1119236648e88d891032484440490b924229ca433c92110cd2426490891091ef248447b48d19242234245cc921117123a648f88e890fb247c43e4907923e244a449c91f11251a064868680920b242434048f5921e1a02474c9050d01221648586809103241c34044f591ea13d224ec8e9093901ee442807a90fb21f403d486f910201ea002c86f000921c6438800497a32124393878e979f15745f64bb7878a2eda545c37d15152ca62b48b28979315645974b5f8ae62d7a54ec7e7153928a61be8a2896d713e45b54bbb8dc22aa2538c37d14e129461be8a5094730de451c4a678832299a519c37914652e6e1a28b9a96b71ddc5acc6750d812be65aa881e95eb10042ec8ba095971f9c23186d09337118c5ad489784621cec002899b112d220e441807a954f0014553888a952717645e44a678fca203442c4a5986de0db4120886a943720ec3ce83551435225e2e18896949313bc3dd4a1b90721e740e6835d13ab2b2c20848e58e122eea433c8670009229602282ba912f175424e487f885611da431c777107518e63cd87a50ee60d744ef4607893a1a04472891d12110c6e170831a8a83172c40d43e38fea0fd440e42b18b9615ac5a8412182422fea0cec7f5061504860ce8121070e0f8c49380e115260f94050837d1516181c3de81d314320efc15883c887cb028450d43e382420674050886303f6254c041837d1516105419d87bd076e051c1df419d833a2fea186caf503690c2e2e5881e833b0c2c4a983f506d6067444b896716b221fa185c19d1572068c090830b036a05e4252817102ea06e41be850510260e1c1f1810f00520f944b38607014a132418683e7101a21742a0460786fa020c545836106761ef42a1c3c9076d15061b180a5079219b433886390a8615041dc43e583460674090830b03720e1c0da81750a0a0f8c0878029114a249c55c8179094a0df42e583e5034a2a2c52c8c0687c704840d1819d061606d40b88ab902f212940ba81b9069e204c5ff880d07c621741f289671492258437f8c05099612ec3d28b390e8a2f721f2c80d12de068c0ce8121061606d41f18ab902f212940dc80c90b9615ac3038b51097e08b459c419d833a2fea1efc687045506760ce895307ea1fd40d183e507bd21fe25c892687bf254c1ef896e87cb27545d843df87ea1f5457c8ba0833b048419e840b0346204c20c841712de020c3ea887f10ba025c05281b901922e3c304866d12ce172c5e88bf88243048449380e11526299c0908927180224cc1ef80e106fa2f3c2e58967132a0b6c1f2819d02ea0c6418f8ac3045a1cdc6074bd38f6e1a725e7c121124e30044998a6715720df41ef81a5045a2f3c39b8bf506320b7c5e1896f101a0fa40bc81750336129400684bf005a026c5454a678242249c0708a9307be07540908927180224cc20c841512de020c4ca87ef012a259c2e58bd30349) (ReplayFast.packedGroup 6 0x7141eb83dd160e04fc01888310d7a1cdc46a88eb086e1c8464782a30f3901ee2b980030f561d6463285150a261f5c3ec87a70f5a1c0403d8723086610b41aa8cb880f715cc3808b3b070e0cb403d8355042901ee43e807b168a307445b88cf1192104c058843700762b62058cc8f0e7208cc11f886708120f541eb872101621e74151813a865b15cc3808c8d121623ac4328b451182233c38e8437065a191409c853511020f741eb82c9081122061aa8333066e0a9434c879c865b0d543d187a5066a1a6415240038ae632341c3800303da2c1c09c813f0392072c08a81c50062192c32485cd0b921c0419687b30f5e1ec43fe851511d621944608871119e10dc119869d0f321d241528409042e0f4a196c32d0f720f741eb86bd11d60b341688409000a22fa35ec8c110e20b2c204432d8a2a0b3c196837110d62e2c45d88cf086e323c39c823f08120f6415187210f390cb653687ba859f23ac4328871119e084e1b88a73086d000e2b98c8d16760e1c38086bd06aa0854001890b09a217243d284b10a31000e2b987010e3a0d5464688d700061ecc3d787b10a2a1d6439188eb10ca233c21b8213065a1e744388699059e09fc10c471d86aa00ec26982ab066a1e8a196c573191a1d6443288cf11d6230438083550a2a1c8c6328513086e084c3d1879d0c8a1a643a48139054a1024058832d06660f4a109c573191a1d6443288cf0a2a1c041aa8723086e23ac4608c650a260cdc3bc8331066a117c1528699047e1e94204863f0c8a0f4c29b85350271000e47e888b06aa1c042b98c8d000613ac2778621196a23ec0188212842b1dd45b7879c842715cc64688eb10ca233c46088990ae63234438827f05560a9401d8233086e27cc0b5821280070d5464685150eb2000c39182150f760dc44358b8b1642233c3ba87a30f3a134c39c8436842b0d5410a871c8e4700c400d82ac842b09fc10a82a480070d54001800106e61eec38ec71d0e3e1c6c3ce471d86aa219459088cf0e3a1e8c3ce84d30d2610da38ec3550ef20cd4482869705491af62b98c8d168a1af43d887fd0eb2242a35ec5731106223c4808b45112a01ec46488ab10fa233c45b8701191a1af444087230f720dc4289851518ca1d642098867003605ac485803105520ab409f828706b219143b884090f361c741ec47238ae61c0435e8c8d0e4613ac31088fb121632dc44a8573191a219c1688909165210dc4f9490982d6104c1ee48fb89a217243234723912a323463287bb0eb205ac485871f0e461c6c1ed879d06b21022440c00300020dcc55347598a2612bc28a45df90da23ec2ef418b831608f62b987d5006a04fc047808d00f21c043d282ab0f460ab438c8777042208f43dc83730a2a0a1c00d8867114d08f610887fb1102226c4848ca110ce006c11e851909661d6244dc8a7050d220610884ef0a2a1eec14386991102229a29acc8d0162047c4458895121605ac2e489f3095219320c5c5730faa23e43fd8835194a2d1465d818b02722c1c09f802f006214d41b8837310cd14d6441888f10fa233c5a287010ae6217c29a811f10ce2f244f58bfd196114d64b08113000613bc08b8cb30a2a1eec4b284250cea160c4b58463091e195c2a5418b8ae61f5447c87fb194a220c447890100f622ac43e889b168a1c040fc8165193a062c3db87b906e20dcc289851510ce175c00d842d0062242c65c82a902761dcc14388390a6a1afa0c5c5730faa1fec3808165193a25a447c8cc1170a219c018813b023e13ac5e487bb0bae062c0c9890b0e460f6a660c4ef1982330e0c9851282cb13b40b285c510ae16925c2c7d50ae6330c2758965023e18743f58ae5107225843b7877712d61a0c2318b849987144c3dd85d70cfe242a660c4ef02c6144c3dd83db0b8a175c391890a997f215c30e4cbd8816218a5fecc9d0cf22ff265dc835195f18ec42f449b893632bc070894a995f2cec6574cb990fa220c467888f086e000465bc031196b047c09d4caf92960dac56f83930486251c4b48c9b8ec620c2553c7010ae632345a2886f1966219c46c803b15ca134c23d847909de045c2138461195e1eea47cc7fb195a322409c485789da166c28946bd991a327224dc49b12951aee27685bd0c1a1692109c371045e084c20483da893715cc3ea87fb01c20dac1c8839307e608c412082431936215c03c8077006a04ec09f808d011e23a43dd85130a2a1aec257870508f20aac35e8287114e23dc440849b0bbd23a627584ef110b2a9c08f46bb8ae61f543dd85130a2a12bc21b88cf11a623e42ef849b0b3623a441c86ef0d760aaa42bc885160e04e46448ca51965168e2d1885699131fec0e58c88996721f45a288cf10ce13bc2898515196312bc21b48858ff632b40fc8be5113e2284206886b107613bc3c0877f110a1eea656c1c1038620f25f2cbe503f1326e2b987d501c20dac1c98243048208c46558c43195a2c1c6528c9a90af02c442b4caf8cf6242a656c0e10ae61f546218cab0ff60dac1c98241046232946468b4510ce13bc28985c90c82242c3b9883899530dc46544cab8ff618546444ca9846619e45e087ba994f0d64628873d0e9e242a628c7a50f3a13446284ca58ff610343bd883a993b32743dc837106e6328e28a843310cd32766508c8f193a2c42650c233048a219c27787bb0d2e))) (q (q (ReplayFast.packedGroup 6 0x1fd440e881b0baa0fe44a385c30c72172c4b383fb126606f40e2826b05a2062c0798105001a083c613835517ca31440df81c312de2b94165896112ca18a464f42d38cee322c3b9835505a61c9216ac2d512a5331e3f4868b052e1b4a16ac2d5124d3316219824516211da614382a685ab32843b48cb9129e33141fa836b0fea2b7c5a9838f16ca207406680dd046212cc002886b11662c842cf83db07ae0cbc16a4cc587ea1fd439d881c8cff08c4433461d8ae61f54652890b0cfe1872660c78510b132e665b8909129532de1fa894a996313b42884c8784d6062c06480f3020a2c2463cc6870019187648588fd11d6228c2b98c510faa277c0fc840d160e04e409f883d0062187427589eb022e0b3a31cc0c9019e037c287863904d6062a3b4cca10ed2258a4fcc34f0f3925c62bd897091cf1dcc41d45dd91ce17723b4c7f510261da4564881d103e1cdc3a685d90ae625a44a3885d126609ac0c580f3020a0034186c3790d0e32c427487b90fca0c343e88073123320243bac80b094919fe01a835d027e0844155808f0f461ddc44d463992d21c7463c41c58fea206c2e1842d13f207120dec7f5085a25a43a289f91036170c0de442d8baa1d2c40d42d186ba023c3d241c58ae604fc01a8031160e18e40e2849d1216219448c88d711de233c26d84370f361e9428a89eb06aa0a843d587b508ba1b0c3c141c58ae604fc01a8139160e10b41b8867f05a21c943ba81c510fa23b426d87a505460a8410c41c5839207141ee442d8ae604fc01a803102722c1c65b835519662b640e481c51716233c476843709b614543cd87b908591c8e3918436837b15cc38e8c2706aa0d745f281bf037a2b9409d803105461a7464786a10f6e1ea43da80b7059d18e62b987d5194a2c1c09f8c51006a256431c49f98fea1d1440d85cb0b86175438e89f9019e037c2878c798d3619dc4ce49f999721c7633c871c8ed30fec1fc85730fea204c4a3886110ba24cc31d87690d2209ac0c580c901e60414006820f0d0e1f94584881b13f2170c2ea8c27069e0d541ae8be50376070c0df8ae512c20b2c4b286290b0619a426584e30f362ec4041876f052a0b641a64c278ae61e943ce808f198206fc0de8ae50276136c0188cc496131cdc40c8b090d6527e62b9813f006a00c409c8113160e258431d881b0b86175465b835519662b64613887112ca23543148583086e27e42a6476987f2251c1fd87f5102625a43a2881b0b8617543b4818b045a09a412b869d191e2c64350800d0f521ed421980a9059d1da64b489330ae603240798105001a083c1bc8257073a32e463c834f06aa0d743b48be5037606fc041813b052a0b641518c87045531e663c87a50f3a023c66081bf037a2b9426d8cc591e221ac1b984ef016d33060fc8be5113a1dd44854cb98ae62c1c09c813f006200d465b835505461a7464786a10f521ed44ef8ad9059d32de3d2879d09b623c447788ed10d6242c08a877510f932d634187070d5d32c60c586b3194f03244da4ca1800624ea61bc82f106631fc61b4c9f8b0619aa53dc7e714f532763b886be984f046409c4aed80622bb23b4c07d00d606e4613839b093e128c3b44c8388ba1b0a63cc031048a0ab2108c2ad04220aaa628c7d511f1310e0f8813897fb0a1c1554b8580e6132259bc7750f39000e001896c9663323c64f874712152b662b980cf022a04e2553c7470e721a64475887109de033c28a4a738f3a1e9419a8959966e136a4a2c76f0e69000e0018962847b182441e4003924e000c2b9823d105e1f143de88011006201459d84a50faa20cc6118b310e6e1d844a2895b06b208fc3808c790f3a3104152869d12ba1dbc4aa827d0f6a320c36d845908c612144ab867112b214da498c357055907be01a81ef027d0b2e3ec8a96847b23ec11e80c901c2036c06780df059624c441981b9098e291c41742cb81921f543808ca5105e1f241d1822d15b20b2c01a82ac847b1f542b9870111f2329411e8a7310661cdc5538ad998462322553c87311e62d143fd87a50f3a01ec26d8773160e242c0b28be494e715cc38087d5194a23e411e8b45191a329c536cc23128d24261b584b8920b090c1c948fb967620ba464c359128d000e00189529103090c605471d84661a7235ec1c90271000e00189268a6b07cc326449b8f4a314426c8b4487ab095c57584a4865b1d642ef421790ce21ac5a287751641000e24d800301b6033c06f82170162032438083d5006a0d7419643d58faa329438080c907aa0d64165c7fb12660f540c581b9036608b402e802318820a944b082cb10ce229c5a28287081e218a165c22d05ea083c1658281001a09d4182896b02ee31fc39b868317ae129210bccbb042d0f5649983d5128e06e44188073148d10b639083dc882700ec15444098b7a192210bc0db01922cec38088310e6e0f541ac87a509b2085a1eac9330316251c18b81b8842f036c2b9870101be033c0648217026e0cb6156822d0315085e3808b3b10621cdc3d2879d09a21cdc1c38933031606e4116805d062e0a944a38335060a0c1c39086bd042e23ac43585bd10de0856307864883170dd41d140038936062c00180b10ae6310a001c003016327944b7407b895612a428c40038ae62cec1c38c8d00061eb43d387ab0a2a31943ac807b03da1c0409c81c9022a) (ReplayFast.packedGroup 6 0x1e7271cc77719c138de0268267058938d63f7886294270de45094e33820a00325cdcb9b10b138c6064842514050ef640383bc88af12fc22b4e2f88162aaa716c463092538ae2958e2981ee0032713c34305dd38963a28bba9c47185441e4e218e8a2f0a5adc7db16b5387e3a28540844b08946cf4e1d8cea1b7c3604797985a1e5c39241d983b204c2242c6d3090a1b6a70dc0fd0b1a14c270cc37f052e0eea70bc157003a056a70ac0090535384e5e983949c23008422b4e0f8bb23332706c007001609da04ec2bd013a0b02705c40112d938263f78b74964b0e045924e0784ce381612a800c877b0ddc1f443b5877a0ed23eec45b0fba184435f87af107122260e888888db31f9c38584630db1380e01d8577027d2d5e2e58b571bf21ec4584830a9c030d0c1a3822a9657131c5954a0d84b628326ffc501017616e26fec0e7179137ee2218b629bf32d5440d4df784860dbc06683929beb1fc439f881c9be71d4c1ff8df184921bcc6c14def8a2a37b63da869a9bd71a6455384ed0a2937a62e0860d0c91379e269864685a319dc1684de58eee1b026f1c12313e937862e984010e8a208a6c7c5d31afb100406c8b92951b10046ef8239049a2a341c880d110d624843a8873f1642171e2e38d8e951b10043d98a8d17fe35f26efc401072e0e3c06880e30f660db4546886b1afb20742e385db1af937765698ddb8f6620726ecc7370b7620ca6ebc18f032e19326eac5c10c1a191a6e9c60b179d2e662158b989ba314a42958c09884a0324604869e9b9f12c46e6cb8b119e10d25bec5cd16f928c61e28a3099cb118c6724dcb878a049c0ad4dc982ba074c0ac4dc786560c9c3604dc587761f3c500447588f611d42b184609b871edc4d94dc181a20e426dfc38f0f6e1a7a6dec23910d536ee21589ea9b73090c3504db78f6214e26dac08901161e926d9c015087133c62318cf09b63022c043864a9b5f0b5429b4dad82e616e26d5c0db17911d0e3f88743103936a60f6813c9b4f116c29e461f91fa187a6d2c1f5027935d62dd8d749b0f0e446c3881e9b4708b43584da186f2367e1bd800c9b3b19cc34d4d9b8ada172c3244d998b4e18da6cbc2331339276e08489da9b2b032409f4d93819e037c4334d918b7e363e3f9881e9b1b207c40e84b30b7e2c826c5c6130c16277a6c4c1130775361e06485bb0a5536165a2886f10ce2ffc06683909b072f4c1c74aa98e8a090c5544d81869221526bfcd550d3535f639f8b209af7028c2474d798dee090c1524d7781920e5a30bc6170fba1ddc41c4d75884a14ba6aec6eb1ab935ce39d87f1103935c63bd877313bd29661cb8a59072135be00e8027058135b626986e9150126e60f889b89ad721241a584229ad309f43624d67899a277a6b2c5bb1ac703245cf4d618072135c6ac4d5f8dd235763bc87a29ab702ac08d4d598dd2116c23c4d578dbe1f6c3bb8b4096b71b7c5ad4b438fba1ddc5a14d558f5e206a5b0c10316c1354e212869a9aa30dfc3f48297077d353e11683a29a9b134c3254d4b90c61ebc35f4b6f8bfe2dba2d5c54b0a9e2dfc3e781e30b55352612e839c9a8f0edc205883e9a5334a43564d3d8fee34f26a2c4eb0a6d325639c8c949a8710bc5ff4d4189ee14a269fc77710c620fc3fb8c449a7b1fe44ef4d3b80662ffc1c94d398f6a1afa69bc6890fa134d6080852d00420562699c5e90a5534c63fc88389a5f110c5594c2d89b230b2696c0d9161531c61218c709a5714e43d88a5698b716f42e48c5a9a5300ac2284d2788b61afa692c4d30e061e8a691c7490f3934860eb86349a3f20142f4882e9a3b1f1c4164d1b8b9a2cba68cc3591881345e401876a9a2b0de41e088b49a27098c0064d1184da0032687c6830dad34363e7852a9a1714bc35588309a1316342964d0791ae1172680c3411a013416126839297970e0c5e54d03870a05d41f44d0184460bba67fc79308e533f622e88d91641221e36086bf0506221a5cfc139173e1922443c88708b933ee2c587cf0be603f42954cf98a52035e295802908a500c601880d7027d33de06c8b4698a31d046284cf586ea0f0c1dd4cf389e213cc4ce4cf18fd604a44eb4cef85d608aa676c37f070200324d4c119022e26a2675c43511a221da674c10316e5339e2208ce30d61339631489c699c71f2c2964ce18fba184441c4c738fba14dc639883899bf15a428c8c8d19bb109c4ef4cdb8ea631b266cc42b0dfa335e34d87b50a2133563a6881c99a703245ab4cd1825a13fc5174a038ab6280a667c0f3074533362ad8b2e948b15b426c81f51489332e2b68b56891719b4245866a837b1c040de4cc98a020dec3e84cb98bb22be264fc4ef0a29314633b8c6c924701ac0dc41bd837a254a44bc71d133d06f665087f5037a3144495892306d60fd45a9838f16ca207406a80e9112d321e39d8b2098a332840de8cb912c506f60de8926984f06fc0e58648837b06f44b148d591aa10da524c37314912cde19a832b054927063fa83fb138118e634b87ba8c3b19dc34d430d95ca06fc58342d58f6a1b0a0e2c355166d06f665081c503790b46590867910d507162b987f50e8a1d344b48947038a207c1fd8c87126507163a689470e8a25a4135874b0e761cdc2b987f5103217642e585c31266062c06480f3020a1874006830d12dd06f665082d50ae6)) (q (ReplayFast.packedGroup 6 0x30243e3834b155a150a0a3c14b090e0e0c16f868b052e08ac12b87e917ba18f4765800914c2002c28187d1028e10541f08083036e080408741478fd20a5c0058d51076e051c098448785be00245308309033e3b1a0a5c2df1d960c7c3f482970d162514409863d001229840a5830918aa129440787271516331c36d8ec9090e3042764c00914c20b7c7658ecf051a052c18484a5063e1c9c38a8cc68297002453082df07061a2c14b822b04ae0a34765831f0fd22f745e8863d1d9e002c0da81b9021e35e420a83e101062a7c66386db02960eec09481411d9211920a5c14b0e2a3b2624180a69af31fa414b8d5102860eda62ac3090c05253e37b8745101e315439a494d929e1d1458c894c9393355c649845913913026407880d0f1d2fee19f878e95a303544334945928a0b7c5e8498391de136a4a2c00914c20b7c7658ecf05ea0e0c1e5896d12de25a440383e707da102c0ed8b97127630c418f834f07ca0cf41b380a50642095c37987d512da061c4a58243191e260c2528ad10d1a2512568c79d10761d1c3d987f9071e21b445e8406930718042648c09037118f64c1896d070624fc4a5800914c20b7c7658ecf1d920a3449d83831af22b443458bfb045608b418f87370e02102c35b8505030e3b343f787d517862e3c41d877b0ee6166c18f873712d23b6c6dc87b7095e0e4c4858b210bba006446b88d311c2311431e84351db311845b34ecd85be2f444b74d7987060b7c764868b17f608ac568828d1d9624fc0048a611d9e0c541f28ecd07c235e476c81b90b7617f476e8c1709493b764b78e219c4225a276cc68b001603f41e487e913ba13dc3e84d79930625b25fdcec9051a3b2c49d8383127e002453082df1d9e09f410d8319069e252c6bc896895a33b2414b8ad0972b03246054ad1870624fc0048a6105be3b2c7678ec90d162b442fe8bcb0f7a1f1c1468b951db22fea5cac3eb02e21ef45ca81b91db303f42a14b958f7a1f1c557819b0da6306429784890e290a361468b949d9300245308ec915a201cc16f83eb02e23b645cbcb9714ab0d8c52a4edb863e0c6439b822d0d393b267648ed98012298416f8ecb1d9e260c1c1893f1db13b267658b9706c60f9419e8ec91d993b46768896a9db324ec4b58ed112d93b5676a896e9daf201c4ec4ed59c6a25aa769c5f30cd13b464a58aa912d13b3e12c886906412bbe12c876515dd3b3616f800914c206d448f85fd09493b2e0048a6100e601ac252880f15153b260ed80829307002453088070bfe25066188830927f095c4dd46df8dbe1bdc37589828dbf24fc36f89409d8f247c2524ec58e8a1a82761c82d098620ba4f8c9f107452d9e01c8b669d8306cc0db809500e93afe1bb839e9d7b038c5ff4ebb8ec63ae6402883094c305e44088a4114c102760708d05013a0e4a75bc0df19893ad60678c329d671e4c3bd864d0c8e07d46224eb18ff2183441c87930c8d10be380803b18820aa45dd86a10e3a0d54217889b90ce226a757cd551bf21a74756c0c9045a0e92755c3f910393aa62fc88fa9d4f13a4289406580ca0c12752c44d122d3a8e13589ba9d431be474fc42b0ade37ba74ec25b07453a6e41e83371071247e407891e9d330b6c18c4e97902205e41f44e958b762f0a5dfc62909fe2efa749c883111e047a748c7511d1f173c4114e8d848208c44354e8b90f2237a744c6290b0a19aa743c07303692e561c1868b04a22e526e9ce4d0a5535760f186369a7305e46074aad8fd62ab2677c68d19dd34562e58ba0974f13c46e947038e062e9a0b2c7ff02c933de3ef8d3895531bac55446178ff2185a60ac00b1a29000e14e800295bb0f1460a4ad187062b42563cac715b92ab62c38aac96ef0fec5bb4c3f86aa35725a1c6df16852c761b58cf686e30dc461f431b8eba0c6a0bec81102f922961b188a48dc71b8c58e4e418e1a390271bc70d1c6d2c6e3f58b1a99df0e0c6774ccf86f6333a35dc7f90d752f5e3418bd685971564165497389fe25ca592c7eb1649398e3f58e62982f202460b4c1b8d12306a18dc259063530460358c10993b13b4277887119393a16111829a993b237c475845d19393a0e33a86e318b13a0607f8e7f84c60e8273ec2e307d939ee220852c9cf3134c37484729cef0e441c780e30cfd39d62f185ef094939ce217824d0d3d1e5e3cc87969c4f19d4371869c97db078c2d7863682fb05f41c2800b000e128c5f68e2707d939c6374845b1a7334e429d4d0f85261fa468748a584be229267ec6110c1a33f2563c70d158d39be3a483530f3939b62208ab58e1a2ad2735c10716f5343e3848d0e9cd31d6c4164deb884a11ca04ec2391bd5016604e80590581399e1be828f082a0eda732c6e90eee1f7258ac0db1629312e3718c4a916b002c45a4e6389fe04b42a94e6189aa192a72fc175036d39766fa8d8c9cb710a4217899c9cb30eec0ef83b69caf00a42284e5582262eaa392c80d08322142166c771059a1c92729c021057539463a482491775393e27d8d130f9e0e82689c2531a2539362fe85eb0949354e6a9852c9c9714b429584bd08a539260f885d30c99391e15e809d06c9391611683a09c870af400f82c2916b0dfc45a4af186fe2bc216ac2d50a7539060268445092138fe14983ba9c7b1d3455041d9805e1242060c0c103b138ee3bb87450dbe) (ReplayFast.packedGroup 6 0x306c317868b001a10fc252447d8a5611f4297417f8fa60ec43eb896b0fb2259427b8f2d12da20047a7896912ce15e43d6817f0de60e4406480dd01b2033449985ff14ba0e3c297857f047210944b0887109a6237c7a2417f92ce1f4c3eb896b0fb2259427b88011e9e25a414981330f521e9c3d68f4d12c2134c37f8f5110621cdc3d2869b0f361a741a784250ede08b417c8b79128e1d9c3af84a50c5e16e46ff885914ce057c0ed817f0816254c0d083dd058e0c627a8c5bb0bfe24340f889329e9f1c243418abb19da1f427a6c80109ee15fc231870b0db2152460d862f108e3b0c2524f4b895e11ca4bac6ff0de625d249ac505134a24d27a4c1b3036e074c04a820c9e8f13fc3e84f4588c211ca7a1c57d1e7a35027a0c06d03713cfe1fa838e950b1f1c5a98b6501922a1279ec44709493ce634387d09e27111c3b286b499cb17f478943b192761f643eb83b11e5a1f4c79c85550ae615ec4b5896512c633944b04f3987623cb4099838707923ce44b180e11e7a25b479f89610f5a1f4c572839102260fd44a98a5386fa294a79fc7d912ca160c3e986290fae25ac23185490f963ce44b180e11e0225a43838da29e7b3ce44b187d912ca18a43ea87ad0fa6200442d88530832254c25c8f3b87e63aa44994f398fb2259431487d712d61f4c27b857d138e280422c84630226258401d870515ca032406c89330be63c3423b4f3790b620042f8882e9e630a5c4ee43b192ce0ec479687ab12c624ec0708f311e6b332c4b64f3181c220047988f0112d13cc62bc80e10f561eb41c98bdf047616ec78ccc9b128d0ec649d83b10f523cc44b6896904861bec78c4f33888614c2798c3b112ce1f643eb8f2d070e1eb43e9896d12d6259434184f716de254c65b8b6516a60e3c2e785bf019a3a34781cd7316412dbe4068b6e9cd7041c2974b6f86fa1f421d8c93b076210be3eb896a87633cb41d88e6b100225a44b082431e020364066893316de10ba735c68302661f6440087d312ca13dc3e8837d06fe0e044a9800d089a2c747358932876324ec3eb896b1e5a3cbc2bf84f70fa6118c51789c70c5e3c0c40087d312d2090c78385fb094a1e1434486db07621f42781c46309ee3c0c38385fb18361292797c7d912c93cb63ea896e9e57072409e4f21819210947904f2982263c9e13e8f2588160ed2791c0c107d13b962b88ee49e4316ec2984f1f8f96147c3594f1d89ee3c0a716c5bf121510fe026843f1c593c6e0d781b90b5a061278cc7450d393c5e54c854c9e2b25b41ff894689bf011c21f84df092d3c4e08384490a613c46705893292bf257c2524f0f95721292786c4250a61008612f82bf0042007429840598e120162785c529005214aa02cc6831c0e2b1c02c4f098b621f42783c7ad0a563c1606483929e0715fc4c44f018f5a241277fc5bb10613bf63118efb8bce13f469c4ef58f523bd277cc0251656114277bc6f70d393bd63a486f718d93bce04d80569de308140dc4eef884a124a776c85f10653bae220853092fb1924255864a926b25f472689349dd3044c773c37d0775368e3d587ad01c22bec1c984251b453b962158afa9cf3116c73c4b018fd60df45804ee381161e8a29ac4d90a693b8601584529dbf039c2894edd9182101a76dc87111bd29861318a609dab033406e88709da31d345e14c5d86ee3172766c45b0a6d3b2e3a588229d9308b4763c4250d413af63a585db10450cbe1978c289c77065c0c78648968f0dac5a34cc783e21922661cebd072d31560c78cc2982303ec48f4c098f62324a5fdc80710612f767468b20972f096c1378b0d89f60032530c0ff0749287e33c82189303044c29e497b8ba6100c5d0495186ea0f0c1d0494f82460eea4a6c23b072d247e1ba83c3073d1e5e09483be8f171fac58646df84d62dca301c1751a060eac063454388023822243c42b0d41120e14d83be87c30f0450f434d8f3a1e5c3cd4309828e043e0048a6105be3b2c7678bd117ba2e5c36f810f069e0c2412b83210e6e1e744b7877712d50c264a282df1d962f740048a611d9e2e5c768893a821f0b7c76583e10906102c5e587ed0f7a12845e8878b128a18f41c183190612086c12b83b7077e0d3408781b9132a0b7c18f873712c615044b3410f8012002c0a1810e89070b7c5e88ed512890f8676582df00122984252891f02e22e5c49d838305be002453084a50d1a0f8412b822b1d960c641a78ecf128a25a45e8829712de38ec4b543e1801229844a282df1d963b3c0a38ed0862b0c64115833b06cd052e0d18962828f0a3449d82df001229847658ecf12d2251431e800914c20b7c76583830d160a5c11587e9028e0c540a5834f17a2002c4a78745094a2fec66386db08fe118c24184c90a0616ec3e887ed1035052e16f8bdd028e0e0c345829704560c541a7863d001229847658ecf04ae08b43f48bd1051a2514409885d0e2a331c36b833f17f62abc23283671812128405287d10a8a14fc3378603037203240a583e1129e24ea1f0c97b056226020a5c94d12a1051e1c182df0d160a5c11582570fd22f44146800914c23b2c767831f028e052c2328715198e2a7c604834b1aa20edc09483c88297051c16f8ecb001229843458297051a3b3c3f487150dad051e16f83830d160a5c1158257051a3b2c18f87e917a2051c23186db153e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bfe42f882e958f03f44df863d171a2a2c3e3880f102214bc006844909492a8e42f89d8953f20b42698c1a94ef10ac1218a7695131fa470c414d90be053253bc69f14d2312433b867918b529a62158bf3161d25c642f89f680cf201c1be87ad00ce06e42dd85ed0c021294344897114ce09cc171885f0ebe053439a4a678eb6217c4164a5f900e20b2500c40b1a5515460a4855093db13e469c49bf86fa048c53b49718fd21f443d684e90086019c64c85108f5b2a243d4c7e9053210541df47a7932206ca33fc1510aa3080450c44c589fe04b40638a991cc510be1c084ff025a3c5c063430b900634da176cd0b18fe2a8a0c7c68b1c2d05364038a9f105902960058f30813303dc085800c804310bc0108f2d0fa6063c1498f2f0c523d5c09483c50b0a3712010cf5701323cb43ec87d700421f4c7978129029a063c1e28293164a0eec3e7837f155a06c4176897512c6259c006896112d215ac007842b1762021426980a485db04a42c08d35001906c63e68293158e33b20c7c099127505367ab8f2f025202647a6893a814b11cc23d84611d1600f204cc02101323cbc0528585124d029679780991e5a00843d687d3124e259c2c0812912c605344b681a30b9615447a98ba51266254c4a380a514a5053679780990042249c2c389610b02258c0a68a6912d1053679780990042249c2c389610aaa1c142c0896312ce3cb43ec87d70f5a1a0c0a6838f136e19fc116894711ae134c3b184611bd61aca0a6c68310021c143d587a70f5a1f4c2698c1b106216ec2898511121a191c064818f084a079c30489330d661ea42f68601094a1e1460b8a6710b20b1c10e895308160bb41ee830f175d02960a6897081333cb43ec87d50f5a1f4c7ab830b12ca18a45df81291402152c3e787c709ee13f43d486cf12c626fc2108419176206144f680a512da068c2a883910cd224cc06480990361029631480a50f0a13124f6c953087e216c79d47a98f12107c42c44c58c52216c4df8e890bea30aa185cf571e5a1f643d6830b12ca25a40948243098a0e3c57f8f11087e3c5420c81471e86137e4f6800c898b0c2c4b482430f5a0e3c185896904861bec4b38f571e5a13144b1856b09be25842158ec289bf259c2b5830b12d2090c37d8f570fb2259409487a917c2182478080c91d861a7428786490c8e079c3cc8bd8898b1f644b281290fa613dc52f854d1e0e24cc6ff862f0bf60ff420c8f0f128d0c2e3d384c51e5e259c66984df061625b226fc4c51e5e259c7968f5709be25844008bf099a73cb47ab84df12c215ac3d58aff17e225b421f8f111e2a068c669897097e304a42b587050f56134c60d88310b76144c48686470192079c30481550a9600bc5f84c1b8e6e1d8c46487a489bf04a42318aad19a21c1c56a8be1183613f414c82970c66003404184df094927b6545884d81f2010c421c20102a913167ab8f2d0fb21f4c4b2896309ee2acc34181290a9a33b43e88809108621342628d5113d93d5e01089269eab1d743594f538f4e0fd41854f5187023d1a392c3c505261c9467683ba9e9b0f1414983b49567113455944c58a5a14ac2628f3c9e8720346814f37889a3cd613686b29dcb0bcc18f4a69848629a251ac26114693b4e10080829d871eac3d48515071a1a7a754c785094939d63e487c7077221342a64e4390163cf24b8c80d12e1385e14b86d6947b0a2c51e420b80fe082a6d1cc011e7919fe3d68391071e005c06a867e9adf010c0ae4c5980a2020a392c049078a0a4c1da83bb0e4a35bc1f28152958f1c245634c058092385c0ac83e5004e0aea534c7a914d12a8e4028f3c94d31bf462c4a6581da00324b8cb8d15150086010842e814b200442d884e804300843d680a514c91b262b9897087631b6c55186d2814b1f6479686c9004202941d887a70fa625944b68da30f0a29a46024da385261e9c3e989d1180b2b244b44a6989ee3d3c4058e751e851b2601087ad1e5a1b24532c4b912c51b2679b80a482ff1e1434486da804310bc05283b10faa1f4c0bf896f15fe0084797443f870e368a010cf111e2a00844b1812112d90086314857d138e13dc21f8293180a04b4097802110b2107c5d883ab132a0d8c4528ed3001a027c53240218be61e243648083132a0d8c7698021013e003412882be82ff02943ea896f15fe216c7978a6908323aa46ff40a592ce02943d684b902fe258a052c7d71e5a2bfc052896a95ff0e1c400880d1b4502960528afe9b4725b465b895295ff05fc4b180e10f563cd2052c17f014a258c7978da31e5a2ec41d882930e16118c56a86d900a6306c4248ec3105a1dac1b18afe814b3cbc0bf89631b461f4c1d882930e16118c36b87cd077e04bc096868b1e5a1b643c48c1b014a0034041804515fe0d8c1778bd11bff254c1f989329b470ec42bc87ab12c23b944b487090d06368a052c3b105263cb43e9870b08c61b6460d86d70f121f3434583bf025a04bc0068083008a019c57f836301420294177849117a200a478d4aff81c20ec43d68aff057d2a163ad86b28e4b0a4c7218cec82ff3cb41d887d30fae1f640bf896b12ca13dc21f8961150a25a44b386f910261e9c3e9886115921d1426983f50f36254c3b78724950b1a0c7a78b6f1012202c4a98f3d150929764048c00887f0a4c27b857f19a2118c38585490dae) (ReplayFast.packedGroup 6 0x39c58b8dff07fa27cc2898b5112d20df44038947084a13a41168c9b1146154c2d38d5d0efd19fe4b3896f1276252c2aa800112d61bbc099867f12ca184435c89630b1a03f42ff896108b61f7429e8b910a6e2d9c3be878109d21ec42978a57084a07246b384728d73259c4b78611030e24ec4b584eb05962efc08981f70b7622844a388dd120a254c3fd836b19c21ae43dd49058b7624ec4b5837d100e043c64d877f12d2102c1218a0f1522143c1c948a18b762b7c4a9888d900e2bfa0fbcbc90c92191c6138d5b011e223444f81f68cff259c49d894b0aaa1fac09485810b0e258c233896114ee25a4482894711421f243e38803100a19fc2a984a51532180474348a19142326a482c587025224ec4a58adf12a60df44038a8715fe24142f68636920b201c57f860108ce1fac2a984fd14ce1292463c8c70efd23de0e48da68f4f1e9c3bf48dd8f7a2bfa463c80707ce0bac45cc99115fd22de20a83b506820f9a451c76317dd1e9e1df822307cd01b64038a870fd60ea420a8083114633bc3d3899102f201b40dc48a3900e09cc11087d109fa228c0dc8c7f00db01b425248a3900e2286533899091273c6c0ed81ae8eff0efc1f38341053500060008719028a247a38cc3c315121782321c6110595178648f81bf81de06c607f800c8003155400083c5129625bc4b381bf126606c4033453f8b9a039c597406792ca184414987e900ce1ec43fd85391dd2254a0d8c3c505261fa409485810b0e0eec4b18961036213562e680e7161e25a20dfc96712de00041e284d512ca06fc4a987fb00cd06fe4b3896f000213544b28611078a0a4c3f4837d1dce0edc089840b10be06fc2c682cb12c513561e282930fd204a42c08587164a3d341dd8a8912c6258400681b101f201244b4815307ca0aec116825f185e251a0dfc96512ce164476b88e112d9019e30882930fd2295c41c840b0ede0edc3e683b080031fa42aa8133129625bc49d89670002019c499854317e625b460b8b7d12c616042c6896512c21844382814d037e07ac6558de912fa192c4a98b2106fa201c3fb8ce114ae072429c853d09d211b43e88a9b0d0625a20dfcbf3182e047474d886e829b07cc730411d97e61ecc3d883911cee14e44458d5a80cf00044b3896f1276252c2aa87e90266061c03389630b021634232896512c2184408e864912fa192c26a816d0a7206fc0e4814d14ad06fe5ec888b111e23dc4418e9b0fde1fe42f0416d8f7213cc1c8838f048208c4075414d92de1fb43f78aa312d904763828611023a05340df8db7195905360a68be6823b023408e876f1a49053603c8e9b03ee1ecc3d8889f07220e3c29c80ab1d19019e000896712de252c2aa86b70266019c4b0858712ca18445df82cb08be235c46f889117b206fc0e48bf10fee295a033c967000225bc49d894b1a2a25b428285550d6e11ac3828a770b2225a4299806712a60dac6558391071e035407482311d1a21c465288df1db221ba000c9671276252c2aa87e900023c446ff8933100e0df41fe8947174a258c2e680e716a2090c059c97112d100064b3896f1276252c2aa800112c616042c6846512ca25843088705016635320a4c1490cfd02ce4b3896f12ca18440c387e9026602cc4a987fb19c23a6c3b7811d19562f9a08ec08d00720ab4155824304fa25a434186da8167259c4b789650c2200cc78a8ac70b76379a019c85f1dad00060c3896712de24ec4a585550d6e04cc000803308d6161c4b28611177e0b2c22f88d711be2fc444888cb0fee338452b8e9b0e3e07242088a49023500ce4a5893b030e000428289670aaa1fa42c8896102521c14059803309aa2d9c326864b08b216ec2e5860912da154c3e38afe816715544b3893b12c21c144a5896f14ee25a428285910c2a32ac32489530b96019c4b640338aaa259c49d89610e0a252c4b78a7712d21a0c28285910a66061c00086b70066254c21f8adf128e1d8c652886f183a02cc116838d1d1a1acc27789b481670dac382839309a624342878472806715544b3893b12c21c144a5896f14ee25a42828591030e00041e580331106231c208806712da1fbc2e58541171e20ec326871918a5019e3f4812906fa19fc3418555100e1f4427f853f01660a5c00680f900cd02ce0a68be880671fa41be896712c2061c0008133006625b42e5890c80670f2c2aa896712c21c1453b89690d0614142c88533100e30ac3e888bb116e13a44468893023a02cc1aa803281670e341c48e8d191a05b405b40338e0a306a000c96712de155435b8133006611ac2c389650c2213ac5df82cb08be06fc46b88df11a222446ad811b0eb227ac00080b3120a10da019c50512ce155435b859112c214cc382803300f2023401c8b6704222374155403392ce25bc0198953195607dc4508ca5110500ce2aa896712c21c144b78a7712d214142c880330c2a07046568b8f0fda25b442f8a9e8067155438285330d6e07dc44f889d1142228c46c88b911061184615896d0fde150474d860d0c8611e42398033084e2ffc475877f0e3620ec3dd8329066613bc74682a498570f2c3828813080e08ec1a88c1b966e349260bce8d175d2fce1b78dc091bb0a1c23088dd11552fc6324897d0b7a242a5eccd5b023602cc1c84bbf8c2235125d7ccc3071d2e9657f830b8bd217ec28d830b0949)) (q (ReplayFast.packedGroup 6 0x7dc1fe8947108629c441e840b0682304c1f488dd0246049c5674a5186fa12044b2855f0596044c0ac81570136079c50c86490f7a17344998a5b14a1089e1be87eb025213dc773800d044e274a537c6750dca336a025c04b19d929461be815902ae22dc04d808289031fac09481e382b2055c04d8a188287000409983c303c6252c49d8963090203240a180fd020203c4499800d12fa16b44b689a39e2238224bec9531bfe26c22d6c3cb100e16b44b281f707fa251c7178bca8b5b201c1bf87eb09ee15344e98a9904520fb2240c1e312c616b44a987fb090116b60f189630b5a230e4b687ef09031adc0008481114338e44b245ad86fa0f2c49d83c31296078c4b186b7000204cc403848112ca18442af8033126607dc2d681130246049c1d5853907d213a4567852a83ef157c3088bf3182e231408e8e9b14ae3384208877d03d637a40fb411d8abe18443d887f70ff2047429c8b210ba2309a2d6c3c3129624ec0f18963006624cc00086b7090225942af8611100e0df41fe89471086295c2058a5107d22ae446e85ad1345210e3d987b10fee1fe429b845b12e225a41218c71141e0e4c00c84b118f9120609487eb13ae13dc233854d0a5614b42d384810c6e075c0aa453d8122192a0fbc97d1641016e3f5805b108614f20f1c3c30d6e000409981f70192050c4a5893b0ad6078c4a984f30ff62d1c461893283c724ec2b580c90d6e000408789330b9a150c482851312da259427488070fd615343d38aff03c63662087c0c90d6e03e4076800d021e251c11d839716a2228478a4a638f62144c2dd8afe83ef07dc08981290c8625920fbc3c30ad6252c0fb89530ff613cc53189331bfe2df2531c56b12761adc000813311871ae411e896489e725b421f8d14847b1bbc64986090a96116427941f78786252c35b8001026608f40fb8933120a150c4b2896d0fd629420fbc56b030e230c4b2861105961ae40fb85cb12d9230e0c3856b0fd614f44b687ef0b961e043048a630f4d08f62b583c31296000420583ad118624cc07385cd120a144c4b284e90f6208f42a648c38d6e0004421805b12c2230c4b24a51900e1e9e1be87a69087105c20a808318b2210a47bc60d0811154610d800c89e71ddc3f586bf0d8a1ebc13e88631072102c3048bb3077d016e09487eb08ce2c6c5bf854b0f9e020403e81fb17da05541df8e1500b50006000896e815713cc055853a898b094452a82ba84170754105842283e7012459f836104be05b614782ba800300044b3414590ce229c142400182da0f1447b83750002048c0a28d1307410006000896b11ee05b42aa81f312ca1844262858d12c613ac2a880c901f62ccc49945518b1a258c02a8611078a15540a981e70aa230f44994551878a01540a98a6703f6220c2058550898b25941ba83c50aaa25842c8845b02060e8413289690a6e312c3d8827d1e4a20f20f9c00106ea05b41e285550fd616042c383b912c6119c4b0840b03e624cc2e684c50a261444064842b14de25a20f9c37501f607ca47bc16d078a00042aa894b14a2182430889650fd604a42c085871442258c23385531cc61f3c274800d11ee2c3a528c00112d6155452881130252259454f89630b1a369c4b04a9f85962592528c94b000225ac0b683c50aaa2a7c4998a5112ca2aac4b1858d12c21bb422d8b2f8a6e1ec43da883d1e4e1b0a555c9650aaa14fa528c58114a2258a54fc00112d605b41e285551556258c2c0858d153e25944b089530dda116c630840b076a09f46d74aab929600044b5816d078a141452889650b220154555840b143a0ed41478b3f001a03b45974a51800225ac0b683c50aaa1fac2c38a2112c229442058b01076a0ee44a9828f07021fec655840d001a20e43be8b3f12661734073814d19bd2cfe02480f9165f299c0a981fb01052946000858708ce1fac0b68555107a13143fd895314a22c3e49985cd1dbd29461e287eb06fa294458084170106288453388f714c92a7e1e280fd14ce294454f8aa3882e020a54fc3c514ce296c4414a9b88b611da533c04f0402054a521c1fb1da523de07c81f29107290c1da45518eee20fa262c4e90f6208f42a941f382521fac1e283bb0aa213141458153009200320b6c96f02da0f0c1ba81f30bc32cfc4b141f392ce05b42aa8133182224cc2e685e112ca184427582cb0c92191c2898511184e356c0f981890952222c44786bb1216220c3fb8e9a8bc31fac2f048e184b60032463cc6319e9230e22d8bbe8bc30f0c1ba839f073a051467a821b0bc11f761be8ee718c60ee21a0c37d07ce0edc1a08e848a7b201c1be88c682db00042aa81330a7a252c4b7893b12ce25ac4b685430fba34544b185810b1a25940b689608fbb25b43f7896b0aaa04cc21f83f51e2a1f744b2861111c2338474d87810efa173c2e585bf1216258c461858d082223dc4b047dd9266043c1be87ef0aaa04cc3f581290b02161c4b184670b96068c3c086090aa6398c3e3800d150e29c407c8b8d01051e0674d86490eff191c656808f17cd19fe308853682db18440b68ecc8a7b00042aa8133129625bc49d896712d61bbc33f89330efe2594308890512c616344b0845b0fba053429e85370f021ec42798a570392220c447811a920b17346fe477f9266259c2aa80010fd604a42c0858712c6119c4b08b7d0b9a) (ReplayFast.packedGroup 6 0x16ec66c415589661a820a3c76314bd043e046853c80cf09a41d1405b88661a7a025c9cd07450006000896e8087392c015852c80730db41b780ea806709241cb4001800200cc087803906ea0f142d681470a7d00e64b38033078a043c00089630ad6010c01c80668087259c4b1856b00660f14000896b009601544b08467044e25943f580428097259c087837500660f14000814700961fac7408965001a094c0fb83a08097000401983c5021e051c4b5896712c615ac025846912ca184402d896102aa082a2d6c0550092040c1d0825304ca2c34725453f82060e8474082530019082e1ba83c5130e1ddc6a3827d03631b043d78c9280970f14094804b144206c20a3c0ef0223048c0ac410f92ce00cc1e28001021e04444b6894b028e268c499414792d61fbc019800111421fac0a3410f80660f14000810f022316b44b2855f00cd043e4a58033078a00044b5811112ca18442af805b12c2043c499820b0f8224144b18d2f0d7201541e289f5001a38bc50e420b878a18442af805b12c214fc4b1820b0d73044c6048538841701541e28a2102b227d408ec1010019043e1e286110abe016c4b0810f0f8213cc4b18bb9078a18442af805b12c201540ad820103f638bc441410f80aa043c08982cb0a72258c27484f280b71bb422d805a821f0f140878a21023a0562088c96b078a00043f5804b0086051c23383c50fd604a4000805502b6082c13e804308b2044426fc4df12d117863848e07146116b614987e9078a04a45928f4d144230140064147878a012c07681468b570154220870d0925089e376822689e703f45b644df8cea10be37086c284173b9c10583b4844f116c308805a82ab01541e2870d147a12542498445001a33b4091815b01462862088c3c500aa04a40ad815504160f940888e3713ea089a0aac3c500aa04a40ad83b9076a1f3c676828f0a9a2b1471b41118e1a0f1402a812902b60df44038b0114320f940518e37058a125c08886a7017e1f420a3c3c50252012c510811d81f20032087c12301da0562059c7b3071d024e342873480b726045974043825216aa019c967021e00044b5803306ea0f0c01c89650bc213ac2b586110a72044c38c403987860dd40948481151206fa019c10f12d624ec00081331296010c28280930066254c3fd836b007225b421f854316a62d941c780c9002e16ec11682310486293c29880eb12d2113405480ad19da00341ed8297058e08aa01cc95315be251c655836b00b624cc6ff8143071e08b412189690d062af43b186b30d5e258421286dd194a134c437803908f5016e07e85ff18322bfa019c96b006624cc02d854312d9024e2af857512ca33c44b0405b87960004099805b12ca18442af80b3128e04744b482430df6051c71d814301260e3a0a3c80706fa0e4c6058a910e6e102c4188ab90bf6257a08ec80712e102ce2af861107fa050c4db8093823a23143dc8a911d361044036c1c90a71016e1be87e9025213dc678805b13a615344b084170d061c1431b89690bd2090c6e8403392d600040998187006625b43f7806d12ca18442af87810b762b1c4b689471e2a38f2036c0fd137e0df41e587e90252275c27b8cf10f5211642a689610c1215d4382883d1d362d9c20589d51aa206ec006884d0105010e4a5893b021e258c021806d1266039c4be406d9296258c2b5895315be251c655836b0ff613cc4b587e90266061c03689650c2213ac29b8ce10f023a6c3dd84590ede17242de86730e3e1b6c36889df04fa1b741ae8db1055501b64a987fb12c615ac3f480010252024c304883d00da102c07c80ed1aa20032049c9630ad615345f087c712c225c43828a7712d101b63f48001085e04a40c389530ff604cc3c0883d0b76102c6a8800d00e206e40db81fb153206142da854c8087252c2b5810f12d61fa40008133008625b43f78d150a86172c3c08f111e2a1824308830912ca04a42a687c709fe137a021c94b127615ac40380431266039c2e68b7d16a20ff412180b3128d010e403837d0ad6043c4b580010086259430882cb02261eb4426806d019203b40068d790816298c52b406d84020b2c089815500a2024c4b081b90b7601b2021c8070ad6252c49d8043019203e4076800d028e251c11d8aff0b762d4211ec5b50a0501b62758bcf178d016e3f4837d02520efc4eb84f70d9a274a021c37d09020df44038a8710261fac094842f00b61ea4041820102aa010c0068d51128a01b2087c10f12cd050e5f98c16821f1adc099893b108603240a189650abe07dc4a5810f12a60dac5a38391126610fc07e86b912c507de2af80c901f6040c4998d1b12c5043e1e5855f0c220004099894b021e258c07e810101e224cc00681f71e220ff440385ad128e044c5008bca821f157c08789051265050e421893b02861adc00087eb025216ac22c84671186254c3fd8129000208f2461c1290fd6032449d86ef0d6e0df477387dd077209f40058009052a105c0418c5902b6080449988c3070e278c2b585cd17c61b0a461c9330192252c088822712da3c442e98b929087050c35b80011086012c4b2861112a61fec649404b8fd604a42d5848102b2012c233484382860df41cf800102860df424089650c2229444b188c3127600040a1837d090225942af894b0c2229444b183cb0d6e04cc40380331266))) (q (q (ReplayFast.packedGroup 6 0x124e1ba83c30f15015e220870d04ca1ac467386870131007e21d84a4803b1104249848d013e015c00f801d19cd35263e384fb0f4e2a1c0984d478f961a2c64f4d3598d23912699c72d07d934be11683969a570ddc4dd4d1b86ea3a8a5c3c073170d33c6012852e99bf20443e84cdb90223cf266cc67b0d7d043e010810e99a709f45ad4c9d993a14aa661c107037132ce13b802b1cd5327e7858e2a993b3c2c64cc0f50019325e2cd84f10a6d2996220870d144e29946734c71900e326a636c1011e65318e22681010a613186015800c98bf1f1c40788111e7a14a262dc1011add261e4c385fd0bd605ba629c0550092392a07fc0ff04de0e8248dc8ad123530f63f48293077d2f161e08a9094fb0f043f48e3e84531ccc114868e93270f0453e423d818a08f22b8c7450ae2264c2ea8bc4986731642474b6d88621d1c5b64a358e1228d2615c4eb18652b460748ad094d315a453445618ac230aa392c7e90e490b3639e82cc814b1fa4052499b8e16266a451c259114530ce3d58c9c95ff1f6457f432d8fde0cb25abc56b16ad2cd61e28b348f5b0df43d646cf8fca1b3a301c3810c0530ae08c8da883631f6c0d84a638fb6298a60dc7e91e9d1c963848724982f1f7c73842cd8ffa0b320dec29d037922de1be88b6814b0dfc0524c138fca39d24cdc587133504ae1c0812a950f0df454349bf81ea26fa604c58d1a5d2ff61e38e8096df1f945b74bbd8e122ef25f9c5ed1d752bbe3438aee8f530df43d44a538fca294a0bfc7e102fd063e3f4818e927f0de449f40258982009251ac68314692fc606a8bed86de0e425f4c70105552f8e097808297bb10945ee432d8fee1fe43d8832c97bb16ec5e34bd98baa1d4440d4ad78fd62b5a5e7c7290d1d2f162b8842b0dea37bc5dfc69b019e037c1684bb991520a1243cc03f10f2136a5d9c17503692e961348b72972f08445fe4b87932a06d25bfc03b0555256601a803b12b1210e2f385f702df2f14421412b825605bc0634b6d9bda145a5aac4cf0c352cd67a683e502b52c4e110800c95ff1b6c22c853a958f170c40f4a9f847e2c4a372c6750dca31b2548c7e9166929d612d8a74930f05d47a48e5f018e01cc3e38501108525160d685ed132230c4170832091e70c1416383e691730d144d7485f8c0223ca196c32d16a920de1ba83c1073d209e1ba83c11a910f3637e8a68869b209c001410f8002249c4b38963021e0f3441b896d01c20d3229fc56d01c214fa1a6c22d0b961fbc2b685410e6e1cec3a587451d6625a47588519148a0d3459084250036277c46986b5065210dc36e8b86906f25b42e58ac68a7f323475a8bdc879b00044b3892712da0384158434d8c2a07046cd422786661b02087c967130e14fc0008963124e15b4070885f191a2a7c45c895312fa1fec206840f12120f341f88947044e25a411c824d0de62a9c6f7849b0d2e0d7c0878837069922e642f88b90b762d8a45cc001124e259c2b680e1191a2d3c28985191d6a3334274801b12ca2a4445c893303e20ff409c813f0c9a243432489470226072426c89610c1220dc4a28a7b137a25a44b583331c3922e640388b8953f258c49380e1048608ec4b489470ec6297c4be89f7153e200c4c8498792c62bfc4b38001124e03841c9836b130d2bfe0008963034a249a479c761106121e643c88f2953f08b4409829d048608ec4b4894719361d8c63f8ebb100e12940018b3915d60ce40508366917722ec2034a9180361094116871714c225a411c899e8a7f259c4b18001124e2a4456385c90b7615b40708c8d10be20cc54f893b0a7e254c6308c5f12ca25ac1498afe8a7f14fc4b34a9f8e6e2a7c11d896916cf1d8c4a34ac78ada03846468513199a13a43d88965107a20ec43186090c2a1dec3b9896b185a19340fa8cdf158e258409d811314f52a464b18001124e2a444b34b63900e20ba57fc7fb18be20f441d8aff12d619043b786d9027e00dc4b04b4188662ffa57fc83b15fe20f2548c56d01c206941c987b30f720db41b78a9114ae2bec30a864116be04e400a88849667234c21a4ac78026038428985190f6213b441d877b1ae22b1c21389bc965f10c428c4b0f8b9213443264aff8c2a35c2567c6850d5d1d9e3b38830958f004c0708243006a00ec1188cb295572ffc1c74155895e055254fc6fb0486302c350869d00320b446fb80d512551b363e38811101e1b32542c441150a2af254cc44116c62a165cb852c94ef08b45b94a6582022812531c7771a9529863428a8494b713e46994a5190e213d206bc0d71a8128c63a28968943b09741d24a0989d21522500c6e1168127d62b586f914d1278e0748d04935b0f1c4d649d393de252c4d6ca1313fe298400649a381aa327a4a2c763044e24cc073894512f9261e29f895293030d8474c411d81e204724b8c6110aba379a4a2c85f14bd18f631e87cf0f8e13e427d800d07ce339448748dd89f21c5c79e418187ce06041f648c58706274a461c4450d6906c63bb81b091430354619418183b60602446c0ff192d21361c289ac90870e140ba8e7d09491e0603e80748e3f11643614245941200ac249405b848a016a38cc7070d0628da366cf3d0a5d009601284528d7300342d6c269128d14fe2dd85cb111a25b229ec0f914c9089e3b18971100a200c25286011dd9082e76d845e83ef) (ReplayFast.packedGroup 6 0x146c76183ab0832203469583e707d2340c5438e970b4e35246e180c1001a1eb40118ef08757146c1ba8a25127e26ec13483ab0b122c344ed43ab9d860f0c14d87e506ea0424586852f13b600946e981b70372030410283ab0cc619540418d81077d146e14d81090a3613dc297852b0afe00942d3863300160024229849f036e07460dc81d1030918ce28d84f70536042429783750c6600ac1d146338a3613dc2d3829b021214bc295857f004a0dd42298dd309422fd431989ba8eeb251c4b4893b124e258411f8c408c670f0c1e0829b021206e413a820d00fe028474045a7853604242978419101a34ac5b78d0300562c4a28dc3c307820a6c3f283750212146c297852b0b2e110c21d85a70c6634ac36782748c670f0c28d829b021214bc2958597088610ec51285a78536042449f87751ba606cc0dc806b12321f941ba87d11e1e1f9431a84a50e5e2ec442c451b86ea1f1c27d84f90a36019c3f28375144a10641f38a87043a18d45cd455192da251c1fc89528a370dd44dd44918fca1acc393886110a238fc427448386ea0f0473f429b8bfa17ac2ff87e506ea26ec116829b09ee12944048d37180225b44b48e2512d50a6e1ba89bb02121f94248829b0842120c0eb81dd03c206bc4f383bf00461542248c5fd0bd62024252429b8bd604241ba85fd0fca129414d8c0109f6012a14dc7e50bd617cc31a8483083217fc248829b127e289214dc29b001912463f283750bfa17ac25285f30bfe13ec3e888610e5e213a14dc375167a042441b89bb0bfa17ac2f985ff0fca001c13484a50046124440486330a360a6c31a848308322892241c5f30b4d0a6e40487e5010210845438483035e2b9c0ee829b077d18ce40485eb0be61f941ba81090fa21dd43978733035e2f440c2889303ba2162248c5fd0bd6129440483751376008c0038109123e17cc3f284f70fa21cbc3998bd109222ec43198dea89230dd44dd802b021213dc296857f000e01f424846cf9232311a248c10906ea2cf44dd85fd0bd617cc2ff87e5094a008c40487d10e5e1ccc5e88f1b075639da0a4c10916d2108420c87e506ea12440a4820d0d9e14bc48ecedf1ce91b3e3f283750a3626ec6238774892304245b486cf0a61074e0848b690fca074c248852d0a62247427c86350b4f1b3c42941d39e0e04245b487e506ea074c0e881d7077e169c3e388530d9e21844dd8831036e086c18b8c848d9f17fc43045a786ea1dd410d89ba89231b3c3f28375029204c40848b69041a026c051849116f618d427c85a70a5d2dee78387110146026c1ba8d511cc21f1c5bd46cf8fca0dd40a4813102122da42348cc119ca35445bd87c709f234843674ce588d233041ba80670212075420c8bb1012a28942ff8abf030a06da660c9cd1579019e49f8067001904c60e9813096f704245b4852d0afe1dd21d5c421083e1064783810919820eac0128453093e12842fe84bf036e061400583e51dca09d21d5c41f132a2dec49f8cc107560f0c084837516f2067c4f3800c96f7107c20c83c302122dea660c41f08320f0c084802b04d22dee4ca8b7b144b25b44a3895312d20fe43a9899885371f941d48cc10535120e27c84fb0f8e1f9421081d70906003442c8ce51d511dd60848375167a0f0c4dd87750b2e010a3bacf070eea0dd459e83c309060834051809b08d2289470b87110921120e3f280810842074c2414e178bfa17ac0cf877506ea26ec59e81090fca00ac6e98e171e1600326e9c12b001928961ba8775137604242978425045a28923bac375167a0f0c08487e51a6e1dd42cb8dd28eeb0dd43f28d3713762cf41e181091c9a34dc297802b08761dd46d6c4a51b5a083473a8f0f82ee003269bc8091a6d3c2e3f2837513ce12941d588090fa21cbc42c4f07821220da780c80b0b71385e31a85b10946385a776c49f1016114c353c6a70fa13ba61ba83a10786165a76fc4fb09f2061276dc20700013b663ec845b0dda1b0a769c24305593b2e0e08f2a9d8713dc2be89da9d7702bc3dd4eb39cea28fa4c3c385130d3a8e27c84a4959f1d745674c038702300a74cc80d06fa10647918a529d1709845304b4d969a3532744c25505793a1e3e0852e9d0b2c843f98d8c9c4f09247134dbd849a36f250ec3c114393a064d7806b010536b63188dac9cfb17242de850f1b6139de43088509ceb06dc04a81b28c6718cc42c4b879aaa1a72421c80d02ea210c681816f08362e1a738c7af1ded39ae2dd8df8808b011412f802c9c1f036c7074e618fca0efc42c86cf0d961242157c3a107760abc2484e4587ca026c1614e3f884218d2597c5c9165d183e37b879d0e3a1de4435899d0c1e21ba71dc23310cd328e6c98ca29c5f1b9c3604e1d87920ee270cc4e918c9385e34787d09c2b1cc41a2878c9bdb13b428943718dee08fc152422f845e0a041b84deb841a3c6a6f4c22d18811af60e086bc9b8b2b1c4ce4dc385ca0bac2528995010617dc7a04067820a019a6e0c10504de0e8a680c5d51b811e863988d0088df01e419b87a10f3a11bc26d4dc18eae208a6dbc5d51d952b1e3f98ac69b630b4434f4daf847609ea6d4c289045534ce4078d329b4f203c73e4d9b80e20c826ccc22d034935e60f38b069a5334a43574d6f9aba03a46b3c247072d35764358bff046a2b4a658c5c31961352e1218dc30d3d)) (q (ReplayFast.packedGroup 6 0x292c4b689770dfa06ac4a38f150a7b1d346ee42039e2a06ae184853d12f1067e12186fb12da37cc37e89470612080c49387c312c612440cf89790b761d145c3419f8df637cc4a3830904861f0c4b1849112fe16ec0d5819f0bfa17ac48783eb170e0f94547497f9be6251c184897f148200340ba8e5f1b4e39d451f8073102212924bfc6fb04861d1434e87af1036090c37d800f0f8637dc0aa87450e3a2eec35088671b9a229c01d8c4105520c9c14347c381c209ec0d288191815080e121896d00421bec37e8df3128e0c2429e897f03ce080c5258a430002106c16d880d1e860fac1f3800d033e05e43e1898512c615ac2e586490c12218442949858f9e0c243488387053a245c65984250892255439b8db892ff0c2429e802112f2068c4bb8963000217f42f5890f17a125e618481b9036601c40ba800c92ef068c2f9896292bb015438582c092af0c242f9849112470814491459d8b3a1eea0cec95312da10fc0ce4955861205bc4878d9b0019250e3418afc925f1d0c6808ac71641230e38688c2925b00841b587fb0f75153e27f81250a9d24762e985a692331f8c31483e71c2a2162489ca650e1a2aec7024907849227ea470cc31128d234e3e784e917060eea449c77905061b1243ec42b12c1216e11d82a48f5b041c22685308f0313a42a74721806e369237ec953087e269a1e6c6fd1d6e0f3462480cf1cf91b3e3788b7e821f043c4b74655949a28340064633901e336a30cc3750901169e3a685478806208a1fbc7f10e7e206a1ccc8d311e10c1e40787d086071f9c27b87d106f2327a0e3c40f07ae071c41e42eb8e86208c2e78b2084f31dc466c427786d60924139c3f1071d08863798ec4843f251c4648c74843b0bac1f3416381c203644b181158bfe24ca05ec74501650186030894b019208b408a80bd02c6251c10e8255079203f450a8932843b058c4a380611296009c116800d01ea24cc1fe8d7682c702f408a8061004e098412c800d01e20f2205ec061004e058c05e827882c708b4030894b12d2058c12889470e92032460640bd82c601844a5822d017a35da08ac11504ed02ce059881c822b0454030894b004e08b405e89471e2a0fc41fe89531266201c07e80f50bfe2764006883104aa086c10e8221043e1cdc4b483e7119a2eec4b587e90db6029454485470fa102f6030894b004e094400680bb017a03d47888dff100e0fb418888310bd217ec487411580c2252c0138163022a09cc13b83030bfe17a42fd89331bfe12941fe8947158602ec05e8da68607252c63f8c9b1062251c138876107e20ff410e821f094a254c164c997126509de03080c9045a0e5c4a5427382c601844a580c9045a0e5c030894b004e09da08ac16300c2252c064822d04e6045213bc2771e210456030894b004e03241168397022a09de78a80f5158109ce40382c882c724ec030894b004e0324116896904e609dc706821d043e058c18482c994fe254a0b1c0c91266252c08a839312fa0e5c3db81811c163bdc489873717f50456499897d072e201c7054061804e08b42828103073203dc08485a7124e0034499893b041e096c12b821d12d2251c464811502c601844a941638b7624cc48981810fda201c4b68403103d04562d3802701ee003412b822d0732096c10e894712d2042408a895302c625b45fd88070302073e24f84a30ed5058e3a4893b0dee24cc201887a822b08b408185a7021224cc01380f7001a083c12d8257128e24ec46489690a0a0452030c3f70e921bdc030411587ee1d2449d86f7124e01865dd8c410f4a30ec1818307059201843ce87210d4212a46e6843502c6233c483886510fa1e0c30c840f03d204540e745a781ee344a1b8c35906e1146e41c883f065234f2248c10719310eae07b8b72868b0a2c2624317900e20140c2429b885615a437c8b1101aa03a473e8a6883a71d4c43d414992d2251c11f893a804704241ba839f02fe0f0c1e0829b0fca0dd40848801137620c41a281d3062e1d7c394872d0fa22f4427b84fb004604c40a4802b04ea086c1df8421123a2ec20a4c10905360dd44dd81d3100220c41e183170ebe1f9439487d10e5a2f4401184fb09ee0d14417885b02922de2011c1b303723b7c0118780862f0c5c25241d386ea0a6c4008345105e216c41883c302122fd425f84c709ee13ec5bc81b9029305240e9431786ea1f9414d8801068a20bc42d88311376042424f84f9157e1dac367802b062e36b40dc43459376042442f8c7f1d46342a0bfc3c307820a6c3f2837502120eac68d851b0aa2169c343825b0caa1eb43e384f709f205fc1a28491125a25dc44984250e261abc39b872d045609f447086331309238640e87af0fea255c4aa8ed912b9224e38986b0892311045b48490868b04241ba87e505361eb427c84f70f8e0f0479e86b30d621c4c5b4886110a2214c63580810c6905fe34387e5157a0a5c232822b02fe1b6c1a282f08f5b14bc52e8e430fa119561d585a704b61a1c68d851b07821f941ba841f075208ac178880918021cb427b8a7517de1104232817f0e2518ce4a1892f12fe25e401d8a9a8b4f0eac14d87e506ea04242d3852f0a562974220844d001a3cf4776817713ce3c0409686251dd1169e1ba84fb1b82003228dc375083220346958d031b8223821d5c3c307820a6c3f283750212) (q (ReplayFast.packedGroup 6 0x1a0e341896a88d31adc23447118d6e1c42387c6b70e1d119e35b84668e271adc38948bd8b8637b2154c8bd080902261528089055125c62698dd692af09ac3428f5492ab1bcc3d1494d9776006c34d493f81ba3412491c3fb1331246e2dd8bc884d309a4120838e84d31fd433f881d046209a248cc91b0f0513863fa84e0921f1bec5a88dd9181523761ff8e3c918f13641ae87a4912f0924605451b8b961d145c085cb0b3d05362698dd512e218442e8864b029a07ac6b8851b0f4516ae2c685aa908303a4420801b072d0d462e68350908735c428d879c8fbb0dac57947758b9a2d3a38dc58717511bf66ed83908deb0ff44a6467f86d63cfa32ac6f91b0518661458e888c0f13dc2c0852a87b70dac1ed460381ba359a2cfc7451bf115863f985bf103514263a68c1e89eb0d6457644e187f23352259c7451bdd12c62018ac88917100c55043578192144a1a8c1eb0c910d36409834c82ff1bec0bf432f87860dd40058123118e0ee2158c071198509a65a9836b103e12cc010897f0a12122a105cc7f089a074e55f84a4835714a45f78a6109f230d20cfc7cd16ad06764348bee82ff08fc0e940df8e8a1bd434d40ab8a7214dc08b820a80cf0de412989ba800302ac4a58c1100ce25b400089630b9615ac055894b124e2f0c4b785410f621fd43f887f312a637e475a85110192037c0bf89690df6225a0bfc377009610647a1406792da019c3a6894680cf02ac4a5800112c625b43a2896904d6333c033818a81d707d401a864d01220ab2033c0c916ae1a1c719400192da02ac4a581090002251c49f8067031608b4135826912d2003437d8a4d02fe25bc3a286a11aea2f0a000c96d053a02ac4a58109000206744b486fb01d5067617a80ab129625b43a6810912da062c12d826f001a19540bf896f15422f0c2a885bb0d9a180a075c2f512d205243a98b871aea1a82000c2f5053a0004493896d0156252c27b896501d62584382803b0ac206744b4877502921d4c628835706a22e1c5a281551c59067627d87cf0212012a075c4fb0f9e02ac4a5810908d6012c4b6829d01d613dc4b287d909d21f3c17a80ab129625a40a486fb14de1d4c62886a1170e12bc2df8b3d121605fc46b896f08be19fa033c4fb0f9e019a0b7c5fd0876386a000c0ab129618ec0b789650fb2008c000416f8156252c0848581024b0f0c30c410f8c12379a075c0ab1296042414e85550af2157c2ba81ab124e25944b0896909ee14b42128aad12d603ac0a48a0e81d7042427b852d084a302449f800d199e04941168a2f142102ae0cf896902de259c055856b0356258a055c32f12da05bc4b3819f12d202ac4b1810f033a068c2e5880d114203ac27080c9056232346fc85191d1a12c464344e1861225e40f3864d099613840068071036e05e4434895508961322270c38509c103ae184822d04da2d440d2800d0192249c7a18b8d14d502ae4b480ab01d610fa055c969030e02ac075c309092203ac136800d137e261a075c309092203ac48786cd130a1134520800d09c305d475940eb8bfa17ac4348954815725a42828967004225b44a986fd06d61fd45a98b65045a0904118881d019216ec2e785bf130a11044b084e112ca13d407580af01561eec22d871b0c0d13d622081330f5a165c4ce88dd1b0d138628280210a6613dc2958581124e1eb4438899d09ea122e38d87ba865f25b429e8946835715542bc855f0aea249c4b2896101fa13dc73d416f833e25a44b6829d12ee06ac197850501c22d4c4a9848b12c22c1c0f3816f128e3c546d7416f8612167c0b7800d00e209b40da817910d22554190832309920b6c270836682df05d40da807300d605bc4088a8a8b3f25e4184802908a200342608bb2891706ac19780e112da067c4b48b5312a625dc29e89470612122c212843d088a280c006896512e605ba245c1ab065e03844b6819f12d22d4c4a9853d128e0c2414e838702660f244218707091620342cf84190b0618a448c87dd0f9a1acc77d88688917067c4b4870712d625b40d5832f01c22d4c4bb896f10ba1fbc4318c93039a182424581e7132a2d7c192803513a9210e07080210ae62d4c4a98309053a0e1c09983c912ee210c4b7892312ca255c43486b504da00340b784dd1709255e184817912ae182469c87cb0a0234443584957971e2a5c20581131451248e5a989530612160c3ee86b51dfa21a23eecb5312a609b4006812d0fd633443ee48438612167c3148efb10d2210c68886b48b3f04cc74c432f92c606ac4b68977033e25a42cf832f0482037437e83971e2a255c1848a8b09221b322cfc96d12ee067c4b4820f04620db424886fd071e1b3478a892315150cbe0cf896912c606ac4b689770c7614f44a3859f132a0cbc4cb843e865f251c4b18187065e254c4cbc30909221b3453849858a5e1f2c27c88690d6514f61ff823b0a79167e4b1896d030e251c4878953087e0cbe5b287f506d635cc3d6881d0e9617742cf83db065e0f5a487c309092225e23d6c0cd17d906ae4b689770c76067c4b4829d030e249c5258203121e08b411d82410462251c0d5895306d61fd440e87370e961cec5a9881f019225fc4b180eb0bba162c67d8531149e02a405685990f5a306422084470d5e00341ed84a50e260b1c53c86cb0e6925fe5f88dc48407080c21f490f8c76) (ReplayFast.packedGroup 6 0x6f20e2c93b01e60414006830906f2095c07d89270192141427581c50d0e2fcc4b68ccb0bce06f418ac1a703fa081404182d90629071607d89270ab613ac49d80f3020a0034184820f019214144b481c5000214542f38433037a079c0fe8205027204fc0418035064a26a224fc5af1e1112262da85b70fa10f560d3832317da0c820e2c599067624ec0798105001a0c2412b820f01f6249c06485051026251465081e70dee156c2758bc9027214542578117023210cc651899d027e071401a8b44867724ec0798105001a095c07d89270192141439b848912ca13ac2ad833b07aa127c4b487451d7225b224fc00d136a2fba1eac5ed18350cee39b80f3020a00341bc82570a0a307c60b896d0e8a25a45f783d5093e0cec25e84a48bef180400085f6983f1a1c34582290d1a2ce425244898e6e24ec0798105001a0de412b8c1712da1d144b4868717de12240d684bd06460cec2528c1b8002179a244c68706f2122424f84fd1739127e343830906f2095c1ea8c810676061424f448984ae2fbc53a83790912306c1eac31b07a9306e34383091902306c19d849f894a2cac59c8bed03690cee53c82e106760c84035836689131ef43e3849f0b62114423f84890a91306e2db8184982f24ec0798105001a0c2412b80fb128a308c4188803100a0d3452383d516722fb664080a117d93036518896c904f209c4a34bed85b2020a1a9c77906a61e8a47fc62111fb23fc47e88d91216117413c4be18ad6172c57c4bd788c6160c2464bcf8b0e18ac0418c5909c6125206bc4f701ad28be2c48a2e95071c1c3418a82951f118c5474bc58cd6028c3334bbd8faa20e25dcc5f1105d24863a28920974b1f6c543446f865211ba0e3c7fb038d2cf63ef8ba48b5716342d548938fbe3b32390c6eb112515de2bb87209563161c59e49ed8b122ac24b3c5eb13d918ee2c68c6c8b2318ec2c845938c76164a106c63b0419181631d86048b2f18ec2cb48618c762182273c63b09cd18de31d86368c6b18ec31a466f8cde259a334c66912cd19b633689668cd719ac4b346678cce259a338c67112cd081e103896683fb07f44b341ff83fe259a311c62312cd179e2f389668bcb17944b3465f8cbe259a2f1c5e312cd15f62be89668cc7198c4b345858b0a259a2c1c58312cd163e2c789668cbb19744b346618cc2259a332c66512cd138e27189668ca319444b3462b8c56259a32cc65912cd195e32b89668c5b18b44b346278c4e259a312c62512cd18a631489668c9f193c4b345ef8bde259a2fbc5f712cd17d62fa896689bb13744b345f38be6259a102c20512cd17e62fc89668ca7194c4b3465b8cb6259a2c5c58b12cd17c62f889668b1316244b34bb38ec226525d8c7e708c61b5a5d4c26112852e962b18ecc8c7b0c2431e8c9c862f0c5c04180a103692e6e35e8e22940b11042c68a04972b090c6ef4b8d8e8a39c440d4b8582162e925c1c4251d892e063a2824301652ba62b28d589557296474680e9155509a61fa836b04d11ba633a86e904f2312c35f8b21066a2ee218ecae90639253e1c0894e96ff0b8c3ae832096f70dd41e083a0873312a421a839909b52de63fa8eaa96671dbc36d49218de620743d7869b0d3a208c75e8921003617645994b6f852e08aa532c70d15c528b61ff8a2c8b57110453285ab04aa099c234800d09ee03c42964b6984fa1b5a28ec44119ce14742974a858d061f42517ca8501ee28ba59ec4630a9d03fe1e1837501fd2cd62bf8972962719e46e649fd849227f257fc75b1cd92bf612a8a60922716344894af38e9237c2576c68b0fd20dfc3e84ae786d60fcc1c74ad5848636e477b84250f6e3c1455f447d88fa10946ce86d691130ce4444403387fa00ca565c73714bd216e1ac885a85ff0bfc17c879c950f1ddc373845b1ad22a1a560c24917292af61e28a4292bb0f14149895c955b049c0414a9d934603a41684a9b87060b946d4418180160b7c1848180952f13dc3f387d0952318546568648951f15fc2a44a8b81b2310a544c3590f392a1e22d86ed0eee305c0898f2514c520862ec80e7080220841ca46b792d60f9a197c6b7065d08a635b822892d71adc70a4943928625aa181c30312d525764ae896a950b33044b54a7d8d6e31aa53dcd4712d529be59a896a94d730f44b54a6995fe25aa52ec6b7179d293e53e896a949b2f144b54a43952225aa51dcd0f12d528d651a896a945f2a144b548e591ca25aa1a0c6b706810c2e185896a8bc317844b547a78d6e1e9a38cc71912d51ea63d4896a94532a244b540a5814a25aa4e8c9d112d528567a6896a9423306c4b54a03977a25aa0c7c18f12d5266e4cd896a8e4b1c944b543b1876225aa4fdcbe112d5016602c896a93b729ec4b5428d851a25aa36cc6d912d51216242896a937f2b2c4b549a7947625aa4cccd5112d5265e639896a932b2f5c4b54987996a25aa4c2cabd12d525e654e896a92ef2b544b54973945e25aa14cc29912d50a46148896a852f0a5c4b5446388c625aa365c6cb12d51e263c4896a8f0b1e144b5468b8d1625aa149c29312d51f863f0896a8fcf1f9c4b547098e1225aa385c70b12d51fa63f4896a8e0f1c1c4b5478d8d6e1e3236dc6db12d51b5636a896a8da71b4c4b546d78dae25aa368c6d112d51e4635b87908d8f1b1c4b5468f8d6e1a3a344c68912d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18242e686e717c225b458b8969038a1f4433986c308da27ca037c3c50fd604a4510806f001a0e045928c0309020a3c149858708ce04aa037c183129607cc3f58129078a003c024815302b215542c285870b0225844b1806f00fe02041478a1911060da419e82bb058608b413386dd12d210ac4fa8395134639f2037c129078a01240ac858112c6161c4b081830b0a252c59f893300de025639284d480df0f140948b3f1266076c1be87cf009205642c089630306252c07385870b0a054c0f987eb08ce154c0eb8ac5010602541d7806f07690ebe02483c5075e391461082ba83b704a41e2804902b216044b181831296039c2c3858502a600840f987eb15ae1e2c50c83e51db60254529806f80de099c016842513e501be4a9836b12d20e541168249005a251c037844e83070f143f5812914420dd45278cf5132606fc14784810b0e119c0958bfd001904ae1e284810b0a04a427f812b018e398c0ed85b30bee294c0c141f3935a1fac09483c5129607cc4a98b0114a63b9c205896f04fa307c14941f3878a1fac0948a2107960fc46ff8947186207cc006431d81e2279a037c4a1097e01bc18e4c3187020f1456b84ff051e04aa0b6c36102d9307e3eb8c1e98471fec6704c2184ce1c3a60fc6e70eee218c3d786c094c71f5c376845b0ac6298a60dc6890e4e2a5c1d84b4b903e1be42e7881d0e7e2d2c0578d8c8a3b1c3428e4aaf840e07fc041492f955e24ba60bc4e301051396272866697f313ec221800c97e7162c2f889c2979b163c5e64001800224ca236c46d0c8d2fb60e2883097cb27844934a6584ce2992047c08f0c912f3e34186ae811f023c32340878272021c09d4ba590da3082480c86d12012d2e059873f071e36fc6a18e8496730dec7a347838f061e7a595c3f70e3a206c3d7869b00b6267a591c7a305fa1e6a581c70d144d2bc6003800b01ee327c297858908a512ce37984b295d7116c33a842b0d7e33fc3714a678e3604a476d8a188baf15bc37c842b0d363a7c350861d0f6a19e400b80d30a2221c42e285d711d50396288851909da13bc0728bc1046e2672095c12301da299c09580828037006c00c8396955f2fc46b74a958be220aa531c77719ee298c79486c48bc31c9409185e0951f1bb46934a7b8c12132c33349f18e9a1e724e8c2050105122e3a6848a939f071473444718bea20aa1ccc6f30e9208fc1ac82ad0d421e946da801508e20e62368c4650da12656135898692fb26a4749495987f6171a45cc683130e3be4359431f91720c7a4a2c69d177619cc2da45a98fce118c2d4493d80a60afa057c0211b7a1a541b787bb015e0e42340c021164229645ff868088971fa42254681893a26743408eba911317942fa84a48c47163c094897708c6152c14c8bce8bef16cc31b45e789f2178c4c445b781b21bd22dac3750fd21f4219dcec117f206da18bcc7f10be1292181c7e709ee2a3a15ccf0d0d410106675804084e729ec18142718ede1b42043c08717c9071615c880704e2071412d825504b2254c4a3894b15be24ea138c2b9045a201c136826f04e6254a0e2cc3910062014252833b132a258400685b512761c140e28963100e254c15c822d10021ef4138826b128e0c5c49388c9054a09f40918cf4862f30e44018805094a26544b08317057109c649d822d04e116d64038953057208b42da433b900e254c15c822d067624ec2dac26104ca09ce4a3827312950cee0e28963100e254c4018805094a003461c82b9045a200414e833b04e3252c138836b15ee249c1b58ae7072624cc06485f700e620cc0dc8caf14950cee403895316760ae411687ed0f7a09ac4a386ef053a0cbc49388631926103c19d45af8b9a2d422adca3b05262c94232444b85262742139c36b04e50f5637f893c86771ddc1ac82a5055a1e743d18283006a1d3c39e8c4512b10c5e1168d188573071419d88051006201c3e282b9094a24ec4a5896312a61d84595836b0d6612f456f8947062e0e4406480e712662bac59c81b7111206e218bc803100e37fc191832119020ce4179800b062d0ae615c87c5038a2cec40288030fda1ef425289630ec21acc5818943089625842b7886308162e9457889651806003215cc7c5038a0cec4028803100e12944a5896312a61d843598b030d5e10944b082b9078a249c0708a9512fa0fc4575894686771f1452387610d6612f44f88b2306760d361e0893a8677071452387610f8a1acc21e84bd0192201c5918833067625841e189271af20d3219dc963038b201440187c51e7a071452385fb1006201479e87c700c214ba18accaf106504360c3810c838b30d435941a989c6123a0d3c947104e069a046c035027604fc089808d16960eea0d3c93b01e60414006830904ae03ec49380c90a0a0cec0d385af12da14142b98e6b0379069e0d480f3020a003412b81a712760f546188000834f069c0d4833b127603cc082800d06f2095c0fe820501060b64767831912d20d3c1f28aaf062a1bdc3df87c50d16071442c865910a107164e7896e835303cc082800d06f2095c0e2896509fa156c0d4819b0b6a188c2dc87c5062916d60cd81a909fa16d461188050b7218bc65745b5800224ea2adc93b01e60414006825701f614142ad80010b5f0c244a285ae8ab7156c49d45af902632822adc0f3020a00342f3830901f6) (ReplayFast.packedGroup 6 0x19e1ba87cb0f8213dc27d84f9139a1abc3598f3d0882113400684650e260a5c45a83de8047005c4b089630bfe033401189d9186e345c4194023819a258c2ff8947004627b44e5816f12d21dac0e381090912019c1cc893a838f1bcc39b85891296092415c82490e6e12441cc8bbb06fe24ec3f48297183505be4f685ff0bce0c5a011c0cd12c6251c011894b195e05bc22081c70192082c248416f92c6033452389cb128e1dac39487270e5a25a44e5873717a21f940b785ff120e39442128531090a09f4149837104ee24e218ac35b154905be064833a81bb095423640238046258a066c963002e251c0b78927085e03344a3843b094217fc2c489ed13ca14c44e5885f1296032439b831512d1033601180cd1295008e0118cae819b129c65788011396217c39b89690de60c5412481ff019a0374589869c885f17fc76b89d91066254c3e38bf5019204243ee894a87b71ddc611433b8fba256c18ac6f3112d0bde3a7879a802f005c4b142ed86b2285a11ac4651665074e25384a483a314bc34a8530838f17fc63f81d2802f005c4a381c7129607440648491041625a437c824904ee254c40389cb0e6e302a105c5ff038a30dc18b868709f217fc65787dd12a634e442288c483a3071c4a580170bfe251c0e88425046a14ac2aa82f713961cdc25f84d30dfe11ec3d2802f069e0d6449d81ff12d231fc79e820b05da1aa419d82bf02ee0a2c00642f7948e200425f8314846b10942ff89470f8e13e44e583170e6e25a437c81ff84921a820e8c5ff157e14bc3e587c10f8e13dc4e5873709a61bfc3d2879b06b21dbc49d831712d209245dd82930761071e00b85ff08d604240e3852f0a6213dc6088596838f04242358f07031600ac0e389cb097e1aac22941c7805617fc3e38807148e0714402833b098226ac0e840178bfe11ac4a389d71396276437f8017094231fc4b483991276071c4a5810903fe009422981b904c6198c68689ba83ff0424297891709f6344c4dd41c78e6e0924713869d0d421edc2128393019214bc48b87c10526306a00bc9d713b21bfc4e587370bfe251c4f2894b002e217c2638ac112d1005e4eb89d903fe25bc4f2894b13961cdc2ff89470ed6129427c801714b613cc21785290192018449386870d52087c49d87dd12a60e0c4628d3902f22a6c74b86270cb206d40418097075a186200bc4f90faa1bfc2c58653124e259c2dc895302be1fec1f8836b038e32941c7839107b6005c11a82f71b0a135e26b87a493cb27644e585ff0212131c3b584a509f2342c0c544c7897e131c29886630371275e2ff846b0f921f1c40381c512a6275c4a581091832230c35181b90cc620ca4ebc96904ee251a4cdc57b013a1d460708ea08d2b13dc2cb421d901e0e0c10e4635871a03345c3869d0b9e0b422d9c443021614b20eec5b303ba18d22cec7ef15421cfc3a8838f174202bc34a859d1641265e27b857d0a55179e2c485e693271dbc4fc48f789f6344a21ac4350032005409f48c38f8e27b40e28cf083ff17e40ff48b58e621b6a441c79b06560d7a10ac1ed04291e2e0cb819302711a8e2978bf51dc20e8a138c7370d521a8c138879a8eff1fc43f98b208e4b142c3dd46a78f3a1a9c3cd471f81c2296440c81a51d6a3a32209c70508251c6e0e28a848da32cc45a2415b98b21c6a028c4eb0b1e01fc028815b194e0572361c5890afa1c5436846a781220d7a30fc37f1e7107260e48d3c8bef290c66983b68ad3100475e84010b8e050c781454f84fa2d64149453b8afa350219ac6bf0d860cd414244df871e36fc6c1836d06de006c6e744d589ee13ec3e083750782344c1d08103116a0262244c5f10b12327c240cbf90a6111b63438b02860f1fa4183444f8c1a1fe447b8e9b0efd10be2ff8c9c860f1a2418343d9884a283a1ebcc61122d0f4e2b2845b192e14ec449890b0232187a14fc29f0f390ece2f48ab6875f13ac2ab8611132d0e562be89d6868f00ac7294207891216e20ffc9e5105d07ce2c684431af6316a0f1c4650db5076e1e183750b0a12020d4c45908d22eac3f48d8882b7020c62c82070352056c22c8e54812b0ecc1a3808318b202520ebc3c306ea078a0eac7cf0f822eda0c1c7b70f5e0f5a095c3d30f660f62087c375149d0256103815a80df25941e287eb025228840c1894b00de04ac00680f9020224cc4b181d712c207542c2809512ca01bc1e287eb02522884095800d01f224cc080896303aa16142e6855503ae258423381db021e154a0edc58500de032449985cd0aaa3a9a0eac965078a1fac0948a21025600340eb896100de04044b180f912660124064815b03b630140ea828f0526020c2338207163615a42e68ea683b704a41e2878b142a1f3c2338b1a83af01bc0148027009204a41e2871b0b0e075c4b48e370e1a230c1f280a1092e220c25d84e703fd075e1e280490e3601bc014899b0b0e060c4a58027004204a433a81d70f160ed43e7827d1636116421741d780920f1460283e503aa09f414782c501061b74051871f091d04ae4b28183129600843f58129078a0e0459284ff180609f4149812b00aa1c6c2c38a6714320f942a78c130146116426f870d058a1a9c24b412b92ca060c4a5806f01e2258c0768933078a2c94149827d0fd613fc1c080c9004207cc094896108ce2c6c2a985550b0a)) (q (ReplayFast.packedGroup 6 0x2aec23640518b1e01546e5805082af17cc499404f955e05740ab804f15592b8e07386f495a70dac5694add99e61eea14ac29505b20f7a567c6fb1a952b2e0e18be6958f10942aec55d1cf1071e0e3893283ef2b2c0fb8b62958b08b45c142a7854e36d426d4ac386b21d2411f86fb17761e7448cc749047e0dc459b8c510e3a246414344858e8a17642424a2b92a6090c573459d87f628aa1fac7d507ea0dac2ce4271884a313c13849d585c22752301c3791e7105be3d6860302dd2b065868d0884971a7434d824b046e3732261c4f9098514863e3852088f7134c2ba847a8957325c2ee84ab1e952ae63ea8ca4956f13dc59a4aab8de62c647568e9e954b2fc45638db71ae62aac590499f8ae6038413d888110322d423fec7fd164d182e3d787ff133e1a7a204c60b08112a06118836d071d01460288082829f053c2474955880a230447542a18dc21f5c3bb8b5b03620be4141895515020d7415087390e8e34fc76589de95370d2c5574a91872636e4790881a9393362c6a28539184e31324c8c72d037e0e7a278c5bb111226444b4895313921f542b989331652036c0f88eb712c223e409c8ccd1d6a192408984f112ca18244ed419d84b20672543c10b149e1f344f2475786f603dc4f24621839618823a1c117019604e20b7c16f0e8635743ab8d8c950b3974748877e90431d4c41046f18de2349a346c68d05c21cd253dc4430b1217c42944a7989aa2bb44a28099045a2dea4e4c6dd0df627244b44a7189de034c2894a6784d62d9c359443b886610ea52acc8f0d422c4434f87471cfa19e41134a538ebe26924a0c917068614ba290c4f90a4225024a3c10b0b5a37ea261c7c7146e06045864343925e0d0c1d14481890214aa1a1c5ad16190cf61a1833d042512fe2f784a4834f27040d3893285eb12fc2618528839f0bd40e7402385ea008a00bc2f5002d05b60b68946838f071c4a347678ece251a18fc31f128d293e79b894694732dfc4a3488d911a251a51bcb85128d06060c08946946b29544a34a339752251a501ca03128d0a3614689468e331c644a342b18562251a434c869128d087e17a821e868b0d144a349419282251a279c4f3128d154617a8550944b0bd4512414985ea052250eca1d128d01160228946930326044a34a179d16251a50acacf128d28166d389468f430bd43d04a0198e2251a0a3c147128d27e651a894693ef31744a344c5898a251a451c8a3128d27d617a8f1493cf3c4c4a343098612251a36fc6df128d2796596894686370c6c4a349d99796251a452c8a5128d275e577894693ab3b3c4a3417d85ea05f24e8c2f51c8d272e5618946939328dc4a348c985ea23224ddcadd128d04860908946935f2ae44a3493194e2251a497ca39128d01ae035894680d301a44a342dd85ba251a189c313128d0c3e187894685b30b644a3436186c2251a171c2e3128d0b8617089468edb0bd43b6475f8ebe251a3aec75d128d0c4618889468ed70bd43b5407180e2251a16fc2df128d09d617a827480eb0bd403a436585ea0d92177c2f505dd0bc617a82f091a326bc4a343218642251a039c073128d1d963b2894686470c8c4a3425f84be251a128c251128d095e12b894684db09b44a3436386c6251a12ec25d128d225640383e68ff300d449847578eae35743bf46bb88662672313c34b0f1918360178b5e89e71a3453c449987fe24ba18cc26506ee0e82173c627128d0a26346828905ce08aa16dc2db128d0af615d82bd00aa1c3a109c319128d05a6037893a815b13b430687f909321f5441c877b0d762a442798c8d04ee26ec047864910de234444a8019031202b4435821302d126ee2ba8de691cf1fdc473463d8c7a251a4d5c56f169d26565dc896293130d74771463d8be618f24abc7cb181228120cec19d128d1d8e39b876312ad259e06d81ef0a261d642e289de92b70de474e49579512251a49cc20b13a9241e13e8b3292030d6469148db81d23312465cb0d07021f4244bc749112d23160108a86916b0d6c26b48978492384a447cc37139e222242fc7370e9a1acc135c26b128d2116137870715c520062188bad17b11d062c489888e5b28cc4a346eb92ae251a35fc7eb05f911b627b84fb161a1194703846c8d53031405d852e8cf70e74030839e89a317c4418432b8f4a0cac3cd44798fae28020d8c6eb0eee134c26c84d105f211e40d8883f10720a0c3d787b10fee34f435f890b00da341a23cc6eb0eee134c26c84d10c221854443867b188a33f4390447388f236cc2394695932a251a12cc259128d192e345800c8c4f07144fb426184c2251a166c67b059901b6309806c8c3314b429584250b7635fa208c8eb119610422ffc5bf1d6215822d0c8bd120232fa2adc57d09ee1fac4e444f39d36023c5a244f1823e2214447867d0502236c64144c78cfa0a046f241198232210a260cf35128d01662ad829300b112463f7881b0f3620e42dd8a7a8913319c1df448590361fcc59544538aae144221dc675085610c461544398e1624f2217cb1d12a50cee5ed8438862f13c43dd85a111250bf62be89c685d70bac32642f98c1a34c2175c59b0c950ae617e82f9177509de2de8510844f2fdc288420b866e089a072c7550e821be421580e4838f07142fc8c9a82df0bac40e8d5d0f66091c1c740cd83fa274201ecdb50079) (ReplayFast.packedGroup 6 0x15a400046cb823603242c5885712da14f45c089690ad2055c5fc8a0b1386343460c8c631e7a21a400689cb179e1a3436584f290af162c08d80c90e02296c2f88c190a62109442b896913561d246dc49ab91c2134242bc5f10b16207e2988a5b18fe3cf229cc243047628444b4411b872e046c4b2853912da15a45528b9312c616ec340c0fd0c0d14e61218969047608b45b3898712c206ec21bc9b112a506ee3f4837d140230242dd89ab12c5046e3f4813300420e5c1168243047609041188969086e158c52c839106d21ecc3dc836b06de254c433888b0d0214e4089811b0f5206ec041881f12da280460485bb169e258a40fcd730ad2363440f8aa5067a01ac2dd896301fa06e2340c4370ac60e441b589530f660da44b4885712c61a046048b9312d930265008b671e3e1c6a340c9690b76166c500896d103a35cc3a5868090af0e441b589530f721ecc4b48bc90eb2215c2dd8681140235cc4b6443792d225844c2896309d615645e48515095e10dc4678bf1171515960838b0c88ef116c2b28476980b18943134c0381ea041c0064a0b8bd6282a5fec55d12c9214620c885097f303f40ab85308d6f106435b8aea85930b7c1648180960b07741f44aeb901a106442c40d789ee0bd406b4a538e6e23846dc8425076518de5368a53105907860f08636952305d400649338c0224ca29fc0e10a7e2d42502c17514092a3e54787d088a713ac2294a8f847a0fa2544c397071e03a41b6899c947f1b6c3148464814f09dc469404d82e205d40bc8a350302003402680a692df0944410c25f0019029e03888210106081427180a684eb1f1411540b9804e09d400680b9021d253608280f30019189e427862710a524ce2f684a487a71d2437140f988b609e41e940ed81f203b40064901882e05c40f248358cd62f140fe80828413081451f4187830e08220d7c1af126506d60da8932836f06dc49941fd83fa24ca102c205126517e62fc893283f707ec499406b80d624ca0d6c1ad126501c6038893281f303e44994107820e24ca082c1051265066e0cd89328403080449940ed81da24ca07ac0f5126503ce079893281f703ec499407380e624ca2fec5fd12651806300893282f305e449941a1834224ca0b9c173126505c60b8893282ef05dc499417582ea24ca211c8350845217641a885c8c6f20d431b4791906a1e423c7c8350f1d216642c896e909f213c4b7485390a625ba428c85112dd215642a896e8c5b18b44b747858f0a25ba318c63112dd1e1e3c3896e8837106c4b7441d883a25ba20fc41f12dd1086210896e8c5f18bc4b747898f1225ba425c84b12dd2126424896e908f211c4b74419883225ba3f0c7e112dd202e405896e901320244b747e38fc625ba3f2c7e512dd2036406896e8fbf090c54843d38fbe0f4a469c7b5185506c63ed81b0835314cc0d448018fbe2baa3e0c67512990c5e3ef83168adb1f0446943cd8ada0f3216ac7df05a900ae4fa802a8def1c0454443a98baa200202ccbcb00b102561d480948de31f7c547451b8ad6146a101c2031e21155e3eb8e2e89db1f7c37844098aae102223dc6ff08f5013e1e2804e85db1bdc17644c78dee240213bc7db098d07ce2768276808f011c0f94041802a0102311c7070c452bc627d8af090771fbc41d457b8af62c12426c8111099275625189d4852b096414a418187060602422c68310890c1e1be8306808b01a40224bf7961a38aa049c80301252eb63428bac89870ddc26144838216120a558c7e7156129361ba8a4c97eb15ec4b04bd181322fd2517c683145e078a596cb2d1295024e3ad80929227255c4894bcb80de28ec2998464819b033449946258c4a25ba5dcc7371bb515363f5812f0c5615322d8c5b1060517ee2fd8766881b1fec3ea8b37081a20ea5a0cc8d07262c445a08b2080fb01f451a806904be0c8a5d4c7710ef230b201cc39700720e3a016c25f00592d7611682a31b2a0e8a256c4a9095a1a823e4c4fd175118a6314896e8b7b1f245ae401781b2038400b8932815b16f405646058ee627c21a1c52b1a1a0d0a250c4f90b16178c29543399d2e24ca050c32319020ce41b382f3014212842518f1b0c0906e60dc8932836706cc4994a278d0e096c5134bad8eba293a2f6c5ed12652eae27c88050b692ea61be8cde970b1fbc67045eb8bd624ca272cbc509c92e0e14c86d28ccf199c26e84a48dfb1d3437e44c1888a13025bfc0c901b2055c4cb4b5997a62bda59fc7e914d638723a8c96912961d444b041318262030428085b881cb15bc0724b358bf224cc2dd8dab124d2cce11f8e82859f10ac2188433059d059606d8164965b0924595cd8317a62bdc0114b17962e252a593c3ff15412c6e11f8b8c962f12644b1414b9296052c4b64b13978625b2580ca3504be084a577c0011275292e72889689043097c4c0463d92820e8c212822d04410426084893285ab116c16a45d789ee15fc73d419d8882179c0ce40e581ca175a2fac249104100ce07380328be729b42fa85e5148e2384416433d949624ca184c20b039a1a9a015c43f00563c4207ec0fd12650ac63a58e8e805717cc184863d193a2c340838071056214c4066802b067926f66da89bc9577008c5794aad83ea36d45af4a11838a3c62489c441122603c427d8d0880470ff4011893288db28ec38486831422))) (q (q (ReplayFast.packedGroup 6 0x5060a0830b12c1050608e828b020233b414e81690a66040c4a580f1078a01842358465028209fc3f48a430c961b6c1158e010e621e3a0a0c0fd0206252c1fe811d0516040467683c500c203243f283b71442106420f814112a60b0436e84e112da2cec188889712d10c4630f83df0a462984178430b8206252c08e806101ba292c4ae427f853a05a42b188c4824f049c0a0834484130a2c2c68055098a0aec0938dcb07ca0ed20ffc9ad127507e64b4842b0ade1d1437c84b3075232c434d87b5153a15c44a5892707862aaa0dac06b036906ee2218a41088225a42128d33003e073c52083ed08d607e418882df001a0eac4a581bb124e048c18e41bb804213e4607860914820fa420581bb12da363c5c7862483f30fb41648313001a03d40db41bb804220c439b86f303fe1a8434d88e1049a08e433987b50cea29044818a970c1225942b380aa831308fc37d87d50ae61fe475b8749185e0d641b882ed15c21c7425684db14e623c46568ad910d505363ea8cab0df61d241ac8ca5015a126a075c69101d632ec52f882d14da1f143e3880309e103ae1e689610df6323c0a685791d6e2cec41885bb1d6a03ac52a8431031225942758bc913920d5415282ad04fe04dc204899c83132cec41885bb0af205f40f88c6501b6192427481390c12044c4ed417d90621f842f68601094a1a243c2868d1672253400685ad031505362bc87d30f561f543eb87d91dea319459d896506ea20c42dd85ed0c02144c25280c90d121e1434683a316721ae2095c96312c205340958c8f0ae63adc09985f30162058c5fd883112a606f43e387bd0fda291c32c8663094e059403984c9084a11fc5888549019e32a45e089651b62089c2cd80aa82cb329406d816503de23e436841638ae604cc2dd85f90cb6193c59a80db12ca144c3f384631411053626584dd05da291c418865d0be504ae4b0812b05da131c1b887490ff212b426d8b370e3a23c445482868257323c4b18573026617cc058812b01b62c442128bd712ca13ac59a8bfb12a6329447c8966825717e45fd8831037a1f143de8a47100607f4102807301060a64369833f063d02364a6806b0371006600c8927011a25a437d82430256053413d8962829b141426f412b811a25a412186fb0032249c1c7803b15021edc1b78ed3082639cc193889a811b058c095829d070e00641e48927003a02345418961007606240a68953163a05f40e3896c82fb0064493829d070e0f240958163003a02345418961007600840c4814d12a60dac3828a810d061a443fa867f16a608b41208ed516fe1acc46f8965084a11d42678d7311ea2b720a6c683149e053406480d902ae1b3452082c9001a05d410481b2829b1a0c09d83970722044c116836914521acc3f4800d161a18cc4268da2811b0a7400c801d0d2204ac1c383c9124e258c0708701150209ec25c890914b20534116823b06d2254c44f8b07061a1fa404681bb03f22a4c4b64163853a006439b816312d200741c383c9124e05f44b0803b0616258c070827b0972242409d823b06d2254c0898b670fd20ee44b68aa108310c2e0be873702c625a4095818916ce21a44b684f915420f8c312880b0bc615a44a981790b7106264b08019043e249a0bec29d00321cdc0b18969003a2a04095892708d605344b185890bce261443480610b6e055c775414d8f5a038413d84b904821ee443885150eb2235200ec9270aaa2fd42b985670e0e258c4b28463003904ae0958737029a25a40b1c6fb0486360a0a6c12b0032249c14e838707920534000876116ce1d6c38088c9047626dc2528c41054a0da41b5896104fa254c4bb87e902fa27720a6c12b0032249c6c7896d0b6e2d9a095c019124e15e40958969029a258c07087750032249c0958969029a258c070857900022d3c0e28efe829b2a0c4b08d2d000204545f6412b84860e3c1b58953072e0364000816317f5046e2c580fd02ae14aa00cc11b019200644b180e701d20354095833d154a25b42fc85390e020e3c1b4836b06da254c4338807114e06cc0dc814d02ea25a457982c900e20032095c11b0032258c06a80e90e0215ac42b8a8110e2237c095822d048608ec4b48a1116ce1a0c4c385bb0d66258421284d308a63d12095c11b0032258c06a80e90e0215ac5408867114e215c073838f0f720dac4a9812b12d205342dd85ed0c02144425284250eb6273c4d38cbb0e0e10644b08337135d0536403883114021d8c198885a8257039c010838f06d6254c403856b01aa03a40998a5515e6323c73e8431151216642278419135e129430087668033046c380813300421b2c42b812b0aaa16042c68a8112ca2584008801901a2053443387e1114e06241c78ae706d2254c185833714022fec4b487371b050cde464885b1a4a0cc659b8286831308b4121823b12d22d9c34186b30a4a284200cc505022a14e401c40118032004423d412b8d96215c380850502360324099812b022a14c429c8425007236fc008896908f63bac4b0412b8d96215c01087010a0a046c0648143025625a41218acf15e6294c5158d8309be10941be880717f632546718a970b762e9c4b2412b8e021b2c0a188570236032434181c5103e16ec4d2875b150625842ba890d0a6a07ac0c4886f06aa34943b78b37066e0cc439a823b02560b8c4a9485792da) (ReplayFast.packedGroup 6 0x131619e84c481cb17642a3403392c601e404a896901ca25b4351803313a5039603c809512d2167c2ec80e5080624822cfc96903f225840698df3129502563648079104e025226ec48316f61f9460a8e28812b02544a58a8d12d112ce147861e812b02544b4894b0e8a0f8c4a9880d0592055c498841906fa05c41f4808302ea01ac102800d020e06e2249c2c904be290426e800c87df0fa41f3c62901810c463ec816883fb1bcc3a285d90ae63aba04ac1fd1296258c04a85d900f225a44d6859f124d07f64b18095080225a40fc8920812b258c4b4807903f225844b1809502b628720c3c5730de61d145df84b282b725340d3867112a5034e14e833d01f627845e640958de61d144b188131296052c1f18953101a0b240268095124e15cc07087c306220ea46f78239049a1a5c28380b31bea25fa059c0210712205c3dd4095867a03b40d9407980f224ea045c7e5101a0c7c20c85b707dd01e64b480b303fa02544b68b3b0162265405885f30e92232411f8b3b00f2249c58c86e512c21f8404589650c520cc4231858310a61e142a5888903be061a045c573047e1bec06d8b1108621d243728b191792171448c81ef1662260c3cf4079816217cc4648b3b026601e44b287e30c521614198864f10a622241a58785155e2ccc4b083c30842056a03cc749047e1bec2ac8b190dca0ab462886a10e3a005403c8b3110ce17140698dec80f321dc48a803f00f2022c3c141878cd62f140c3409592d202cc04a83e70b761d14493866f12c607f41cc892312a60ddc51b880d0c7a03dc00683fb883227621f3c96901660254493866f12c607f44b48b8d02921d14249882301ee042c1fd800d1b42254c16f880d08320f9a337c5d90b3f036c2b9859e812b25a405981fd012a162c08184930b7614141cc8342892725a45c6874514ee208c242c3fb12a502564b480b303fa258c0fc80950bb2121204ac9610b1e25941ba83c315ae124c2108094890b2f2406984138df612120fec94b03fa25b459d80b10826249c06c89950ae619a2209c1fd12da02c459d894b132a104c05882430df6039c5cc89610fca19a42c785590c9e2592334c243121d193e0588b3b0c520cc43358a9b10a5104e0588b3b048616ec2f8888912c637f44b287e30c52161419888530f0a1e1c7418aaf12c219bc2108c1683fb15a44a540b3927602cc351896c816725a405988c90df608fc4f8875317762462059c6a3016625b205ec7d90df62eec38e80aa816702f449389690df602cc4a581fd12c6055c0848941158a062a0fec94b0e8a249c37d8505082616ec202822d011a07f410280830c9e254c0d3818a811b06f41bb880d0592023433444058df61d142b984130b8616ec38e83a91d6e14141108c8f10f62cc428788eb133a230420283cb037a079c0fe8205027e2b640418035064a2d12209c203104502ce4b487450df6090c0598b8d1776205c3f08df7133e088438e869d02aa258c33987b70fbe24fc2be85891b9a119438a8b69082502f635180bd12d91b264b680b10be50c7e406831e8ce3203416446698c9e05c4041437182e213fc2d481b8817b25a449d86fb017a1d4c0a4837112c6162c7638bf886e325a43a98813067a232429e81f9171a252c4b085bb01f6163c51282ed06ee203426581b90ce219a402e884b11e502f605e833d12960dc44b181f9129603ec4b0858f07861f940eb888d074a048c12b800c840735fc40d83f708621fcc3fa8954817b24ec19e89690486204c05e8b8d0b76080a20ec41d01050ede3c48aae85ab1f941be841907720edc089827d05a91ae620c89ae898b055c2c580fd09891a8e2fc80b111f507760ee86b68cbb15ac5be43838e521c9c4df42c987060b22179c5f916c5002600482f31601196e406885507ce214c4b587e08c9f0ddc27f437182120ed40ab89410b120dc2043c087195a04e2325c6e70eee27c21dcc7e508320ee230fc41f076d1746406841915d60f9c2dbc7a1076d05c6406841d02e113fe406841b09fd05c60b883e88b5301ac04145a38e86267228fc51f089a33b46d145718d0a096452788cb1395133607d83a480c71334031455b8c52214a2a4c03b08f5148e0838935037113fe16d83e689e313fc532800c89bb05d41f444cf8f6e39ca262c37117f112d62be80d687b317ec1ec44958a5e14ac01284948937045426888331832230c24ac66303711236351883088eb20c440188d0889f200c3af84d087bf201c2fd8a5f1a3e0f663af84a484a70de412983a284e715fc13985a903c10eee0c5852d045a0f621dac10902ae0d0a1b8c02503710cfe2938e56866f2ed41634019803224ea198c6290fc6213a17ec6290fc60bf218fc7e510a10c761ba8b9c86271b242b78928862315cc6fc40438206393c0218b6086171a0c2da42c7891a384424a41e1956e078418140638eaa17440318429096909d61db8e591c02108a005c00b12960f04396400b92c205044938bf50faa0a2c030837f09e6083c004800b01920e1c086827512a61fec1b58ca511f22d4c4b6893514da284465d8969010e3414089830b04560b1c188840b14d62d0c2ad896486231fec1ee85a310790c2e1bf87bf0d1631ec1df427f92a609d616f827505910506030829d020605a41e28101023a252c676828b028208240938961077628a42b188c50fc9)) (q (ReplayFast.packedGroup 6 0x220c3d240bd806625a43a286f3017902361298d9f0745011614e8927011a258c022825d13c2040c1d240eb92da254c21f87f5082619fa022c94b124e02344b1896d10c237844a58745124e0f8c4a986f3008a258405ec4d30f361dbc18f40458ce203f42c686190f9e2c340458443008902364b6856b0b961bcc3a2851b129627bc7574005927625a45618005006615e44b486fb055e2cec04680a303e202f407589650fc604dc2dd88310e6e2384317817d0cea2eec34d822d084a062c1d980c90afe380c4b0417d92ca0c0c4b0803b09a62b6c6a6813d0f4a0cac0e5835d183904de27b81f10af2331c486860912c20c0c2bf8d63077503ae0f885790df6263c0188505131a1d0c16880eb10621cdc38e8ef70d3608b46e6818b019215ea075c2d10a0a1bec2dd89a5121a1c5c4ce8c7d04661a7a05ec5790266252c1e480d9048628ac545839302260da41dc40a38df60454418873711c2027c4a5810912823b240c5409f8df62b52046c005006615e44b486fb12c602340f8898f01b62ca463b85cd18ca323409c896112ca331c27487ab0226309c30488ff13b502361578969006600140998963077a252c37d8b3b06ea0f9404f853301461c440468933105202f438b80eb045a0e8c4a681ad05c20c82075c1ed03ea1f5c4b486750af21bec51183cd177610c444387950ef20ab44ef81371919023659d808d10621cdc4708bbb0c5e13f411685b903360e8a05ec57912d21bec58783bd12963adc2dd8933121a193475a86490e2e258426c80bd04662d7411386990c1d02f626589690df6288c5dd84250f261e6423c82ad08b20762051c375167605f439b88e109fa2bb44a2894d1a9d027e4b482af000a00cc4b18133077a252c1ba85790df6164c4b280bd0e2220042348961014616ec300833708a6139c04f8eee814700cc59d808d0ece0b1c05184e6817b2cec4b183bd12960f9409980bd03ce02342dd8829199a268407540bd89d61f641de894b07ca15e437d8eb7161e102422f88310e6e1c7410b835506ba2d7464783cd1b1602f210bc4eb0f3a1e9426984d9015618fc3098eb5042d117e2dd893310523ad438b8d9701d50f96417882d0bda23821dec5790df6090c0d280e1191e17245a041dd83ba0ef21b8c41907c900164b48ac3000a0abc1b88927080f0dd41e1899086e325a4019894b04860aec4b183710e6e2cec41889a50d7228aa1b8c2430df62cec2fd8a2b0d720df425284f905eb0bd434e42bb8ad6039c2d7400592d22b0c49382af006625a4002816781f6247a002c6fb124e2cec4a5800512c6045407e88310e6e238455f84251b71023e1be86710d7203b449982ba800b2cec49380050e6e1f9437d894b0ad6236c121829b12c2008441885bb12661ce45a888a10d722f0452a89530d260dac3dd89b30c160f3c3ff8a1f166209f4140888b0d121e1436d846312ca29a46138d5a800b1bec4a5856b11b6090c14d89610042204c6c18bbb0e3a1a8434e88810862143c28587af0cee0354568899d000a235c44e88bf08be101c5c889650252161c231854b0c1216940b38649011e2e2215dc2bb06e10abe157896c886b15e42b08b870d421a742e7867717b610d2157c2af00662bbc2bc8b771372254c304880d0fca1064430885288272a1405783e287cb05e41f441e38f9613dc0f142af855e00cc4b48aef12da249c04d83d386ea0c761e1867a85eb19cc33a87e10fa10aee100808a83fb07f44a542af806625a44b18aef127625b42ec856b14e2104a0fecaef12da100432e41cf90ae24ea0dec1b5192206e20b8c6f312d1035e1fe8af281871f8c2ad40bf85ea33e204ac6fb0e8a2b240de85bb04050146557806f078a014203cc6f30e8a01e2045c17109fe020a03ccbf11b06208c40e8dbd0baa1dfa029c25d078e1332019c07912d202542598033016225b43a980e5017e258a019c7e50066025403c805301162cec2f88a95039e030c314857d066216dc06b40c392d21bcc39b85f1124e2cb424184d5182a2f44578800c817f187c04dca8d1295014e25987e50066249c04a807912d2258c0fe896d1676014c314833110a60d2c20c842112a6020c58e894b078202fc415872714fa1dac14984bb164a19b4689809b07ca0aea05fc07912d2025401984b312c607f44b689270fca2cec029862910a610644a98b1d12960cc406d85730b7622243978ea70639014e4b48079012a00cc259896303fa25b437987491676249c06d87e5165a25941ba83c107ce174441581cf07a625840298853109e108453e80830e160a4c2718e450cd9014e1e0837507ce1f9460a86090c5a020c02984e30bea11a452e87d10a06001c05f80c308ae0aba2fac10f02260b2a1e9c3c106ea0f4c61782931a69174648d896483fb249c2fa894b078207f2259c09500f225a425985d1016225b46f9894b0c3f0dd41e0867a8ba312cc0ab88fb011512ce351803312c6025403c84b30c5225b43f2849912960dd41e085d1144912ce4b68a25162e0df420c880d07823c8c1dc43e78fca12ca045c96d12d21f94019809500f237cc4a58375078228941dc808b07ce17422dbc7270ccd0fde2b983a90ea63ad466b8b8707ee206c21982370fe626722cfcb7912a500ce03c80330b161f941e28141009e01fc147841f0b7a2edc0ea8c531a1a0574328865f10a5) (q (ReplayFast.packedGroup 6 0x1d2432a802312d905364a5819902e225a43a48249029a0d641cc8b5905da12b45b889fd1b6a005443c414d829a25a455d896c829b06644b08a4b12d209240b88749029a2d64493414d92761c2c1498505000a1f540b4895d0b1e01541e28559048a0b0c22c8e5514dd01b64b48005153e08fc0b887d50e9218442af8ae1177a1dec52b806d1ded01961ac8969047e00140b887490ad602b403e814d0e3a3144350849d0dee0c54176843311661dec6b88c4505ae0d44032406d862a1ed429b806d18990666002817112d21d244a5896d197625841248bbb033224ec00c8359004615ac03e88db015a19a4645871d01aa26720ccc9690e9209245dd896d0e161fa41498abb000a05c44b4874915c21a7433983af1762259204bc097037105d64df8383176205861a4878e8293118460e88d71b260c3209bc1031c9e314a09ac4031c12001206bc0990919032e11683e1029102d605a813880fb17243aa819a80c704242fe8449128101260f681f50c8a04da020c113026a2d32019c7e10d121e14369402f84860aea004c36b17fe22ea002c03312d20014004807d008225840248175167600bc06b894b124e2c544b187490df229e2017c7e109a61d2437c879b0ede274c14e82490d3a05a43398293005d01264b084d312d21d242ba86f90cea1c3c7288bbb045a08dc031869b0dc60c543cd87a50656258c3b8834f05720bec024892703e20bac72d89df019605840cc4049929627bc08182bd058a0e840248224808301f40048005006625a40208175923a25b2020c0410de61d2459d817512c6035c53c894a82eb05d449380410343036c2e681f10af231dc663813912ca18240898e1913b505d606b89d2808311ac14e804102ea249a020c6750de61d242bc81f1177608dc34d898f062a06841258041019604fa0d0c43b18c905d672889d28173245c29788f7074501f603e894b001200144b48175078220dc1f08a13017105d637987490cea1a740b9c22d07c1049e2dd89331d6a1c5c4ce8867042a2d1203ec127124e01f40048969049205c43a48b2a824f00144d6896900fa00244a581270a0a2aea093c9690012252c124800512c605c43a48c2f12c20154728869d0fc21c2c33983c505260b0c4c986d280fb01f44b486f3006600243a4800512da249c023894b024e0424512880d06ee0e8c129822d04c62c3417a412792d21bcc4b185cb07ed01f6004800512d225b44e980478de61d244fa824910f5011640681750fa20fa41f6841b0e660bba017c533076100b60068385140900260228b3b000a00cc0168963005e002402387e5104e252c21783fb0d72089c2fd84a50d1e1f22023c969005e002433a8133008a00b44b186f31676001408a863710621cdc4708bbb0d3613e41168425157e03d4083800d0fca33b414587d10452011c2dc884b0c6218bc244404782e6068451a8212801300cc0178579026600140238969006600bc00487e10266011401689630de62cec00281150bf620c439b88e109f201f4385829315da300c23e852e80fb165c67c4009806600bc2bc8133005a258c02280050012011e0f888271296036409c8113085e0df420c8b3e801313dc0998b3b1026045441888e10ebe18bc481817902ee05cc576800d00e2148c004807f041900be0168963008a00140198969124e26b44a5807d0a66085c23487e502820f14113895306d600bc4b0858d00aa37246f1812701060d14023800c805f0f144b486750abe0a74188846b09a60c5c2ae845b1db23564214870f04fa00bc37482c1129e083c41042278fca2cec1be841904332c1435b42178a66249c4b186f316761f840a083c50526072c4a7896109a6085c1d8876f0f0a1e8c3cd89a5069e1cdc4158849157a33b41a38916842f0a4c3f087cd0d1600341f38e59114a020a03ec92700de0012016c96900660114002802d00fa07ee413894a80fb15ac070807d015717344828a8b13e6069475a8c27086608e4442407d853a15ac0708b2f191a008437980ab0cea07cc03e895306d6242457b899b0472234c5ef87fd0f76315c485899d07a222b446b80b7066a045c22e40ab8ad603845978c8d00421bcc03e895306d62bdc49f809d133608b411c8aad12c207ec4b284eb199a02ac3fe863f0c260cac4ef41fb8e160a4c3f28b3b0db22ec43b787890f0a1f343ce8933069e20bc15f893d10922f8c159407d967619c41be841906e2022c1f488e100f900b60198969008a001414e8927135a252c0b487e509d6241401e896100aa072c047802d12a507ce219824d141d049e1f3816d04be33b2016c12712d20a74188856b0de619d41b587bb0ffe1ff401681ac824f0f140768127144106b64f18bf1071e08e46de899d192a17240cd402d86d625a44f1829d062219d43dd87fd078a15ac1e783d103e606b410782390432288c13e8425129e0034038802c83e70f1406a80b70726044c116815302da076610081fb010506b63ff81ac83970f14149894f12de257201ecdbb01d200f20d6c99d0c160e34597419b8862335a01ec56b0de610ac14d89a303e611ec11c8dbd1716325443a803c82fb097467440bd903220545a5407d82ea01f40064045800a209c019886112d21bcc4b68005008a252c0108d8f01d6203405e896108321ae418f837d1262124c3b7808b0f1a153c1b18438826f) (ReplayFast.packedGroup 6 0x2fdc0858480803f07bc47c89de801700944b480470016055c021894b02120dd431e400b804a25a43a280050fde002c00f858b0b122b245e189270326065c2bd8960803f00944b48745000a3a544b4800b004a2e543a280050fde011c564809b00d228dc03f84c300fa2fdc2948aed060e204400f4025801625a437d829d008e00144b685f1004a252c04f844f017615f42c4896512c21c545a180a30f8a1ef402e40bb92d2002c12185f1008e374452987c709a10096002896d0be2002c4b4829d008e113c012857d0b1211944b289610e2a2d0c1ba818f0fd201743e287cb01ad01762c4857d08ca002c14e80050d86058436b402592da011c2f8800b06860324030810b020603dc006892706f21484069802513da02ec4184025800a25b42f8852900160a740238961017e01740128ae509a2088c16c847502261ef46408423077d034e4038bfb01772bb439b807c813f25a40238a2b17f61cdc04f88e081031294407818080ff011c1a1810b17ee095c26182df00b901f64b486fb000a1ddc5dd829f16b501961ae84d680bb011c29480bf004a0c82021c00b12d21bec00287ef04861f5414e8505171a1d145ca8ec51552323c2dd81551dee10942ee86730f6e166c1c987df107203243b78e870d85002e49d8047000a25a40058589008601743a2806500fa011c0be894a80cb25a402e874510260014032843f1541019602a8589008e0f140a089bb1bc6013c006825f02d90176023896d0be22fcc31d800d04a20f141044043800a002c2c4804712d2010c3a2805d00ca01f65508069890a0ed465b894880cb0014409885d12d21d1437987d50b12011c5e185bb09221ddc146894b128e2fda02ec96900861d144098005001616240158aa08087011c0fd800b12da27b42f889690de6249c2c48047070e010c21788310e6e238427c8a5b0766300c212869b0cea2bb2021c9ed0be216245fd88e109f2296c1d98a7b0376013405d810c8017011c4b4800b0b1625d402e874500ca040c1e38043026e393c0ae8dc91c96354c5578a35068e19d41484065929601741c3806480bb00144b685f10b1601745fd896112d201bc0a08b43009e14ac60c87e9052601fc04081d5152a35ac0f1405d808e238427c80be8017002c02e894a801701f44b685f1124e011c034842f0be6002c24d849509f22382005c047000a002c60140698be225840028969008e0f7c4038bfb07b212d427c8965017e2d0c33086630ca60a34607891102f628d4498808300d22daa03ec07d0197011c413407d92d200143a287ef1026011c5648bc30b76252c200843f00da0a3460180c1019a204c21f804700fa15f405c40c1837206cc0388a9081730b6c3d4841501820faa03ec813005501b64b480050faa1bcc3a287ef008e19d43bb8e350612324a032c96912962a34262405d808e09745bd80f709060014005800c808f25a4023805d0a0a0e6402e8505000a1f544b4804700fa05cc0328b1b047e05c40aa822118a21d2438e8a9f06b21c0c2ff8c7d12160054453876880bb25a4023823f00ca00140b8874901720174065892b090e01b2065c969000a04b4023406d80ba00144b4874902e2019405c804702e6142458d823f02aa1c7454f83591256170c59888a711de0a1c153405d800a25a43a4817100ca01b405c804702e62c6c11f815518a21c740bf83f9080616ec1ac80fb067a06e402e830505ae22cc24e85c312c501f6023896900fa14141cc807d00da25a40028047153e1c0c2bc80cb131624a40f085b104e5032e2af806d00fa1554081812512c901f600289690e92019403680b9008e2a7c4b181890ab2249c03e896481731fbc2a08962808f001403287ef02e225a43a4893b008e032c2708bc31592254c2dd83ff0806252c084837701722b141d140cb80ca07e44b140479276011c00280650fde25a43a4806d01a6032c4b08bc3159216242dd84030212094c24040cb800a011c03287ef102625a43a4896301ca25845e18ac90b76154408c83c1149a043c14987e91cce105c06580cd18ce03040d94119800a01943f7896915920ae432540d3927601b4023800500ca1fbc4b489610962034a036c065000a25a4516894a808f01944b48813008e252c3a480050fde15044b18135021220da032c96900ca01b411f8c2f033501b60a6893b023201b20b9c00502e206644b4411992d205c4032893b0e9205340b9848680db187c4b1406580da019400289690232249c096c189073104660a6837507860464002814d00ca25a40368a9f00fa25941e187e906ea08fc3ea87490ab23bdc26386730ede247c1ce81bf043606a436d407d87860dd40ed8ad7052e06fa036c14d12c224ec1e0837500da249c08c814d06ea001449d83c10faa15cc03e8a4d021e1c2c14987e903be032c4b28c6903523afc36a834b0845032e3858bb10db21a241a5878e80fb05344b4874901962eea036c1ff0299019603e806d12d2001454f814d12da25844b2806512c60784402827280fb053449d83c106ea26b4493807d023319ec4b1407d92d21d240b880050faa15e418a80ad00fa04b44b286110232190a096c14d06ea0f0400289610faa25a429987eb0bee102c4738b2111b211746ab870b021e0a4c09686d91a260d2c4e841998ef639ba0a6c14d0332252a0cdc703073106664b48249185e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc0678373118e1ff459789de806b229c5a2803506ba2e5a005c9270016011c01e402f9c762cc2005c003001624140178169124d00be4b4802f0005002e0058047124e00f6203894a801700144b480030012011c005893b124e25b40b4803d0c86258408980550086254c1ed87e90395010e1e28807137622dc07681d902a5002e4b480030ad61bcc12188db0086002c53f80030ad625a43798005015a1fec3ea80d501d201346478bc1059e2952026c38b071a035400287d512d2000c2b586f3015a36f40d68c950cee1fdc392861c80870dbc06a83928017000c2b5800512d21bcc0568c8f0012011c52a843111d63b745444009800600143f78e1f12d1000e0058963000a00240218003067a25a4026804700a22f0c2dd8079129603ec0dc81b300e6057c032806d12a501960328179010101b64b480050faa1bec5e180791296170c38e87ef17b201b420686a10d3a2f4c219850f0a0e19dc16880b7093a23ac64488ab10e602245dd828680db08b41e184cc80a328c4004c04300060cf4026896d0bf2011c051895300a2252c1b589690486001437d8ab900121c7403e8db9191e0e4c06480d50a1a06cc0af806c80a303ec028892f037206cc470807102ee0032004c0470146254c4b4873700a2252c121836b07260324004406d86d625a412180050ff61bec02388db10d6219c61488a707ba0a1c207808910dd014607d8009837220c40398a468007013402189270ae6000c1e58051001101964a680c080a325a400283a90fde1bec564874517861c742e1807900d90026021804700060134493896d001217e4403894b059224c44a6809a800700140058969009a1bec49385730faa254c00183f507521fec75b8043008e10145648ab90e8a0254119820303ce170c0c3850f0d2e23e4028813f149200d44be4003800a002c4a98969009a1bec4938573053a3adc021804712da002455c85f91296000c1ba85f303ce033432c86630cca024477980870e6e238441284570e3a01f43f4829900ca2584247849708c61b1c0988cc9077e003412b8e0080cb00ec032887f027a26a40a44087808e010c4b4804d000a002c49383750122021c2fc86fb0faa20c452380730992109422a846b0176062c1168a0f025502ee4a6839b05b20c82048c5ad020a0e8a043c72d129a0e7a036c04700da0aa203cc6fb1b72143c440406d808e00144b488b105a621b2004c96904861bec02385731d6e002457b40518ae61f541968086809b00140268091129624ec4b480470de607e43a2806d00f225845e185c30baa1fa40e589270f86061c34b8507016501360238043000a25b42fc89690122252c49d87d5009a249c19e806f01460144275895301920354074892d0ff60dac65281b3037219d433b86791852057c038806b0fd20f74676840b176d0136023804312da17e4048894b127602ec065895306fa201c053809d0ea201340da8aa307d102762b98969008e02743dc8afb08661a64004c00904f5032e0488005129603844b486f3008615cc19687d506d6329447c89e315ee027404382391bde23a431c40bb812200144a580e10ae625a43798047008625b43ea81e7019a2d7c19280a712a60dac47c89e3013a266c4de40a7900e24c2051c807059203b4060409b819a0302048c0cb12750176710800480b70cbc00640438086002c4b1805b03fe252c0738051800a25a4005893b12c61f540238169078a15646dd89eb12c210cc02a805106c20a3c0b682c3045a1c2c1c9809f16b5016e02180050016258c4b480470df601744a580e7172a090c5cc896d12c2163c515880712620e4c3db836d06de016c34e869f10d621c439b8425192a237c2e28dfd12ca11740948d5712e627ec2318d1d0cae18ac619405d8086011c2034043800a002c4b187d512d2011c493857301b6010c4a58af512da1bcc58e8953100e017449d80a70ea2302c6f7824d04721a5c218893101220a4c05f85c50a0e026c05180bb071231542c187bb12ca1fdc2d140bf914233346f6899d12ca1c5c3c786d881770014005896912c6249c021894b00ba24ec3798573014e036c605824d0472024414987510e1637bc21886970faa171428380a307121e2c3dd81130fee26744bc811712c9028e4b4800b12c610c400286f30faa011c25c87ad17fe2674478877311ce11bc353409192d2002c4b18005124e010c4a5805d0de615cc05380db1816093411c8def0ea21ddc5ad80a308761e6c3ce809f0b062f7c0488327097225944d4878a814f1d1c39c809d0f720db41b78bdf15f6171435d40a392d2001402e86f301b615cc3bb8b5b1aae07cc22c809f09722bdc04e82391bde1e6c21d842509963154306848e813f1ecc1b6836f10c60ccc0a2405d8de6036c2b98eb71102090c6fb87470e7202740d2836d0b8a2672021c0470086209c49d4043800a249c005896312d2010c023896d0be61bcc06d85731d6e01742dd85130a322db443e846b014e058a02ec005124e002c4b189690086036c2b981ef0de63adc4b687d5008e01741e58bfb0e6e238438e8def0b3210c4034809b81b615cc3ea81e900ff1af456c88e7133901a66b88a1b0f3a0d5469e405d800a249c4b1896901b615cc3798eb70faa000c4a981e702ca329447c813f027208cc15188e91916259a021c0050016258c2ec8e20804b) (ReplayFast.packedGroup 6 0x1c041ea400b961a0174252800d03ce150c07a800a8013252c4b68375063a0024021892703220dd40f180ad052e0a1c3f48165055220243c28a9705190aa61ba8297032202b411581e30fd2129409285ef0a760a343c482f1101a10647918998854f0f0402c428789e6007a0f1c191101613e42da40438012249c04c83750fd206440b28043031602bc586829f03c6202425f41e3853e14bc404812482cb0a1c15380370001007e09284a5014e0202004c375063a0dd43f48191003e02b414b822b03c60aa40b28403174200f42dd8cef05ca00243c7828c82cb059401e41e3852e02b4493828710ba0dd43f48191005e042c12d84f3055e1e3c252828d03c6178c24f857d0a9a2f14041401f803e0aa401e848b02cb0644084815702ca16d4159c18b09f6058a00fc2870fde0644017801f146e08cc24289c4803f38a449382a70e022fd43ea811712a6258401d801e855f00dc143c1ff02fe061c143820904862c3414f8bd10e561db2154c2a7053a011a153c375069a19ea001c51f00050a8e63c8002854313c4001429f8616000a14dc5710005071e0e38002803b00740014299975a000a14ac4c10005024e049800285233a94001428d945e000a145cbcb00050a1e513800284e309c4001427392b6000a137ca87000509b63ab800284d711b400142679226000a132c88f0005098e2eb8002833b067400142618c06000a12fc9d500050976533800284b70a54001425984da000a12bca1700050956130800284a72bfc001425192ae000a127c9e5000509364e5800284971d8c00142498e32000a122cb670005090e1358002847f27e4001423985ce000a002c00508e508de51980028467293c001422993ce000a112c9f70005088e18c8002828f051c001422184b2000a10dc6eb0005085e42f8002842b280400142138e82000a107ca1100050836501800280b301640014209908a000a103cc370005037606e800284071c6c00141ff9506000a0fcc005067507de4e7800280cf019c00141c5838a000a0f9c44b0005079e2f3800283c3188c00141df9606000a0edc8b900050756002824e8397147400141bb8d2a000a0dcc5e1000506b651c80028357299400141a995fa000a0cfc5ab000503fe07f800283372ecc00141998e12000a0cbca3b0005064e4a1800283231a0c001418f934e000a0c4c9870005061e383800282ff2614001417d9dd6000a0bdc977000505ce0cf800282e32394001416d8356000a0b2c6cd0005058e4e6800282c321a4001415f8c66000a0aecbef0005055650a800280af015c00141539a52000a0a6cc630005052653a8002826f2a64001404b8096000a09aca61000504c64518002825b2acc001412b947a000a092cf3d0005046678e8002822f1b7c001410f8636000a085c9d7000503ee55a800281d72d5c00140e9941a000a072ce410005037e703800281af31fc00140d59612000a069c0050e45032e6378002817f300400140bd8eba000a05dc75b000502de3588002816b095400140b384ce000a057c26f000502b612d80028157111400140a78eca000a051c76100050276223800281371aac0014095889a000a044c6ad0005021e357800281031acc001407f8d6a000a03ec6a5000501e6343800280e31a14001406d84ca000a031c43d00050176220800280a31c34001401f994a167449189590bb61cec00f890b032200d4644813c809b2ddc4a9404789162bba021c80b0c4a178c27c8206807b13844a9403783e2174c5a48960805f000c08489e50eae256c0068bad1d4a018c026400980061a0c2be8c5f152d001634880038012258c0018047000a00bc4b68cbb140e347c470402f800600bc2e9805c805f00244b18003008e00140368071181a00144b687ef0006000401780371c7205a201bc005124e010c5e1402f80062bbc000800512da1fbc0048963008e1fa4149803701fa05a40e585330c2225845de876f0762078c339802e806f000c5778071070e3034002896d0fde1f544b4800912c6011c4938579178603ac2dd85bf0b9e0df41468aa1180603040f38171007a014431a8b9b027204fc0898037167e102c6b8883a807b25a40028003154215e45e185cf0b7e00244b1843512c208e4126838d007a04e40898117156e2592038c00912c6000c0238aef12960974084818a80db045465d8a6c80cb04245b9404392d2001400186750faa1b841fa87ef0af216fc2e78065103a2eec3e08635047202cc5cd8043177a2e3c74d877d0821019600185cf0b7e00143f7800912d21cfc05e8819164202bc26f4051899e24fa026c5eb0949010e0018579000a00243088641016a294201ec00912d20b446e6869a805f25a43a280050fde206c2dd852f084a037a005c5eb0a5d0026001856b12d2011c005802f1276209c4a580e1015625a400287d5000615ac379800b008e0024017896d1276209c4a580e1165e02b404e8aad16b21d446f780430472093434b8953007a029c6b888430f361a9c2a7879d0c7e371c05f4043800a1f544b480030ad61bcc6558ca5015a00bc023835f1916277a01ec969000a1f54001856b165e02b400581ed00fd00be005800512d2000c2b58009008e25b465d82a1005e254c40381f707ca06844b0402f800a1f544b480030ad61bcc00582a1015a3adc6528cab006a2cc40178233154e)) (q (ReplayFast.packedGroup 6 0x2c0218035038a1fa40c8893b0032258411d88c907e2134c152895304fa0df469287a504061dbc39b86db105a11942a28cbb15d5016601a802103720a440c38035004206e4005894b00b2078400485f9038a1fa40c8893b003214e4464870107e20a94132883112a609f41be8a8f119a1b4a02cc00b0042252c01a81b9038a00641f8895301d601a201ac0210372002c122803500b2252c03b800912c6039c0e2801912c20fcc2b7883112a616ec444851309d20c1a03bc00912c6039c0c8820d05750166122800912c61fa40c8818703120a540c78221084a33b40068203156213a44a580e712c627a44b24035801609140048963004207143f48191038e15ac4168831197616ec49985ed011e1e1439a868d05ba03b40ec803512c2134c323860910b21084041806b035e061406280b8806b00244b18191030e26fc0f289648067109405b40218012002c3f4892712c6252c2b980e100422c744a9837d040613a428a8bdf084a16ec10a83fd003209ec116817080431fa400589270012258c0708573038a00d44b080770042087c49d829303e606640cb805900661dbc23280cf0162030c13583a701421292067c6ff09a603d45918d2e80ef00244b18573038a091411f81c7106224ec2a485bb1266109c38b853e806b00244b1800b0fd206440c3819b006a0084161806912a60fc400c8293035600cc16384a505e2080c280800d01be08aa034c187038a1fa4004819106fa10645478895137e1e840bd4021804200244b180e10ae6002c0e288130fd2064403485f90fba254c1be8203046613a42cc84fd17be1d6454785df0816239a034c00912c603842b9800b0fd21f744a9837d040613a465d8bdf0b76081a01ac1c5048a20c40c485bb1b310076212813480170afc005801d12da00244b185d90b4e101a00ec96d057e002c00e80090322258c2ec8035062627042d3824303b6011e2ec8df901aa32e201ac00912c6176415c8547030e00244b18191048605540dd80b7014e10942528bc71016259427e829e803b0a2c004819112c625b4493801d0bb2036c5898ba10806090c06a400b857e059c00582bf12da011c034828b1276258438087e90322249c01a803b119227c42708be90ede254c13e8a3f15d501a615f800b12da061c004828b12761c041ba87e9032200d427088c912a627c420c880d0ede064a023c2bf05162bba005c2bf02ce1f5415f800912c625b449387ef008e0a2c49d800b12c21c1401d842d006a13844648ed10e9a13d445a86050422170c4ce8069019e0c3201ac00912c60dd4121818b129a069c14b827e80171f54004896312da249c145893b0fde0dd42358701085a0ae458985c3001613844648509143618143bd8865121623b401a807709b5002e0c389270012258c0c882430016093c05b8e3112c90a2e1ba87e905260a9c41b83c102f631a20dcc28b00aa06e2163c1ab19d90b0e3f481910f122e0a15fc00912c625b44a5849902410af638f8c8685731cdc3a681ba855f02c43f081c50bca189433583b7109d0aa606489b5016d0a6e0e28cc901950a464a583fd003109ae0e280a308e1099e6fc80d515f108de1bd80f3049d076e06480db022e2492050c7e709fa080a005c00b0375001e0048191048a090c12e8249041e076c25e833f08a20c844978117000e0282106c9f303ef08b4212808083cb09141078bdd031d064e4df8a8e82eb06bc0f285a880c7018c03f40eb9976029641781f71265011e4b681750012258c3f785410e6e029402381bb02ea00244b187ef0a821cdc0528d150ad6064412180eb15de25c44b041758012258c4b6894b03fa1fbc24c85410e6e08da052c06d0325019e1fe865c801706440c3817480130294004800b0196019a052c94b014a0022005c7e9038a002c27c85e915da080c1c0820d001908ce0e2883101ae028c252420d82020a420ffc1150d01074665d823882ff09140e2814719761342085c2990466029c252409d8aea2582004c00b001202742c5802b02160a2c00c410b8016099c00c409d8016002404e828b039d0276004800b04ce073a005c00b013a02960e2826b0fd2141400c8023041e09142f489a500060a6c09a409d801606440e8817f0017002400580a512da27d400c81f304d6203404e8953045a2b4a052c00912da042c00c80a508022bba085c00b03220a4c0cc826b04aa00cc00fc80b003d002e005810b03fe141401181c504d600620ffc00b032205fc0e8c0a3017612945d5894a82ff252c033c1c504d6019c14f410b838a05fc085837f052e08842798ea315d905fe0c8824504661fa4586800d01730e04101400b8012002c46e896c801725b400481d10042002c4b080a503e6065c11b876f10ba119439b86ff0afa1242052c38700320f24200802b087e055c2be80b9014a033460180c0801707fc0bf819d014e02f400541d1924e00241068c070fd225b44b08d8f02de2bbc12a80f4820f025408381d080170964005420d83fe1cdc02e820d15de382c00c420d841a2c9c4b640f589a61bfc07a41e3848a08cc0f1825c808b0e1402240f58332064407a428d81ae0492143c4d30a920d642128c25010109c608a820e83c709140e2826d10620034293892e82df0ffc6c8816e813b06640c88193016e1c9c04e876c82cb02dc0aa812481eb064c13880b68087) (ReplayFast.packedGroup 6 0x7142684063804e249c03980df00c5016603680dd00b202643e683a280c7001c3bb894b01b20ff41c887b70aae1bd41cb8247013d009e0398927017224ec049824300c6258c2b980db004e25b40e28245106208e42dd8cbb003b146400e8888804f001c2b9802703623922031c0070126029c4b687ef00c6324c30480d5004b01740f38589033a086c25f802481ab001c37387db08ce2fd44b086bf01aa2592049c007129615a44b681c5163a254c0a38215197624c4444879105c6024a05cc25507c202e2031c0070eee2e1401b806312c902e614e8073124e252c06c8b1d12a602e44b1857311c625b40a38215197616ec44480f38a32109412b40b99296249c0398b1d12a602e40bf896c8173001c493894b00e603643bb8d8f1afa10042dd80f5072200643db86f112c101ce03980b9000e24ec3bb86e71192042c4b681c501e504be1258830813707140848115074620c4159809b0a5d042e325800681e7092c418882d197617e205cc0b901bf01b41f040b9800e1ddc0398927017225b40e280df12c615cc4a580e1011e1f742dd895316c620c465d837d01960cb465e833881bf01cc49380b912da0454282829d1296008c3d6800912c2005c1cb8247019f0e4400386e70eee1f6c3d987b706da218c2ab820b0289002606e8c03001102e63a68b27129501ce00389270fb6033c4b185730eee1b9c05c896d10ba1fbc41d8bbd08161824039894b0486010c06f893b15de062c1ba81a7129a03cc4a98a1b04b608742dd8339042e033425284b70cd9037e0fd8073800e033c4b180b912da249c2b987ef085a1b9c3bb87db01c222f45a9807312760af450d40b983a2071a039c00704aa033c4b1892701c21ddc3ed88130fde20ec0d18b5310ba2ef420589530c1202e41be89af06720584252802100e6260419180cd106a28d42ca812f120102e6003857301c21f6c3bb883b0d7a2d4c3738a450172332a067c02f000e09c4493896d01be0f24577804b08ce2fd44b0800702ae252c08588c5019e259206fc007124e09c44b6829d01be012c2338bf512c2042e00387db0eee1b9c3f78bbd0c12218c28286bf12ca185c22d86f104f21b14255867d1aaa0ccc085828481bf249c003827112da1ddc5c2896509ee1fbc3738bbd0c2a182414e87eb02de119c4b0855309a6044c3d1857701be0d7a0b7c0dd1806098a067c7eb072a033c4cb41679806002a0b1c16f129505762f185b8820b001c2518c0481e70e8c06480f3020a0a8c13341538e26054a086c00714c603d206ac00700761ddc22d8ae901aa358413c872116a9042e453874b121503d600387ef0eee1f5c41d8c930b8e35cc75e81cd174903be00385750fae134c373896d0802174c1588d731b222dd429a864d0f5e07ac4ef8dc71abd012600384d30dce3534024864681d7001c3ed877705f2134c6b687a306a61d3c39e835b1a7e277c62281c11a99037e00383270652307a06ac00711261ed427640cf81922faa063c0790442021a062c177018d030e22d800481731ed449c407b80f60bda052c0070dce1ddc2bc80a4814f09140f1826d04de0a8a052c1b10f45028627b811904c61f8c2bf8d64811f001c07086e7011d02463f581c51ea1023e0d282ff169d020e2dd820e804f001c2ec87ef10c6324c5e181cd0e761d2c06d85731c1e168200cc58900ba084c0be87cb09f6032408681ab004e24dc0408401003101de110815c80d3001c3f2880d0f4d018e13180f7019215fc27b85b300ba174c0f88579173e1f8c4bd8bc304861cdc0ae800c80b301b40ef404b80ba16240ab819d0a6215942944043846e1f3403c80910019008612a8051014e018a00ccbb90721002e29787cb09f2042c586400981ba01740e5852f01662c32003c01906ea001c1e18068800f0064010804b001601640218009000e071414f84e912c60644493893b0626258406d80770162020c2dd888917921e141988964810701640058191003200244b181c5053e13a402580070042010c3f4892712760c4c4b08077016209ac1ba882b0196028424f859509c901de06d8515084a109c12e830d03de144c68c85c5045a35c4125808080b3002c00c804b000e00244b181c5053e13a42b585cd06ae00243f4800b0032071414f84e90096001c02c819112a2020c0b18b390b2101a61ce89ff02c501664b18c65124d001e01081c506ea1fa40c88167124e24ec4b0803b0e0a001c2fc81c7046620c446480a104960aac2328906800f1c140c88007119237a4143404b8032002c0e2829f09d20dd43f480090322061c104804b00b201a421280770786163c0f0808301de140c0b1800d055e2b3414b8274810725440eb812302c501de0048963124e15cc06d851480d3022405b829b02c501660258019041201641e180e913fe003202cc00912c60684493404b830e006400581c5053e13a4004896306ea1fa40c88167124e01642b985f904663324025816305510166004800b0032258c2b58249030e071414f84e9006a32ec03482c300b216ec4148511084a063a02cc209049207141ba87e9032208cc06b8cc9001a0bc40b18b6e806b0714052402183720a2a00cc021037200d41488059006a00840dc800b129601dc2fc8043038a1fa40c8893b003214e446483f1054a20c44a9827d0196092c1be80a1046901de01081b900b2))) (q (q (ReplayFast.packedGroup 6 0x640980008043001401080090026040c5f2893b04460132010c005002600240818be51276088c01e8052800b204c0028009129605040e740059026001400fc8571295001600285750031001600480070dce00144a583ff123a2e8c6b982b11b2216ec340801b8a0a00644b28865119e001c26980c2800b204c4a5801901de006449d82551296204c2828005000e10fc00d89651cca15743388425001617f42f58161094a01c4040401b801213dc2c086070a5a04b450585fd02be12940c0802c800b001c00484d30dce35cc1588d9110ca233c002845b02d1006600480071276067c4b0401382660022007c7e3138d00264938027003e0024007801312c615cc06d8041080632e2009c007001e004c004801f0dce249c013801912da100c3a6881d10461ec43f887f30b76176c48588ef004211ac2c48119003605f44b2893b0192159c28481ef09b5008600386e70fae119c4b082fd01f2259200dc58900ad003e00f80270d92001c493800f12c6002406d85730026090c00f80271382383c023895312ca1efc3e287cd0c521ada007c0070026090c00f86e70fae249c0138505003624ec012846717ea258438982fd00760554114896508ee3564252845b084a12a42cc880b09f218942f1815d04f202dc0fc86a9001e0a8a00dc0070026007c013801b08ce0bf4039401b804201740f3821b0949004e004801f124e252c06c801307fa1bf44b68019804e00da00bc7e5020a1292009c94b0012007c49380270026258c4718b1d12da254c05881468027252c004801f004e005c4b685690025005e0e280b1048a2a52009c007124e00244a580d9003e1b9c200839106da0dbc5c983971ae6171c75e85bb03aa23ac00c8013003622445fa8961027e04ec23b81e9023d0026003801f0dce009c004893b002e1a8c4b68029119213844f889530ede0ddc40687e508322bac1f780688053009c017824312c6056c0c54017801224ec00f80271296005c29e8040802f001c4a580091276007c4938027038e25b400b8963029609a44a986710086022c102806b036a00c406081bd02f21c4c12c802902c201fa021c26906fa254a018c1c70296081403584e3036a06f40bc80ab04b2058426481ad0949005e00386e70fae1414025846717ea258417e896508b609e425580308013037c00f8927004e252c0048963002e1264020c96d006f02c41324017924e009c00f894b0012258c0e3812112d9002600386e70fae14140ab800908ce2fd44b082fd12ca116c13c84ab006200dc05882f30046005c21b403792da27d45d1403182ae09c44b68b6512a619c46018167018202540668a4109fd007e00386e70fae249c0138579003e258c01881f101b631dc4c785cd121a323409c88fd0c42331a018c007003e258c49385790dce009c018893b15de071401b804109ea23243f28043045a02b405787f9054a003414182810152219c5a281ed161e049c418807d0535010e0038027003e258c018893b124e15e43738aef006e01043f288c9038a062c064894d191a01e4130828709d2144c28a87590b76034c41888cf04961dc443240418486010c107818b04ba16ec5ea40378af2252c01b80e1048a083c2dd8933034a146403881f68063007c4b18927004e00c406f8037800e15e44a5816301c225b464687dd038a254c3f2837d06e21adc11986090b76191c324808f03da2ea2018c027124e007c4b181fb0af20384018820f0b7603cc499403184aa25b42e58be11bf205cc21f8737011601ac1b18322803f001c4938579004e01240f880591276007c3f2803109ee02842338961161600ec020813c8063001c031894b06ea1f942bc891d12da07140f88031131e25944c68743006e254c20c81dc806f001c166822f1339007e0138927009215e403280a7048621844b6803716ee26e402e89530c12086c1bb82250cb60eb400f4065800e016449d81f10af2252c0e78d2d163a25844a980a1044d016602c891d12da0714031894b0fca20dc1ba848309aa03dc15187d080c7001c2bc86e7123a25b40e281f1131e1f5c06c83fd163a2a2c3d68391072e254c08983690f6e0db412387e508320efc13e86c10ede1dc442c899d0c121704663405984aa01644a580a712da018c01b8b7701ba254c51b800c80b307c46c78b1d12da254c10a85bb134a24341298960809301245778271022a0164084809b031609cc1bd83d680b3001c0e2893b004e252c1e48adf12a610643f283408093249c013804900f601b402c803512da1d340324059821201b4430811500b2041c046407b8a0a252c0b1896d0046071408a800912c2005c1c887dd06d2254c1b88232809300bc003807b12c2134c138896d10c2095414e89270af21b9c3eb802712961f9404c801f0c123534323804903da07d42df85cf0e76206447589df0f5a2264192877902d61e343d1831f0652371c0c1895281331f9440480bd000e0a640388ced010202fc21284f717f9007e00380270c4e1f1400f407b84aa0174004805100fe17ac0b04073804e01b426e406580ca167a031cb771b1e254c1d5894a804f001c0138073124e1ddc37380631276122c464896d014a02644b1857301b609dc0f784f50f461e7403d873d013e2b9418686cf11d20a0c4b3409f800e136c46988ef0a2617144854099800e1b9c3bb824b0127) (ReplayFast.packedGroup 5 0x742dd8933169e01c405d80c9004214cc58f8425026a03ec0d480890166164415b82b502220032010c169001100760038003003613ac03381c50dce1f5c41880d70e6e028c25283150b3200744b0801f88b62cf4269855d04f2184c1a98cdc803b00241e2805100aa04ac076801d0166003467681230a02031200ec009078a0b04162828f03b2025c1b2401b80de002200cc00300ce005665d8034801f002c4a5800f000600240e38255048a0a7400a855902d1005600180e7038a20c42dd801c8023000c0738bf11082033a007c00900060a744a5800f120a05a2007c0030012002c2b58255048a071441885bb126604d42128b1f00dd002e4a5896d00161264001400b92da252c0908002800b07f4001c963000300241e98009000e00042c5894b00060a7400280c901fa0404078811d00c20a8c00585f102da017438980870dea0912005c009000a03f4001894b0ad225b2002c0090002128400280cb01250016004800700021284001829d129625b42b4853d0236012c3e584fb0e2609340b24003801224ec0018141001200042c585f117e6053400680b502da12841464003801224ec0a08009000e001400084a10b16252c015896d003224ec3eb8169009e0f142b1845b051e04342b687e5083e14ac29685bd0005001600480010942162c49d811b02ae2fe43e784fb029a049400680b50512013a000c0070012003c4b084d300161c4c04e80050002029c49d83590dce03ac3d28737029203fc3f2805a801f002400281030b1a04da005c009135a0012000c00112d900162828005001e002c003801306b21bbc4a5801f0476008c37a89b715be2ebc42d82ad01c603441b688af05062e2c180887500be06340ca890d007d002e0048007001e001414e894b003e0914008809d0e26258406384d3023a30fc00585bb134a243429a807102aa07ac4378089045a050c2128dd71a7611ea005c009000e181c0058ac712c90046004824500ba094414a8131023a2b02007c009002603f400285051296007c13881150476008c00d803912c200441cb400b80ee002a002c0051296002400387d700321b9c2ba800f01d624ec0b48015078a08b416a8ae712a5003e00480071276067c233800112da071400c84d30aea083c31b85bb134a32ec32382570c121094292800f17f9005600480070032134c000896d127614140b4814108b635642ae8b9104f2109400a81f9157e04d40e9401b801216340be40058012001c00987d7000200644b686ed0aea09c40ff896508b6134c5c882790aba0d4c00d874f095e0c543268acb0c8d000601080010ba6169c00480050042000408181170099)) (q (ReplayFast.packedGroup 4 0xc0038001001214cc2348015038a15ac122882d041e16ec499860117922c7c03880c9084a04d40448259049a1c4c67687e502461f4411e80110402139c50c800902a2053a008c071035e0c3c39a884710921e1c0ba400d800e002449d86e712ca003442d801915be09f43f1895306fa10643cb400d800e0004122820f126618040388153041e24cc038824512ca0a540488ced001a096c087825f00d60d9a007c0030026003c00581c5053a252c00f83fd003615646fe80110b7602c4415826b0176005a00fc037000e002414e8021067a0f14531896100a201545e6812b01d900763f1864e8027003c005894b0002002400380030ad607143eb8067003200741f8803512a6007c2dd8933105201c4009896517922c7c0648425026a03ec04482b7056a25842c8815908b63952009c003000e004c038856b0dce1f8c011896109a624341a98b230c8e070c3b7860917ce1cd442c808505d21072011c7e300e2014407d8087016a31841508044803f001c00481c50dce20c406b873701460c54252859902f2008c2348965003e25840128027016a03b200fc003000e13ac37387d7003d009e0048003038a20c40518051004a032407689eb00f200ca012c009036606dc10084e701ca01d2011c62f09fa303a00ec00300020024033856b053a) (q (ReplayFast.packedGroup 3 0x2c0028965001a232411d8adf10b60ab44a98283002202c457182f28023001c00188c90dce1ddc4c4879d0e9e1cf430d8c930596072441f400d8006071c0418dfc800b000c0058001001e24ec4a5800501ce1bd40048007000624ec00280e70b0a04a43f5820f0b7622240388091049a04d40aa84250e2611fc3c08516800b00242c285f9003a001c0e286e70eee04ba000c0070006003c49d894b0dce15ac00281c50002039c2e682bb00ce27cc5a38513045a08c4120824503a210944a98831026a020403f87cd0e2611ac46984a70832257a000c007038a24ec0068533002a000456f895306fa10643f282188003) (ReplayFast.packedGroup 1 0x2000c00280e9000d00160028000800f06fc0044005923e0022001c3c30011000600380030dce252c007893b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482298 : (runProg 6 (evenMask 217) (s2482298,get4 s2482298 0) p2482298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h27 h28 h32 h56 h58 h60 h64 h94 h96 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u91 := (R (R (R Z4035 u27 27) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3132 121),(R u1 Z5 1),(R u1 Z5 1)⟩,Z795,Z1519,Z2375⟩,⟨⟨(R u71 Z330 71),Z3385,(R u71 Z330 71),(R u71 Z330 71)⟩,Z921,Z1848,(R Z2511 u33 33)⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,(R Z1097 u150 150),(R u121 Z2109 121),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 (R u91 Z1277 91) 121),Z2253,Z2824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3183 u58 58) u190 190),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z847 65),(R u91 Z1598 91),(R Z2408 u39 39)⟩,⟨⟨(R u71 Z368 71),Z3472,(R u71 Z368 71),(R u71 Z368 71)⟩,Z976,(R u101 Z1892 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z520,Z3868,Z520,Z520⟩,(R Z1127 u94 94),Z2150,(R u37 Z2716 37)⟩,⟨Z683,(R Z1338 u122 122),(R u37 Z2290 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3236 u64 64) u191 191),(R Z164 u3 3),(R Z164 u3 3)⟩,Z878,Z1752,Z2439⟩,⟨⟨(R u65 Z424 65),Z3604,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1020,(R u101 Z1938 101),(R Z2616 u179 179)⟩,⟨⟨Z574,Z3994,Z574,Z574⟩,(R u71 Z1167 71),Z2202,Z2760⟩,⟨(R u7 Z713 7),(R u91 Z1422 91),Z2333,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z264,(R (R (R Z3316 u96 96) u120 120) u124 124),Z264,Z264⟩,Z903,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2478⟩,⟨⟨Z456,Z3661,Z456,Z456⟩,Z1056,Z2052,(R u60 Z2649 60)⟩,⟨⟨Z600,(R (R Z4067 u32 32) u96 96),Z600,Z600⟩,Z1209,Z2230,Z2796⟩,⟨(R u71 Z749 71),Z1489,Z2354,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3142 121),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z805 u96 96),(R Z1526 u32 32),Z2382⟩,⟨⟨(R u7 Z340 7),Z3412,(R u7 Z340 7),(R u7 Z340 7)⟩,Z944,Z1858,(R u121 Z2525 121)⟩,⟨⟨Z485,Z3769,Z485,Z485⟩,Z1103,Z2124,Z2677⟩,⟨Z653,Z1293,Z2260,Z2850⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3198,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),Z1724,Z2414⟩,⟨⟨Z387,Z3501,Z387,Z387⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1906 37),Z2579⟩,⟨⟨(R u91 Z529 91),Z3948,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u7 Z1137 7),(R Z2164 u122 122),(R u101 Z2732 101)⟩,⟨Z691,(R u91 Z1372 91),(R u101 Z2307 101),(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z181,Z3246,Z181,Z181⟩,Z882,Z1756,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z440,Z3611,Z440,Z440⟩,Z1025,Z1957,Z2626⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,(R u71 Z1174 71),Z2217,(R u56 Z2766 56)⟩,⟨(R u7 Z722 7),(R (R Z1446 u96 96) u124 124),Z2340,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z285,Z3321,Z285,Z285⟩,Z907,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2483⟩,⟨⟨Z460,Z3668,Z460,Z460⟩,Z1064,Z2064,(R u56 Z2653 56)⟩,⟨⟨(R Z620 u5 5),(R (R Z4073 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1235,Z2234,(R Z2800 u120 120)⟩,⟨Z759,(R Z1496 u94 94),Z2361,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u121 Z3150 121),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),(R (R Z1574 u27 27) u32 32),Z2388⟩,⟨⟨(R u7 Z344 7),Z3430,(R u7 Z344 7),(R u7 Z344 7)⟩,Z950,Z1867,Z2541⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,Z1109,(R (R Z2138 u58 58) u170 170),(R (R Z2695 u120 120) u124 124)⟩,⟨Z665,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2270 u124 124),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨⟨Z155,(R (R Z3209 u94 94) u122 122),Z155,Z155⟩,Z866,Z1729,Z2424⟩,⟨⟨(R u1 Z398 1),Z3522,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1001,(R u37 Z1911 37),(R Z2591 u122 122)⟩,⟨⟨(R Z541 u67 67),Z3962,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1145 7),(R Z2169 u122 122),(R u101 Z2742 101)⟩,⟨Z700,(R u91 Z1381 91),(R u101 Z2316 101),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z185,Z3259,Z185,Z185⟩,Z891,(R Z1760 u97 97),Z2465⟩,⟨⟨Z446,Z3633,Z446,Z446⟩,Z1041,(R u56 Z2025 56),Z2641⟩,⟨⟨Z591,Z4028,Z591,Z591⟩,Z1183,Z2221,Z2770⟩,⟨(R u71 Z733 71),Z1457,Z2344,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z290,Z3327,Z290,Z290⟩,Z911,Z1831,Z2487⟩,⟨⟨Z470,Z3691,Z470,Z470⟩,(R Z1073 u69 69),(R u57 Z2076 57),Z2657⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R u57 Z1253 57),Z2238,(R u56 Z2807 56)⟩,⟨Z771,Z1505,Z2367,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3178,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z833 u145 145),(R u91 Z1592 91),Z2398⟩,⟨⟨(R u71 Z364 71),Z3449,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z961 91),(R u37 Z1875 37),Z2560⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,(R Z1123 u94 94),(R (R Z2143 u58 58) u170 170),(R u37 Z2703 37)⟩,⟨(R Z673 u142 142),Z1322,Z2276,(R u56 Z2875 56)⟩⟩,⟨⟨⟨Z160,(R (R Z3232 u64 64) u191 191),Z160,Z160⟩,Z873,(R Z1737 u33 33),(R Z2434 u103 103)⟩,⟨⟨(R u65 Z415 65),Z3599,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1014,(R u101 Z1933 101),Z2606⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3983,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u71 Z1158 71),(R Z2193 u171 171),(R u56 Z2754 56)⟩,⟨(R Z704 u94 94),(R u91 Z1390 91),Z2325,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3263,(R Z189 u67 67),(R Z189 u67 67)⟩,Z897,Z1765,Z2471⟩,⟨⟨Z452,Z3645,Z452,Z452⟩,Z1050,(R u56 Z2031 56),Z2645⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,(R u56 Z1195 56),(R u60 Z2226 60),Z2778⟩,⟨(R u71 Z742 71),(R Z1471 u157 157),Z2348,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3359,(R u7 Z305 7),(R u7 Z305 7)⟩,Z915,(R Z1843 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z477,Z3745,Z477,Z477⟩,Z1087,(R u121 Z2096 121),(R u60 Z2661 60)⟩,⟨⟨Z635,Z4112,Z635,Z635⟩,(R u121 Z1270 121),(R u60 Z2242 60),(R u56 Z2813 56)⟩,⟨(R Z782 u32 32),Z1509,Z2371,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3136 121),(R u1 Z15 1),(R u1 Z15 1)⟩,Z797,Z1520,Z2376⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3386,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z924,Z1850,(R u121 Z2516 121)⟩,⟨⟨Z482,Z3756,Z482,Z482⟩,(R Z1098 u150 150),(R Z2112 u97 97),(R u56 Z2666 56)⟩,⟨⟨(R Z649 u69 69),Z4153,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1279 121),Z2254,(R Z2832 u39 39)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),(R Z1603 u96 96),Z2409⟩,⟨⟨(R u71 Z369 71),Z3475,(R u71 Z369 71),(R u71 Z369 71)⟩,Z982,(R u101 Z1901 101),Z2573⟩,⟨⟨(R u91 Z522 91),Z3942,(R u91 Z522 91),(R u91 Z522 91)⟩,(R Z1128 u94 94),Z2152,(R u37 Z2719 37)⟩,⟨Z685,(R (R Z1339 u94 94) u122 122),(R u37 Z2291 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z178,Z3240,Z178,Z178⟩,Z879,Z1753,Z2444⟩,⟨⟨(R u65 Z428 65),Z3608,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1021,(R u101 Z1939 101),(R Z2618 u179 179)⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,(R u71 Z1169 71),Z2203,Z2762⟩,⟨(R u7 Z714 7),(R u91 Z1423 91),Z2335,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z267,Z3317,Z267,Z267⟩,Z904,Z1799,Z2480⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,Z1058,Z2055,Z2650⟩,⟨⟨Z605,(R (R Z4070 u32 32) u96 96),Z605,Z605⟩,Z1220,(R u60 Z2231 60),Z2797⟩,⟨(R u71 Z751 71),Z1493,Z2356,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3143 121),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z808 u96 96),Z1553,Z2383⟩,⟨⟨(R u7 Z341 7),Z3424,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z945 91),Z1861,(R u121 Z2529 121)⟩,⟨⟨Z486,Z3771,Z486,Z486⟩,Z1105,Z2126,Z2683⟩,⟨Z656,Z1296,Z2262,(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3205 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,Z1726,Z2415⟩,⟨⟨(R u1 Z389 1),Z3505,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),Z2586⟩,⟨⟨(R u91 Z531 91),Z3951,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u7 Z1139 7),(R Z2166 u122 122),(R u101 Z2734 101)⟩,⟨Z693,(R u91 Z1373 91),(R u101 Z2310 101),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z182,Z3247,Z182,Z182⟩,Z883,Z1757,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z441,Z3612,Z441,Z441⟩,Z1028,Z2011,Z2627⟩,⟨⟨Z586,(R (R Z4019 u32 32) u96 96),Z586,Z586⟩,(R u71 Z1175 71),Z2218,(R u56 Z2767 56)⟩,⟨(R u7 Z723 7),Z1447,Z2341,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z287,Z3322,Z287,Z287⟩,Z908,Z1818,Z2484⟩,⟨⟨Z462,Z3670,Z462,Z462⟩,Z1067,(R u57 Z2067 57),(R u56 Z2654 56)⟩,⟨⟨(R Z621 u5 5),(R (R Z4074 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1242 57),(R u60 Z2235 60),(R Z2802 u120 120)⟩,⟨Z762,(R Z1497 u94 94),Z2362,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),(R (R Z1578 u27 27) u32 32),Z2389⟩,⟨⟨(R u71 Z361 71),Z3441,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z952 91),Z1868,Z2547⟩,⟨⟨Z493,Z3818,Z493,Z493⟩,Z1112,(R (R Z2140 u58 58) u170 170),(R (R Z2698 u120 120) u124 124)⟩,⟨Z668,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2272 u124 124),(R u56 Z2862 56)⟩⟩,⟨⟨⟨Z157,(R (R Z3210 u94 94) u122 122),Z157,Z157⟩,Z868,Z1732,Z2427⟩,⟨⟨(R u1 Z401 1),Z3524,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1004,(R u37 Z1913 37),(R Z2592 u122 122)⟩,⟨⟨Z546,(R (R Z3965 u32 32) u96 96),Z546,Z546⟩,(R u7 Z1146 7),Z2170,(R u101 Z2745 101)⟩,⟨(R Z701 u94 94),(R u91 Z1384 91),(R u101 Z2317 101),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z186,Z3260,Z186,Z186⟩,Z892,(R Z1761 u97 97),Z2467⟩,⟨⟨Z447,Z3635,Z447,Z447⟩,(R Z1044 u5 5),(R u56 Z2028 56),Z2642⟩,⟨⟨Z593,(R (R Z4050 u32 32) u96 96),Z593,Z593⟩,(R u56 Z1186 56),Z2222,Z2771⟩,⟨(R u71 Z736 71),(R Z1468 u157 157),Z2345,Z2999⟩⟩,⟨⟨⟨Z293,Z3328,Z293,Z293⟩,Z912,(R Z1839 u164 164),Z2488⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,(R Z1075 u69 69),(R u57 Z2080 57),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z629,Z4106,Z629,Z629⟩,(R u57 Z1254 57),(R u60 Z2239 60),(R u56 Z2808 56)⟩,⟨Z773,Z1506,Z2368,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),Z1594,Z2401⟩,⟨⟨(R u71 Z365 71),Z3469,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z966 u67 67),(R u37 Z1885 37),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z3825,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R Z1124 u94 94),Z2144,(R u37 Z2706 37)⟩,⟨Z679,Z1328,(R u37 Z2278 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,(R (R Z3233 u64 64) u191 191),Z161,Z161⟩,Z875,Z1749,Z2435⟩,⟨⟨(R u65 Z418 65),Z3601,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1017,(R u101 Z1934 101),Z2607⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z3984 u32 32) u96 96),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u71 Z1161 71),(R Z2194 u171 171),(R u56 Z2755 56)⟩,⟨Z705,(R u91 Z1391 91),Z2329,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3293,(R Z190 u67 67),(R Z190 u67 67)⟩,Z899,Z1773,Z2473⟩,⟨⟨Z453,Z3647,Z453,Z453⟩,Z1051,(R Z2033 u39 39),Z2646⟩,⟨⟨Z597,Z4059,Z597,Z597⟩,(R u56 Z1198 56),Z2227,Z2784⟩,⟨(R u71 Z745 71),(R Z1472 u157 157),Z2349,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3372,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z916,(R Z1844 u164 164),(R u57 Z2499 57)⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,Z1088,(R u121 Z2100 121),(R u60 Z2662 60)⟩,⟨⟨Z641,Z4134,Z641,Z641⟩,(R u121 Z1271 121),(R u60 Z2243 60),(R u56 Z2815 56)⟩,⟨Z785,Z1510,Z2372,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z3137 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z799,(R Z1521 u32 32),Z2377⟩,⟨⟨Z334,Z3388,Z334,Z334⟩,(R (R Z938 u3 3) u27 27),Z1852,(R u121 Z2519 121)⟩,⟨⟨Z483,Z3765,Z483,Z483⟩,(R Z1099 u150 150),Z2117,(R u60 Z2667 60)⟩,⟨⟨(R Z651 u69 69),Z4160,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1280 121),Z2256,Z2843⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3186,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),Z1712,Z2411⟩,⟨⟨(R u71 Z370 71),Z3488,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z992 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2574⟩,⟨⟨Z523,Z3944,Z523,Z523⟩,Z1129,Z2154,(R Z2722 u181 181)⟩,⟨Z687,(R (R Z1340 u94 94) u122 122),(R Z2299 u173 173),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z179,Z3243,Z179,Z179⟩,Z880,Z1754,Z2450⟩,⟨⟨(R u65 Z431 65),Z3609,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1022,(R u101 Z1940 101),(R Z2619 u179 179)⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,(R u71 Z1171 71),Z2207,(R u56 Z2764 56)⟩,⟨(R u7 Z716 7),(R u91 Z1428 91),Z2336,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3318,(R Z269 u5 5),(R Z269 u5 5)⟩,Z905,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2481⟩,⟨⟨Z458,Z3665,Z458,Z458⟩,Z1060,(R (R Z2060 u103 103) u120 120),Z2651⟩,⟨⟨Z609,(R (R Z4071 u32 32) u96 96),Z609,Z609⟩,(R (R Z1232 u96 96) u120 120),Z2232,Z2798⟩,⟨Z754,(R Z1494 u94 94),Z2358,(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z3144 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z809 u96 96),Z1568,Z2385⟩,⟨⟨(R u7 Z342 7),Z3425,(R u7 Z342 7),(R u7 Z342 7)⟩,Z947,Z1865,(R u121 Z2532 121)⟩,⟨⟨Z487,Z3773,Z487,Z487⟩,Z1106,Z2132,Z2689⟩,⟨Z663,Z1305,Z2264,(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z3206 u94 94) u122 122),Z87,Z87⟩,Z864,Z1727,Z2418⟩,⟨⟨(R u1 Z392 1),Z3506,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1908 37),(R Z2588 u122 122)⟩,⟨⟨(R u91 Z535 91),Z3952,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u7 Z1141 7),(R Z2167 u122 122),(R u101 Z2736 101)⟩,⟨Z696,(R u91 Z1374 91),(R u101 Z2311 101),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z183,Z3253,Z183,Z183⟩,Z884,Z1758,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,Z1032,Z2022,Z2636⟩,⟨⟨Z588,Z4022,Z588,Z588⟩,Z1177,Z2219,(R u56 Z2768 56)⟩,⟨(R u7 Z725 7),Z1449,Z2342,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z288,Z3324,Z288,Z288⟩,Z909,Z1819,Z2485⟩,⟨⟨Z467,Z3689,Z467,Z467⟩,(R Z1070 u69 69),(R u57 Z2070 57),(R u60 Z2655 60)⟩,⟨⟨(R Z623 u5 5),(R (R Z4077 u32 32) u96 96),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u57 Z1244 57),Z2236,(R Z2803 u120 120)⟩,⟨Z765,(R Z1498 u94 94),Z2365,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3166,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),(R u91 Z1590 91),Z2392⟩,⟨⟨(R u71 Z362 71),Z3443,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z954 91),Z1869,Z2548⟩,⟨⟨Z494,Z3820,Z494,Z494⟩,Z1115,(R (R Z2141 u58 58) u170 170),(R (R Z2699 u120 120) u124 124)⟩,⟨Z670,(R (R Z1313 u58 58) u154 154),(R Z2273 u124 124),(R u56 Z2863 56)⟩⟩,⟨⟨⟨Z158,Z3211,Z158,Z158⟩,Z869,(R Z1734 u33 33),(R Z2430 u103 103)⟩,⟨⟨(R u1 Z402 1),Z3545,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1011,(R Z1931 u166 166),(R Z2593 u122 122)⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,(R u7 Z1148 7),Z2188,Z2748⟩,⟨(R Z702 u94 94),(R u91 Z1388 91),(R u101 Z2320 101),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z187,Z3261,Z187,Z187⟩,Z894,(R Z1762 u97 97),Z2468⟩,⟨⟨Z450,Z3641,Z450,Z450⟩,(R Z1046 u5 5),Z2029,Z2643⟩,⟨⟨Z594,Z4053,Z594,Z594⟩,(R u56 Z1189 56),Z2223,Z2772⟩,⟨(R u71 Z739 71),(R Z1469 u157 157),Z2346,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3351,(R Z296 u69 69),(R Z296 u69 69)⟩,Z913,(R Z1841 u164 164),(R u57 Z2490 57)⟩,⟨⟨Z473,Z3706,Z473,Z473⟩,Z1076,(R Z2086 u33 33),(R u56 Z2659 56)⟩,⟨⟨Z631,Z4108,Z631,Z631⟩,(R u121 (R u91 Z1265 91) 121),(R u60 Z2240 60),(R u56 Z2810 56)⟩,⟨Z776,Z1507,Z2369,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),Z1595,(R Z2404 u39 39)⟩,⟨⟨(R u71 Z366 71),Z3470,(R u71 Z366 71),(R u71 Z366 71)⟩,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z3854,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,Z1125,Z2145,(R u37 Z2710 37)⟩,⟨Z680,(R (R Z1336 u94 94) u122 122),(R u37 Z2281 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z3234 u64 64) u191 191),(R Z162 u3 3),(R Z162 u3 3)⟩,Z876,Z1750,Z2436⟩,⟨⟨(R u65 Z421 65),Z3602,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1018,(R u101 Z1936 101),Z2610⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3987,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u71 Z1163 71),(R Z2195 u171 171),(R u56 Z2757 56)⟩,⟨(R u7 Z707 7),(R u91 Z1392 91),Z2330,(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z247,(R (R (R Z3312 u96 96) u120 120) u124 124),Z247,Z247⟩,Z901,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2475⟩,⟨⟨Z454,Z3649,Z454,Z454⟩,Z1053,Z2048,Z2647⟩,⟨⟨Z598,Z4060,Z598,Z598⟩,(R u56 Z1201 56),Z2228,Z2786⟩,⟨(R u71 Z746 71),(R Z1473 u157 157),Z2351,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3382,(R u71 Z320 71),(R u71 Z320 71)⟩,Z917,Z1846,(R u57 Z2503 57)⟩,⟨⟨Z479,Z3752,Z479,Z479⟩,Z1091,(R u121 Z2102 121),Z2663⟩,⟨⟨Z644,Z4138,Z644,Z644⟩,(R u121 (R u91 Z1274 91) 121),Z2250,Z2817⟩,⟨Z788,Z1517,Z2373,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3138 121),(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,(R Z1524 u32 32),Z2380⟩,⟨⟨(R u7 Z339 7),Z3390,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z943 u3 3) u27 27),Z1854,(R u121 Z2523 121)⟩,⟨⟨Z484,Z3767,Z484,Z484⟩,(R Z1102 u150 150),Z2122,Z2676⟩,⟨Z652,Z1288,Z2258,Z2847⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3187,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),Z1723,Z2412⟩,⟨⟨Z386,Z3500,Z386,Z386⟩,(R Z993 u148 148),Z1905,Z2577⟩,⟨⟨(R u91 Z525 91),(R (R Z3945 u32 32) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u7 Z1135 7),Z2161,(R u101 Z2729 101)⟩,⟨Z689,(R u91 Z1368 91),(R u101 Z2304 101),(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z180,Z3245,Z180,Z180⟩,Z881,Z1755,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z436,Z3610,Z436,Z436⟩,Z1023,(R u101 Z1941 101),Z2623⟩,⟨⟨Z578,(R (R Z4002 u32 32) u96 96),Z578,Z578⟩,(R u71 Z1172 71),Z2211,(R u56 Z2765 56)⟩,⟨(R u7 Z720 7),Z1434,Z2339,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z284,Z3319,Z284,Z284⟩,Z906,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2482⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,Z1062,(R (R Z2061 u103 103) u120 120),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z615,(R (R Z4072 u32 32) u96 96),Z615,Z615⟩,(R (R Z1233 u96 96) u120 120),(R u60 Z2233 60),Z2799⟩,⟨Z758,(R Z1495 u94 94),Z2359,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3149 121),Z35,Z35⟩,Z811,Z1569,Z2386⟩,⟨⟨(R u7 Z343 7),Z3427,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z948 91),Z1866,(R Z2537 u97 97)⟩,⟨⟨Z490,Z3774,Z490,Z490⟩,Z1108,Z2135,(R (R Z2694 u120 120) u124 124)⟩,⟨Z664,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3207 u94 94) u122 122),Z141,Z141⟩,Z865,Z1728,Z2420⟩,⟨⟨(R u1 Z396 1),Z3521,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1000,(R u37 Z1910 37),(R Z2589 u122 122)⟩,⟨⟨(R u91 Z538 91),Z3958,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u7 Z1143 7),(R Z2168 u122 122),(R u101 Z2738 101)⟩,⟨(R Z699 u94 94),(R u91 Z1378 91),(R u101 Z2313 101),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z184,Z3258,Z184,Z184⟩,Z887,(R Z1759 u97 97),Z2464⟩,⟨⟨Z444,Z3632,Z444,Z444⟩,Z1034,(R u56 Z2023 56),Z2639⟩,⟨⟨Z589,Z4025,Z589,Z589⟩,Z1182,Z2220,(R u56 Z2769 56)⟩,⟨(R Z728 u143 143),Z1456,Z2343,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z289,Z3325,Z289,Z289⟩,Z910,Z1830,Z2486⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u60 Z2656 60)⟩,⟨⟨Z626,(R (R Z4078 u32 32) u96 96),Z626,Z626⟩,(R u57 Z1245 57),(R u60 Z2237 60),Z2806⟩,⟨Z769,Z1499,Z2366,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3168,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R u91 Z1591 91),Z2394⟩,⟨⟨(R u71 Z363 71),Z3445,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z958 91),Z1870,Z2551⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,Z1121,(R (R Z2142 u58 58) u170 170),Z2700⟩,⟨Z671,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u56 Z2869 56)⟩⟩,⟨⟨⟨Z159,Z3231,Z159,Z159⟩,Z871,(R Z1735 u33 33),(R Z2432 u103 103)⟩,⟨⟨(R Z410 u137 137),Z3598,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1012,(R u101 Z1932 101),Z2594⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,(R u7 Z1149 7),(R Z2191 u171 171),Z2753⟩,⟨(R Z703 u94 94),(R u91 Z1389 91),(R u101 Z2322 101),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3262,(R Z188 u67 67),(R Z188 u67 67)⟩,Z895,(R Z1763 u97 97),Z2469⟩,⟨⟨Z451,Z3644,Z451,Z451⟩,(R Z1049 u5 5),(R u56 Z2030 56),Z2644⟩,⟨⟨Z595,Z4057,Z595,Z595⟩,Z1194,Z2224,Z2773⟩,⟨(R u71 Z740 71),(R Z1470 u157 157),Z2347,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3352,(R u7 Z304 7),(R u7 Z304 7)⟩,Z914,(R Z1842 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z476,Z3743,Z476,Z476⟩,Z1077,(R u121 Z2093 121),(R u56 Z2660 56)⟩,⟨⟨Z632,Z4109,Z632,Z632⟩,(R u121 Z1268 121),Z2241,(R u56 Z2811 56)⟩,⟨(R Z779 u32 32),Z1508,Z2370,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z845 65),(R u91 Z1597 91),(R Z2406 u39 39)⟩,⟨⟨(R u71 Z367 71),Z3471,(R u71 Z367 71),(R u71 Z367 71)⟩,Z971,(R u101 Z1891 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z3866,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R Z1126 u94 94),Z2148,(R u37 Z2712 37)⟩,⟨Z682,(R (R Z1337 u94 94) u122 122),(R u37 Z2285 37),(R (R u56 Z2882 56) u184 184)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z3235 u64 64) u191 191),(R Z163 u3 3),(R Z163 u3 3)⟩,Z877,Z1751,Z2437⟩,⟨⟨(R u65 Z422 65),Z3603,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1019,(R u101 Z1937 101),(R Z2615 u179 179)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3993,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u71 Z1165 71),Z2198,Z2758⟩,⟨(R u7 Z710 7),(R u91 Z1393 91),Z2332,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z261,(R (R (R Z3315 u96 96) u120 120) u124 124),Z261,Z261⟩,Z902,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2477⟩,⟨⟨Z455,Z3651,Z455,Z455⟩,Z1054,Z2050,(R u56 Z2648 56)⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,(R Z1203 u32 32),(R u60 Z2229 60),Z2788⟩,⟨(R u71 Z748 71),Z1487,Z2353,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3384,(R u71 Z321 71),(R u71 Z321 71)⟩,Z918,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z480,Z3753,Z480,Z480⟩,Z1094,(R u121 Z2106 121),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R Z646 u69 69),Z4145,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 (R u91 Z1276 91) 121),Z2251,Z2821⟩,⟨Z791,Z1518,Z2374,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482298 ok2482298)
