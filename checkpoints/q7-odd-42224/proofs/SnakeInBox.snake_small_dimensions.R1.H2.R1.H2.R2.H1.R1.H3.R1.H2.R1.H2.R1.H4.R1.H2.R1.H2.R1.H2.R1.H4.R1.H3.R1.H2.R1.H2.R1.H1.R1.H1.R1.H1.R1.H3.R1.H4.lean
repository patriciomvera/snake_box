import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483723316) (lf 57349) (lf 57349)) (lf 1368103) (lf 1843353) (lf 974943)) (node (node (lf 9887797121270329483268) (lf 15301640271) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 7181492323) (lf 3309867)) (node (lf 99516071190661) (lf 1597507) (lf 136904835915945) (lf 3441009)) (node (lf 14966579355) (lf 7315497029) (lf 1007699) (lf 16912539772))) (node (node (node (lf 872488965) (lf 1491023) (lf 872488965) (lf 872488965)) (lf 26940786663461) (lf 16846119067) (lf 3449251)) (node (node (lf 1695903) (lf 138553498501216) (lf 1695903) (lf 1695903)) (lf 169328347856916) (lf 13134568224772871192612) (lf 3522881)) (node (lf 100615985488019) (lf 15369576645) (lf 15906726059) (lf 3219847)) (node (lf 123705863938193) (lf 1827023) (lf 8121147479) (lf 136349643374616))) (node (node (node (lf 1105927) (lf 15436562534) (lf 1105927) (lf 1105927)) (lf 163834346430498) (lf 16980386013) (lf 3178773)) (node (lf 11879587985) (lf 101717107974313) (lf 108203214782563297027211302) (lf 3342667)) (node (lf 12416458905) (lf 44535120453701) (lf 7315497005) (lf 10469212167)) (node (lf 24741763391523) (lf 1761491) (lf 141303956300009) (lf 136349911810076))) (node (node (node (lf 40134926082057) (lf 16643981379) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292645) (lf 53332690051153) (lf 3391773)) (node (lf 15944596496389) (lf 137451571470490) (lf 66527500754985) (lf 3490145)) (node (lf 10478164982626875818004) (lf 876611) (lf 7449960551) (lf 13422362631)) (node (lf 125905424130211) (lf 12618104422856248672278) (lf 16846250171) (lf 138549740404776)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080242740) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 16711950537) (lf 17249042680)) (node (node (lf 95118293082253) (lf 16643981391) (lf 95118293082253) (lf 95118293082253)) (lf 3288670225) (lf 15772459235) (lf 3375413)) (node (lf 10537312389) (lf 811075) (lf 128108474212521) (lf 3539313)) (node (lf 2214830097) (lf 15906480325) (lf 679987) (lf 98966247473176))) (node (node (node (lf 2483134469) (lf 15302312036) (lf 2483134469) (lf 2483134469)) (lf 10920940888539839889416) (lf 53332555816989) (lf 3227913)) (node (node (lf 1140957193) (lf 136354877866086) (lf 1140957193) (lf 1140957193)) (lf 103366442524836) (lf 1062977070778040516) (lf 3227973)) (node (lf 13745439023113) (lf 13758931077) (lf 1941613) (lf 3441021)) (node (lf 1335331) (lf 5436448841) (lf 16712130791) (lf 98966515908636))) (node (node (node (lf 581639) (lf 13423370312) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 139103322218653) (lf 3227927)) (node (lf 1543675923) (lf 136901614297257) (lf 9076843046387410583718) (lf 3359063)) (node (lf 87421711769747) (lf 12101532530700077023300) (lf 68726792233005) (lf 11543085063)) (node (lf 55528894275619) (lf 14698569875) (lf 17249018041) (lf 12215189544))) (node (node (node (lf 110510650499205) (lf 13422420040) (lf 110510650499205) (lf 110510650499205)) (lf 6936768500368374268044) (lf 1585320401457348640) (lf 3277089)) (node (lf 10182728842672787832836) (lf 103916399665309) (lf 7047258153) (lf 3391845)) (node (lf 121506840682651) (lf 1794253) (lf 131407344681134) (lf 1695879)) (node (lf 99517413531813) (lf 118211661586583) (lf 68727732019293) (lf 11543273516)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 1794139) (lf 3187075)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524526761) (lf 15772442787) (lf 3506485)) (node (lf 1237015) (lf 1859779) (lf 1117020815994978472) (lf 3375481)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 2023635) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 1523779) (lf 11074084997) (lf 11074084997)) (lf 128105521160359) (lf 68725987057693) (lf 3162383)) (node (lf 5435957257) (lf 846777897163456660) (lf 1062977070777794724) (lf 3424585)) (node (lf 1261021641035644936) (lf 56630687899719) (lf 68726792478821) (lf 3359103)) (node (lf 2886000675) (lf 5436416017) (lf 16577781943) (lf 13087506460))) (node (node (node (lf 1630343) (lf 14362001475) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 139103053652125) (lf 3408153)) (node (lf 10403094675) (lf 136901614280857) (lf 7047274597) (lf 3490135)) (node (lf 102815008776339) (lf 12101532530700077006856) (lf 139104127590605) (lf 1490951)) (node (lf 55528894308389) (lf 14832787605) (lf 1024123) (lf 109962437656616))) (node (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 17248821457) (lf 3227943)) (node (lf 99516071190675) (lf 139100906021021) (lf 8121032777) (lf 3424615)) (node (lf 8117414157133615939732) (lf 1925315) (lf 1657385143260479568) (lf 15033491552)) (node (lf 125906229469349) (lf 2040023) (lf 208915598770268) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 1523894) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 16846135515) (lf 3285391)) (node (node (lf 1302673) (lf 138552827412566) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 59930430971941) (lf 3408193)) (node (lf 87421443301523) (lf 55530236715013) (lf 7315742763) (lf 3473785)) (node (lf 88521357631641) (lf 778319) (lf 137455464104146) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 1695930) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 123709890977949) (lf 3293455)) (node (lf 82209907429036952849055752) (lf 135252279746710) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 10805780631) (lf 7896134315035445444742) (lf 7315693645) (lf 3506559)) (node (lf 11476983971) (lf 1728595) (lf 206716307161192) (lf 117658213859356))) (node (node (node (lf 40134925950981) (lf 15301640259) (lf 40134925950981) (lf 40134925950981)) (lf 11068262641749675245580) (lf 6510338135) (lf 3522841)) (node (lf 1220629) (lf 1116994424494424216) (lf 8121032807) (lf 3375457)) (node (lf 981886983952621714) (lf 647245) (lf 1135037413930598604) (lf 548871)) (node (lf 55528894275589) (lf 120960373522580) (lf 1007707) (lf 123156577386536))) (node (node (node (lf 24740957921293) (lf 14362001487) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 1859683) (lf 3424553)) (node (lf 12147925139) (lf 139100905906333) (lf 136904835916005) (lf 3359083)) (node (lf 10805829787) (lf 6241787981) (lf 1007735) (lf 15436144742)) (node (lf 125905692565637) (lf 14430052505) (lf 1139548160517701820) (lf 126455380754476))))) (node (node (node (node (node (lf 548869) (lf 12080144436) (lf 548869) (lf 548869)) (lf 56627600613411) (lf 2040009) (lf 909407)) (node (node (lf 9887797121271134789636) (lf 15302516836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703017) (lf 6913024035) (lf 3391789)) (node (lf 10268876933) (lf 565315) (lf 128108608430249) (lf 3457393)) (node (lf 1318945) (lf 7315628109) (lf 1007667) (lf 85772107743256))) (node (node (node (lf 1409359877) (lf 1695926) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3547567)) (node (lf 118209782145171) (lf 13490495621) (lf 16846282987) (lf 3375485)) (node (lf 123705863905425) (lf 1958095) (lf 974951) (lf 138548666662936))) (node (node (node (lf 73735) (lf 16644522104) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 15101304989) (lf 3227925)) (node (lf 14027071633) (lf 101717107974297) (lf 9076870068535266394310) (lf 3211601)) (node (lf 6789122479188201341064) (lf 44535120453641) (lf 68726792429645) (lf 10470088732)) (node (lf 29139809902627) (lf 1794259) (lf 141303956299961) (lf 138548935098396))) (node (node (node (lf 79791760533807327459983364) (lf 16644595832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 103915460059301) (lf 53332690051105) (lf 3522845)) (node (lf 29139004497941) (lf 1126003273486385306) (lf 57731273269289) (lf 3514795)) (node (lf 10478164982626875817996) (lf 12175328519692063703106) (lf 909419) (lf 13422878792)) (node (lf 99517413499043) (lf 12618104419007622332438) (lf 16846119099) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 13893009460) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 16711950489) (lf 17249042656)) (node (node (lf 95118293049477) (lf 16644694136) (lf 95118293049477) (lf 95118293049477)) (lf 401449) (lf 15369789603) (lf 3391797)) (node (lf 12147990677) (lf 1614019) (lf 136904835670185) (lf 3359091)) (node (lf 53328528777233) (lf 13758931085) (lf 13651140118577370775602) (lf 12215058456))) (node (node (node (lf 2483200005) (lf 15436529766) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929608) (lf 68725718605853) (lf 3178765)) (node (node (lf 3288473613) (lf 138553901154406) (lf 3288473613) (lf 3288473613)) (lf 103366442524820) (lf 1062977070778040484) (lf 3293509)) (node (lf 18143619751945) (lf 15369543813) (lf 7315742821) (lf 3473789)) (node (lf 2617548835) (lf 6510223437) (lf 16712130775) (lf 12215091228))) (node (node (node (lf 1122439) (lf 1695811) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 16980353229) (lf 3277079)) (node (lf 5570207763) (lf 136901614297241) (lf 9076870068535266164902) (lf 3408215)) (node (lf 102815008792731) (lf 99135754491495030974873608) (lf 139104127639781) (lf 11543830572)) (node (lf 29140078370853) (lf 1810643) (lf 16712016057) (lf 12483625000))) (node (node (node (lf 92919001325701) (lf 13893173320) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488486564) (lf 1585320401457250336) (lf 3178789)) (node (lf 10182836929063844724740) (lf 139100906021045) (lf 66527500738633) (lf 3424613)) (node (lf 86322065875085) (lf 1794255) (lf 7449976913) (lf 14362001415)) (node (lf 95119098552453) (lf 9076798001593970114710) (lf 1711436586065690716) (lf 13087637548)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 100617059360931) (lf 6376104027) (lf 3195139)) (node (node (lf 647185) (lf 125358687682646) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 8634112179769926238370) (lf 3522869)) (node (lf 47830433718291) (lf 1613893) (lf 1925227) (lf 3408249)) (node (lf 6509830169) (lf 1695823) (lf 2056419) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 1597626) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 68725718491165) (lf 3211535)) (node (lf 3288604689) (lf 135802102669479) (lf 1892455) (lf 3457353)) (node (lf 1261025489527685128) (lf 98530627489893313900199942) (lf 59930565189677) (lf 3383707)) (node (lf 11208532131) (lf 6510223377) (lf 16577650871) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1826911) (lf 3424537)) (node (lf 10403111059) (lf 136901614182553) (lf 66527500755045) (lf 3539287)) (node (lf 120409073901723) (lf 15638012103) (lf 139104127590573) (lf 1491079)) (node (lf 55528088969221) (lf 1810629) (lf 8389615723) (lf 11274936360))) (node (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 15101206689) (lf 3309863)) (node (lf 10268876947) (lf 103915996946589) (lf 8121032745) (lf 3457383)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 1657385143260479536) (lf 15301640199)) (node (lf 125905424130181) (lf 1761433) (lf 1153060609606910172) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 1491011) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 14832853147) (lf 3326211)) (node (node (lf 1302663) (lf 125359358771296) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 13134568226422340206660) (lf 3440961)) (node (lf 100615582834835) (lf 11953832472922519257092) (lf 109412288176133265261609002) (lf 3506553)) (node (lf 123705863954589) (lf 909391) (lf 2023543) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 14362820694) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 16980353243) (lf 3326223)) (node (lf 10805715085) (lf 1107986675685179542) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 10268893321) (lf 8486430125394151096454) (lf 7315693613) (lf 3539327)) (node (lf 15235113123) (lf 6107619411) (lf 25233924214) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 15302418532) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786292772) (lf 6376087639) (lf 3195163)) (node (lf 15944596496403) (lf 138001260044443) (lf 7047274569) (lf 3408225)) (node (lf 1286173) (lf 745551) (lf 1067481769849749676) (lf 1597447)) (node (lf 88255274378863047984037892) (lf 1761367) (lf 16980599019) (lf 125355600674856))) (node (node (node (lf 42333143965709) (lf 14362992726) (lf 42333143965709) (lf 42333143965709)) (lf 1071953480082866342) (lf 6913040483) (lf 3457321)) (node (lf 86321931657349) (lf 1135011022027194524) (lf 128108608659657) (lf 3285391)) (node (lf 10805829783) (lf 7315529805) (lf 974947) (lf 16643981319)) (node (lf 125906229436549) (lf 16711868569) (lf 1153060608667254972) (lf 136350985551916))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 1324080283297005574) (lf 1646745) (lf 1720442135784570974)) (node (node (lf 86321394720901) (lf 15435874383) (lf 86321394720901) (lf 86321394720901)) (lf 3288702993) (lf 106993846205060452603936802) (lf 3457325)) (node (lf 12147957909) (lf 581699) (lf 136904835899593) (lf 3482023)) (node (lf 2214830105) (lf 6241755149) (lf 811091) (lf 92369177608216))) (node (node (node (lf 2483101701) (lf 14362787926) (lf 2483101701) (lf 2483101701)) (lf 10920688686960707141640) (lf 1810525) (lf 3547567)) (node (node (lf 927837191354318982) (lf 136354743648356) (lf 927837191354318982) (lf 927837191354318982)) (lf 169328347742228) (lf 128108474179749) (lf 3178821)) (node (lf 7895918115861830975622) (lf 125907571875973) (lf 16040943787) (lf 3391869)) (node (lf 1008894837821505680) (lf 1712209) (lf 974935) (lf 92369446043676))) (node (node (node (lf 188423) (lf 16912957564) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 139103322218701) (lf 3326229)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 9076870068535266394278) (lf 3244369)) (node (lf 1269787) (lf 44535120437257) (lf 68726792429613) (lf 11274616839)) (node (lf 55528088969251) (lf 1728659) (lf 17249018089) (lf 94569274638376))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739125925) (lf 53332555735073) (lf 3178785)) (node (lf 29138736029701) (lf 137451504222362) (lf 8121032805) (lf 3539297)) (node (lf 10478164982626875768844) (lf 1695949) (lf 909415) (lf 1695751)) (node (lf 125905692565667) (lf 12618104422856248573974) (lf 1135045110511911098) (lf 12215222316)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 16711753881) (lf 17249009888)) (node (node (lf 112710479093893) (lf 16912449615) (lf 112710479093893) (lf 112710479093893)) (lf 3288670225) (lf 15772475619) (lf 3424565)) (node (lf 12147925125) (lf 1630403) (lf 1117020816129425608) (lf 3391859)) (node (lf 6509830173) (lf 15906611405) (lf 2056439) (lf 12483493912))) (node (node (node (lf 4630683653) (lf 16644489336) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331913224) (lf 68725987057741) (lf 3195149)) (node (node (lf 2214731785) (lf 138555109113976) (lf 2214731785) (lf 2214731785)) (lf 101167217803412) (lf 1044961022799544484) (lf 3227975)) (node (lf 10330320810210796666888) (lf 8412634141899923931268) (lf 8389501035) (lf 3506557)) (node (lf 3422855203) (lf 6510223433) (lf 16712130743) (lf 12483526684))) (node (node (node (lf 1237127) (lf 1597519) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 14832738461) (lf 3326231)) (node (lf 3422740499) (lf 101716973658265) (lf 9076870067985174806694) (lf 3424599)) (node (lf 102814874558611) (lf 12101532526851584983048) (lf 130307900350637) (lf 12080021511)) (node (lf 55528357437477) (lf 1728709) (lf 1153058410315186360) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 1585320401323032608) (lf 3195173)) (node (lf 10182836931262867980292) (lf 103916399599773) (lf 66527500738601) (lf 3457381)) (node (lf 121506572230805) (lf 1925327) (lf 7449747505) (lf 14362402902)) (node (lf 125905692598437) (lf 1843415) (lf 208915598884972) (lf 109962706092076)))) (node (node (node (node (lf 1335431) (lf 136351522422836) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 6241869907) (lf 3227907)) (node (node (lf 148439304372230) (lf 126458199326806) (lf 148439304372230) (lf 148439304372230)) (lf 97318457409680) (lf 1876069) (lf 3350935)) (node (lf 1252013892092182534) (lf 55530505183301) (lf 7449976939) (lf 3424633)) (node (lf 6509830161) (lf 663631) (lf 2056403) (lf 10201194520))) (node (node (node (lf 10000375941) (lf 13423296584) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 12839366271999406604316) (lf 3244303)) (node (lf 5436088337) (lf 101167352037526) (lf 61029942616135) (lf 3490121)) (node (lf 1261025489527668744) (lf 98531217785703672605851654) (lf 68726792478765) (lf 3408255)) (node (lf 11476967587) (lf 101553310987325458780586000) (lf 2039929) (lf 10469629980))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 26941055082509) (lf 53332690034775) (lf 3473689)) (node (lf 14161240211) (lf 833265998702641304) (lf 57731273498697) (lf 3277149)) (node (lf 120409073868947) (lf 15638012101) (lf 130307497500845) (lf 1523719)) (node (lf 29140078338053) (lf 1613973) (lf 8389615707) (lf 13892911144))) (node (node (node (lf 7379454317793297612932) (lf 136352864600136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745452199) (lf 17248821409) (lf 3375401)) (node (lf 99516339626131) (lf 139100905971885) (lf 7047028777) (lf 3506535)) (node (lf 8117414155484147122316) (lf 1679437) (lf 1657385142991847472) (lf 15301927012)) (node (lf 99517413499013) (lf 16711950551) (lf 1153060609606910140) (lf 123156845821996)))) (node (node (node (node (lf 873787397950718084) (lf 1597622) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 14967070875) (lf 3350935)) (node (node (lf 1433735) (lf 126458870415456) (lf 1433735) (lf 1433735)) (lf 29140480991253) (lf 13134568226422340206628) (lf 3473729)) (node (lf 100615985504407) (lf 13758963909) (lf 16040960235) (lf 3539321)) (node (lf 123705863954585) (lf 1712335) (lf 991351) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 15033909344) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 14832853149) (lf 3457297)) (node (lf 10805715081) (lf 1107986675685179542) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 12416393367) (lf 8486466157489704943750) (lf 8389501005) (lf 10200743943)) (node (lf 1017906985415508131) (lf 5839151123) (lf 206716307161192) (lf 125354795368476))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292748) (lf 1008928926708908190) (lf 3244315)) (node (lf 29138736029715) (lf 103366643761306) (lf 7047274537) (lf 3440993)) (node (lf 51129237020685) (lf 876623) (lf 1135037413930401964) (lf 1105987)) (node (lf 95119098552483) (lf 52232641372183) (lf 16980599003) (lf 126455112319016))) (node (node (node (lf 24740957888517) (lf 15033172047) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 7181475939) (lf 3522857)) (node (lf 99516339658901) (lf 401441) (lf 128108608659625) (lf 3375473)) (node (lf 14966595743) (lf 5436448781) (lf 974899) (lf 16644104312)) (node (lf 6641602578041397330052) (lf 1843401) (lf 1007727) (lf 138550008840236))))) (node (node (node (node (node (lf 548899) (lf 109963242962996) (lf 548899) (lf 548899)) (lf 1324114368157466630) (lf 2039961) (lf 141304224751841)) (node (node (lf 95117487743109) (lf 15436734566) (lf 95117487743109) (lf 95117487743109)) (lf 401453) (lf 15504023779) (lf 3522861)) (node (lf 99516339626117) (lf 680003) (lf 136904835899561) (lf 3506545)) (node (lf 53328528777241) (lf 15906513101) (lf 811059) (lf 94568200896536))) (node (node (node (lf 4630585349) (lf 15033876576) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 68725987057755) (lf 3178761)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 101716973625493) (lf 130307497435301) (lf 3195205)) (node (lf 1253401) (lf 15369609413) (lf 15772442795) (lf 3416479)) (node (lf 1008894837821472912) (lf 53331750395977) (lf 7986798679) (lf 94568469331996))) (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 123709890863261) (lf 3211543)) (node (lf 1204243) (lf 101717107875993) (lf 8781695141208057757862) (lf 3227987)) (node (lf 155037179535378) (lf 57729796874249) (lf 59930162339885) (lf 11275395112)) (node (lf 29140078338083) (lf 14430134419) (lf 141303956185273) (lf 98967321215016))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 130303739125901) (lf 1585320401457348688) (lf 3244321)) (node (lf 29139004465157) (lf 103916399665325) (lf 7047258185) (lf 3309923)) (node (lf 88521223397525) (lf 1679555) (lf 7449960551) (lf 1105999)) (node (lf 125906229436579) (lf 14430036119) (lf 2072701) (lf 12483657772)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1117015867253129368) (lf 3162371)) (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 401425) (lf 15504007331) (lf 3473717)) (node (lf 6641530511650192507012) (lf 1728707) (lf 1117020816129196200) (lf 3252619)) (node (lf 2214797329) (lf 14832738445) (lf 2023651) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 16912924796) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 53332555702301) (lf 3244301)) (node (lf 3288473609) (lf 103366241058964) (lf 1062975421309026468) (lf 3342663)) (node (lf 1261025489527685140) (lf 1630279) (lf 7315742765) (lf 3539325)) (node (lf 6644080675) (lf 53331750363153) (lf 16577781975) (lf 10469531676))) (node (node (node (lf 1368199) (lf 1695939) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 16980353181) (lf 3375385)) (node (lf 10134659219) (lf 136901614280873) (lf 1908841) (lf 3473751)) (node (lf 120409073885339) (lf 12101532530700077023240) (lf 139104127639725) (lf 12080701492)) (node (lf 29139809902597) (lf 1728661) (lf 2056315) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 8707709974640019669132) (lf 17248821471) (lf 3211559)) (node (lf 86321931657363) (lf 139100906021037) (lf 57731139051561) (lf 3359079)) (node (lf 8117288054694580748428) (lf 1794243) (lf 7315529777) (lf 15033171975)) (node (lf 99517145063557) (lf 1761481) (lf 208915598884956) (lf 11543371820)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 6241869851) (lf 3252619)) (node (node (lf 1187975) (lf 136353804124246) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 59930162520101) (lf 3375425)) (node (lf 1252047976952643590) (lf 42336097181701) (lf 7315742819) (lf 3449251)) (node (lf 10625756950164750401552) (lf 647239) (lf 1859795) (lf 13892780056))) (node (node (node (lf 11074117765) (lf 1523791) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 139103322218715) (lf 3260687)) (node (lf 5436219409) (lf 135252279746726) (lf 61029808136231) (lf 3539273)) (node (lf 10268893333) (lf 127008023060679) (lf 8389501029) (lf 3441023)) (node (lf 15235063971) (lf 114912724066449) (lf 206716307161192) (lf 13892812828))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416805) (lf 6510338139) (lf 3490073)) (node (lf 945840594210685075) (lf 1116994424628641944) (lf 57731273498665) (lf 3318163)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 139104127393965) (lf 1523847)) (node (lf 55528894341157) (lf 14832672917) (lf 1007723) (lf 117659019165736))) (node (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 9445746397716005126304) (lf 3408169)) (node (lf 10537312403) (lf 139100905971869) (lf 66527500509225) (lf 3539303)) (node (lf 8117414157133615890572) (lf 5436448837) (lf 1657384043480219696) (lf 15435874311)) (node (lf 125906229502117) (lf 16711868617) (lf 1153060609606779068) (lf 125355869110316)))) (node (node (node (node (lf 1089541) (lf 13423263816) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 14698569883) (lf 3416479)) (node (node (lf 1433759) (lf 136354475212896) (lf 1433759) (lf 1433759)) (lf 169328347856932) (lf 13134550210374361710628) (lf 3506497)) (node (lf 118209782161559) (lf 125907840344261) (lf 16846266603) (lf 3187075)) (node (lf 88521223381137) (lf 1695943) (lf 8121147495) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 15302344804) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 139103053766813) (lf 3490065)) (node (lf 11879456905) (lf 135252212498582) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 12416393365) (lf 1646665) (lf 8389500973) (lf 10201653272)) (node (lf 1351717) (lf 12470404365078690807826) (lf 25233924200) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786243596) (lf 1843297) (lf 3277083)) (node (lf 29139004465171) (lf 137451571470506) (lf 66527500755017) (lf 3473761)) (node (lf 10477894764999764770828) (lf 745539) (lf 1957999) (lf 1597575)) (node (lf 99517145063587) (lf 12618104422856248672326) (lf 16980598971) (lf 136350717116456))) (node (node (node (lf 9887797112474236461060) (lf 15034081376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288703017) (lf 6778806307) (lf 3244331)) (node (lf 10537345173) (lf 21475229728) (lf 136904835915977) (lf 3408241)) (node (lf 10671579287) (lf 6241755205) (lf 1007715) (lf 16912449543)) (node (lf 8412490009117514285188) (lf 2040033) (lf 1007711) (lf 12215287860))))))
set_option maxRecDepth 524288 in
private def p2471845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c24e4a5982460ae2307c00903b6183c38f866a94af13dc2de46278e66189a52ac52904dd294e12382de94a3178416f4249849206f24cac7310e211c5638a85d113290e3e1c6838f04d9293e00f8614949b0294525c04d009e0ad2511c8391445292627986b8948f0bb4522c5e104960b7a521c8bb0bd529062cf891e947f13ac2de4a3d88b6245251dc0950c621c7c3324a3983da12c251bc56510811bee2e885ee8cdb1c8433646378df618da51ac1d10fed106620c841b05c128ce41e8459107528c626c84f110e528be08883e0945b075c0e587da945728ac27b84df0fb928ae3e884e110e528a63648710944f0eb42bb4a1d89e616e2346ca1d0afa1a3250ec5bb11762872512c5d10b3a187e30f85ee94471d5c052468d854215e43468995932a17ba510c1dd048e09a250fc247037928764c289b494370eec22a83de811302240cf817694331c7c30780088d531c3c3544a178b42285627285b6925f1c5438b87008c531c3c31446cd88d224bc3664a1387b20f0420746c1886217ba1b1c6c106c523a615088e90259284617382ae941f0744274822c941b080415f4a0b858a0ae2504c13313760bfa503c25105c9281609a8a0391d20a82500c5290bf127fe21d84228e4b0ebc1a7461f8c3e1c924fec4e50a6e27ee4d385be93f309fc4a74931875a16fc49887148ddb1bb424e49f78902120c46149f58a5212ba4f9c5ed121215da4a1c331097922e624d86ed92861bb232bc8b90cad196629b85ec8ca71c5c32946258c4a19624f8c287129d18ce319809493df23a409a49ed866227ae23d84b893b309fc4ec49e9820a0aaa4f3c9ad0b79279608582aa93c7237415049e18b2a04fc1ec467b811e09ba311c6230cf5277e0c6894f929e16fa4eec8cd045919e638b867893b707dc15749d9929e262a466c8cd0cf1275e1d6846c93ab048c15d46bd8d7a0d8a4e9c1930516018411681350cf61c1432a49c381a6270a4e8c11f0571273e0308134939b047c4e5c2c70571272626f85bc936b26d42dd49c784160ada36ac9b50b7d1afe19384ae8c331b541b186190d7d27160478270938705fc0ac49bf80c216fc4df8130938316fc09789bf8e3626f63718656864b0c9425649bb919a194a4dcc4f5075a0d3a4dbc11f057526d645b82a0936712742bf85ec9363166417283c302fe055a4d7c193121a17b24d6c8b7053d269621d89a48d931ccc36449ab81a2106c0ab49a989ca14dc45f49a7917617b2320c00901d2183c38f8640934b0f0c1ec49a3890e0c8427d84ac934307cc19584ac933f122425446b98b3a16e2060c0c104e60292308c6110d720d8a4cec47b0939266e390861293330a3c1d98576932f0cf42818338932b1c5c39449938a3a15a413b82de9323060420e845c931f11ec2d184ba931b16742dd48c98afe160c24f88c9053d262e27b85be931320540e888a48c43188438a85ba930f159c30249858b0617ba4c1c97f014a26060a582e092ff091416f497d864212a24bdc5650ae125e62c985f892ef16cc15c4975829a247235dc6bb06c525ce2e885ec92e307c4156496f85ee0aaa4b6c60d0bed25ae12382e292d3052c4a34967916e16ea30ec64d06c6187436049658aca15d24b1c17905c1246614880a48a33083c15a424184b2097c28c824091b303d415546a185fe1a8446c85ba8ddf2464377426b848e09aa4b0c1e10471257e24384a892bb0bd44adc1e3055d25662a984aa8cc31c9c330461f8c3e1c4c2dd4957842208e24a8c1e905ea0aa2345c2a512a21a2a4aac5650975254e37685b90c47188c38c49518c3e1a6417f494f8e2a188434d82fe929b17442a285ec929724ec37489229293236c17f4947857225162c682e08d0b097c34285ec92871c143954941864212b249fc20b057524f61058232927711ec269849e9273082c15a48b98dc61cb2331c6250cc51a1639587050d091ba645c86e8926f1bfc49ac7270dd124ce0ef82a8926311b4497c6210db924b631087150b71236e46d86a08cb71c8432d492b8d321a0e3938682925303c415549278aa617d2492c8b50d31248e26985b89243201c0f88870923f13642dc491d878a035a375c7170dd520ce41987570039246e39886d892331ccc37e49178ac2245604a83630c661c8435d49138b2e0f342564911889e17da487c5a909f21732486c8d505fd1b8637186e0921711a439287270db5242646986fe920f1cc437e490581f20aaa378c7170de1240e0c684688e631ccc39849018bbe166247fc7170e2923f624384fd098923ee467871091f315942b948f788b211a247ac27f11e7061417f48f1889e17e2477c211056d23b639b87170d9923ae1e185988d27189434948e98d161c9c328470b8a5217b2313c70b0b15019604a80650c621c7c31348e782160aba472c08904e11abe357863b812a187431d48e3886211a2470c1cb053d237e0eb829e843b06e410e48dd8d26236e2de88d98c4a1c7246bc8c10e51235634c88d38e4e1c92468c2c50b99233e39986ee919b1c5c34d46178012025430987210c65185600486170c29232e24e88c98d1e231e38286ec918b189435048c380120d8c30a870f0d792306310868c917f17b445ec5b911771c9445cc7270e2522de38988b58e4e1a2a459c1a1033602921b8c371003922c6214845508d122be27284d91145) (q (ReplayFast.packedGroup 6 0x2c2e0fd86d696131e9c46c86d695fb1efc0838afc960f0b141564b05872a0e5c5608a71069d23ce14588f2960715dc2b983b30756245a110c5650b4615cc11084ba934f269c2dd4b01871605da578c87d15e12bfe13f89ae95fb1efc07a86f895f7161425e4af984020ada57bc6bd08fe185257ac7410f5e2452579c1c30c252bc63b7885512291866144818f05fd10d630c843495df14f42f54aed872a0e642334aeb872a0e6c2b84ad188fe2b42574c88110b21dcc48a4ae78b3a26d2572c2870f892b8e0c289f095c31b241f14adf831e186a56eca9f02652b6e24584ae83a701540e9822c95b308b40d5822a95af081c1154a9f953e08aa56ac88f0036004400c871e94d317742ed8797002229a2569c4f30516064c4a74ad1838a1272567c0f5020e20ca566c185129d29a63cb85db0bba29a2565c7f503ee226a564c12b04592b1e0308228958b117c2da860c95870114021813295830e541cd8574957f0bd417b87a6957b0c3c188859895770e541cc846a9573154c2fc4ab780b6063c09a4ab588be18324cdc99b022d2ace1cd83990c0925e64bc84ae95631f54008801b00321b8a557ca890ae92ab63388206955715942d18604955314ac23e849c954f04440974aa58ac614ac2b9431f863e13ec2544aa38b4a225a550c5db0a9617e2492c925053d2a7e1008a9d82220afa4dfc011137d28d60e58a348263011402181309537072c3454a998f9e186a26bc47b09ae127254bc19305fd29e64058a78952b073424e4a93845a08ac0df8201055a0aec06c811102612a460c981850f752a3e411801b002200643864a8d8d92193a545c935093924de49b857295131b843834a87912607343f94a85890e13e42554a83858a0aa213cc4c3099209e42b448ed8c0a23b41ef4a81926a1bfc47c4a7f875e0e9c53e46ad890e18e431f85770aea14a42af84a909860c4c1978348866b186c356833494e31ac438049ff802227fa4ddc011137529ae4458a7114d529f622b891494f7018427a822c85030a0403c825e94df00445374a79803600640088704941720e45054a7783c60aa253ac45f0c15282e5388a0a94e70eac48a4a718bee17ec2ed85dd0aae0042537c01900361b5a536c5290aed29ae2fb85fb0bb617742ab89ba94d3006c00c8716941717dc2fd85db0bba155c4ffc01b003220ca4dfc01b00321bca4ddc01b00321c3a4cbc2830aed260e143857691cb26ec09a4867839a08b231ac079076218d2431c85510fa1dbc30b485f8a5a245242dc2ed11c9215e12381dd041606f42c782b690a703cc08d81190286146403680a48ab30cac01e855904e1213e15a82b90b1a16c416f8247043521361238a51003521265228018903b1064226814d0032178417048058bc6108a3f5c4890b311f3e14b82990c290e3e3d8838f04da0e2c1ec47b1871a0e241ec47918bc60554170477580ce03123b4c5370fb504661e2811902a2035a265c7a503a21ef2263c4c70b1e132a0aac15506dd1d7e18583d88cd7286430a866b0d7a150c0ed475b8b62282a3a1c2ed13051cce27b89be803b1dc400e471f8f021c7a38bc73f0e2d1c3e3be870e8e1b1d4c38647058e9e1c12381c76d0e051be63bc86f88de71d0c37946e78eea1b9a371c7470dc51b5e3a586d68da31d8c36847278bba27fa390c39f132d0dce3b483728d771d9c35d469580821a52186c05106190c063ae8300843b013c10e433d873e0cf219cc39f06710cee1cf833a8d8f1da43634335872e0cd2199c39706650cd6182833486670c1419943738ebe0dca00dc01b06e500460088372803300641b9401d90ae007238fc86700391c5e3c8801c8e1f218c00e470d903a0072382c80500391c0e429801c8df3217c00e46f38f620072373c85b00391b8e3e7801c8daf1fac00e46d190920072363c84f00391aee426801c8d2b1d6c00e436f86de0072186c30d00390c06180801c861f0c3c00e436786ce0072185c30b00390c46188801c80131a54004464d8d2a1932322c6950c89025636b80948d571b5c35543bf8e1e0efa338c70f0ce1192638786488c871c3c32146ad8e1e1ab2353c7210d75184e39086128d471c84353462d8e4218b2318c71f0c6119f6351867c8d0f1a8c34346b18e2e1ac22c5c7270b1518d637186348d6b1b8c36846b38dc61ad205cc705017118fe38287028c7b1c1437946398e0a1aca28dc7330a35162e386858a8a371be428d44858dce12121dfc6c7077d02e631e80b88c6b18fc05c40958c720252318c6310129186e31a80948013186c0044a0b858223ba4e9c4f513a527de18489f6926313c449849938746264a032c04300c9248e2cf892293ff0f0c4ff499d89a626724cbc30d132d081e0238206840b011c1024115808a04521dfc307077d1216184848486370c0c18d40638086018a19ac04906690cce0248332876b0e541da4117808a045a4d5c5ad141503061d180c080e7012c0394071809601c2092c04d0249087613a821c8437013c10d4219809e086222ec3a108b90cb6185832c8ad30e8c2b444938622124a19ec30d06790ce6186833886770c3419d4075809601d20b6c16d135526461d0899094cf159423d84ba94cb210426f88348c6f18dc04a499b8012266c3234a6385320a5c0e7861494c3163c25746138c26002252fc0670465297624581bc94b7) (ReplayFast.packedGroup 6 0x14142f74b3d884e2b3e2ea85ee94eb17bc2f68383084e1af2468c19512291b2e29b84a28d5b0a245ac450591a61b2a22ac45512290af65a98b4d0f96101c3c682bd0d5a200453a88d1099e2d445a042bd880e1e345a687cb0d5a200453a82c511a20af4422853f0a6e1f9c41f8acf03ee14143d68b07106a23cc0c280d916792d3653a8b81107e1ab440088d107e20ffc41d8b4d10792e16071818513df27bc1524b83854a0a7c59fc0e50f9d28de3e780dd0541283e29b81d1141e19dc45a89350d63296c14f46ad968228dc16487cb05961e342d68b530516064c17f869b0d6219e434e8061075a283c59f86ad107d28de53a85ad07e21734203840307fe20ec267878d106a20f40c983ad167e0a2c3e586f51082169c1988459146d2cfe0c984cf057a211417f869d167e18fc41f85370aed2e062d682c90a0e17325bfc2c90de92df6375872912e523260e884a311921caa5aec4e916b92dee0df82a494eb29d45a0c3ff1079116e1dd845b0b4a15945a04b7986260f625bac52d16e92dde42f891516eb174c2f64b738ac62452485c90b0bdd2dc6349829e946f0eb41698a370db21b7436486b107ca04a41a74b4d857a211429b85a5099e14042858841106a11ec1d6833116992dbe1d684db12f52db60c388e296d7134424e4b69840212fa5b2c53709ce27ca531c2a114c60a92356c63f09ea1ab2538c05f07622d94538857496cf032408a4b6589b60cc41a74acf85e62b3a5b1c64902292d760e8822693d713442d1856513d5299e2688a6693db16942b289ec94eb0af453a4b4b83262d7a5a3c8c50d2618645a381cf0386185e30b8a990541185e06e8616968f0a9414f80e515312d0e2e88658948715ec2bf8a430b6d2cfe34e863f0d361ac433c85070f960a2c59f4a3988621bea4c7c56512111d5e2d88215057d0b4e1d6846a857b0b4c2e482bc80ff18c4315807e857b0af45a943e7851e0bfa15ec98f05a617145a184e709b613d43e58841067e20fc24387571472132419c881907ce0af24c7c2d30b8a0ffc41e8b5d131e064c5a5498f968e263a5b0c5651626175c48a4b47875a2d4a557c5d7168d263e23586e5118a263c2af856510822abc51c87cb16bf0a2c17f4aaf8eae131c20183f1067128e61088818931f11ac36f863f0dba1ac436c8731119e2abc2ba827d05160a1c40c87cb0fce263c0298b530aea0a2c3e585710eaa20c441b835106260e0451c883f07e214ac41d89150bb22c4a4c7c23b047a080410881ed1082263c41f4b5d87fe0fc45194a398aea15c4143852914721f9a557c3b3155d2d3e5a786e496b70c643e74b59832a0bfa557c195051e2abc2354b478bb224525a2c0fd05552cc62c284b8965b12342cc4a738bb21812501c3b314e513fe46784b889af074426b42d3969613fc3e58a0305a60a1c3f38b2d12a22002596c3ff107a064c50184ff0f961bd44208b59106a0eb416982870fce0fc4598883b05f2169c19887ad01c6116451bc46b0db21b94364869307be16241504a0389fe2d122d5ca03025d0b4e1ff883d16b220d41d684ff0f9616ac3c682d30dea210426d8a370aea1bf44678b4305a61bd442085cd0a0e0fec41f883b08f6169c19884b8946f13fc3e582d3146e1bd62d485010b9916ae1ff883d16b220d41d684ff0f96064c59685ab099e140451b85748b571bd441d85ab09fe2d1c3e546f587fe20f45ac8835075a13fc3e58b4310320b242e684cf0a0e140441f884108f6169c19885650dea15d25acc4ff0f96142c5a18b4689ff13fc40c4b57875a13d42ba4b558a7615ca59fc4cf16ad282e2ee843b0bed26e650587e689ff13fc27a8b5289ff2d2c14583ff107a064c59683ff107a064c27f85ad05162cfc17f86990d361a7445a86790d622d5441f8b5716a61ab61d680610aea1ab411589b9096e21025abc50509f220d442083ad00c215d411584b713712d5629d87e705ea0be440087ad03a2038c1524b3f89fe14a459f44ff8b5a0ffc41e84ff0b9a0b2c3c68b5116a7100c41a44ff96960a2c1ff883d03262d4441a84ff10822cb447c4b5183260a2c1d68b2d0aed2d3e46282fe969b15944bd86f58dde12e2378c4b90dea1bc435a873707be16045894b4b880e1e325a4c6270d112d165a287ca968f17345a2c2c910312d0e2d6881896830cc44764b31967e282c2a78b30967f17d42fd85db16612cf634d8b2980c22ca232ac193051601841d684f5026a1954329863f0dba15d4301846a966320e421d8b309677061c0974b398c721b7a59bc28b14f52cb659682fe966b20e42a5855113fd2336466822a9667121c26449dd93ba0bfa598c44b13fd2cbe1ec84a70bf12cb631f869c96570b3c35748e581ca1a2c17f802511c92ca63298134964309d45904b2783b20a8a592cb2314a61c7a591c14d05c12c860dc82508d5f07a417382a886871a5c34d869d119e194c31f84b9026a0d0c2ba40e181c212e2199c8c511e50386357833280ab01540708134963f0b0c15d4b1d87760ef44614b1b87c60ef430b4b19849e06f258bc1130c2d2c560828a10920f18144838570921325cc4848572959f2a0c15581e3159d2c3e58785450e57231c39585ec9627169422c8604962317b4484857091af14dc0e885ed11ae0a7a587c545152923462d688d0961b14fc14189f2961307dc0fd81e71611))) (q (ReplayFast.packedGroup 6 0x4c3c84c0f8b622f7a58cc491163130361cf83a3098d302e1478b768687136c1a14261872a0982581cac11605237655d88dc94e313d4538422189ba08822acc0390ab12f561818bd494ff0e6453f4c098b620ada5b9c39b16e5280e1ca8a0288ab0e6422a4b17808a2c5a51ec3991479214e163885294fb0e6453e4b318b4e2cc24aac30312a9116e2ec845a964b0bb45924b1d860e2c7257ac7b515e9215e1638856861b13f418649ed89a227b2603c5a10b75297e1498a5e97bf0b24477431f890e0c7a4eac5b313a929be2d98bde94cb1fc453749ff907227fa4ddc88b13751c865328842823303cc08c46a38bc21a8a028c0510e410cf6028833c8677014419d4843857a210a602c1b90435300e0808c0183de0ab25ffc24b05c52ff61d684db06912bce150829f01ce2bca5fdc31903b2127a5fcc02b01d1146e4038be51019098e4388be5112509862b7851a82d30f0444b408788f6135424e4031810e003401e803104c6098413282e1018a0e440b481568f23005c006879097ef136c1988b318d92233c59883e297eb163c2554bf3842216c419c4bf182121c3a52fc1eb14bd2fbe2d9817e933f0c84284899e9667042407b8704867313f459940bf80a20ce2038c0bf00e208e25f6c20f056d2fae37082d297d311641694be783ae14ec5b54be589b615943614be3865a0f625f0c3c507b12f7e1e3812307d52f761d7819508d92f6e1d7846a97b30bb40a681749287135423d894297af2ea453a4bd5862a0c644614bd38ba218125e8c7bd020e03d25e7c1df03de0c3a5e5c9a106562f2c244844d087a00425e6c329007d2a2e026804f05750a5637f857f151508d611a80bf05291cae29b872b17652f2e4d081091793165c1ec4bc7878a033c1ec4afb95f60f8a377c6ef0ae52f1629f897286af0e94029835682ff034c0bf4bc38b46159429b84d10ae61bf415b88cf040215b239ac73516252f062b58b12977f14dc4844bbd85d20aaa07ac6e701ea1ef25ddc5df05d60b825dcc2870fe52ede14387f896fb14dc5be8bb2976b114c5174bb38a6e2dae23d8b6a9763168c53344098b9a1024305456d88f6134425d451b940615b428d4baf85d6210a5d6c193139d05fe0bf812486a713141a984cc9757039402b81349553085415d4a438a7e1f1205fc235017e08e24dfc5d111db10c4485430d890e07cc0f0830d09911bc63db89be81ab16a424384f9099209e426182150bc214742928599150a12a417280d5007a0c3a361c3310b4a1164378857f0b0a23b2352c88b0a9615444dd46a38bbe178c56a461183ce0aa20e9c4e503a614dc554849d094608b4521837f0636016c35286a30c221b0c21383b49753174c29885ec974f075c5d0c417135b26b42df44178afa161c20b85bc885310a422b846897270eb42334af7826e0aea567c47d15ed2a762158ace9433075c2a28b4d053d255e11386230b79255650c86a5063511fe45d8972882f1ba424e40ab882e06fc0e887cb08fe2104055850312aa1e340378819058e255a4aac2bd10862e844aa869b11fe28524aac41703a21f2c23f8841057a210c0c282ff04fa038c0558503037e206410885b1057e08dc0888053025a26f438d8a1488ff02ac23f83fd107911fe15e884309a6105c0e887cb03b207240df80ab08fe1d544188837031a248c388871d119e2314349862505fe2a743c6806f031a0af442182ff04fa167c40c82c7046608044aa4a9d831a038c09a80af0c2d105e54e8417057a13944214a9d81560cfc23f82bd10861d54418829f054a0a5c14c80e714321a94272857d057a210c2dc8713126a127c24e83810635105e45a8713172502ae20b80ab057a210c41a84eb08fe1d544188b930e3a1c4c3498935053e0a9424f82970532038c07383150c2a1e345c9871b0dc21c4c49a8755106220dc200883d031a23742148aa90d7923762368661816e186a20bc2bd1086167415e8843106a13ac0558755106220dc20b829f054a0a5c14c80e70c2a16e438e88c505fe19760c4861a882f0af446e884281570af4421883509d62a7405582bd1086277c41e859f0d420614200878c82cb0814338861a81570af4421859f09d616f438982bd1086167c0ec81c909d61d5441888370b7a1c6c35980ab01be038c309878d02ca02dc057834f06620fcc41d41658eaa20dc31940ab916a19840ec81c905420a643e786130cba18cc0c480ab02be059420b8146953b07443e582bd108620d42758841153a038c4208ba90f952a7615e8843103208442d88ba70f1a061454e89c097531e345d3c819174b08442d88ba3858e0ada5d0c2bd0b3a210a5cfc57b0b0e13b40e889e688ff2e7c2bd8587057a210c3aa8831106e13942dc871d0e321a4c31f847f053e125c2bb828f0c352e7e15e884309ca15ec2c382bd108616e438e86930542038c3c68b9f080a20d25cfc2bd108615ec2dc871d0d2620c43aa847f106e0ec430d4b9d839207643e786131737037c150447f8b0e11fc15080df01ce18525ccc29f0b0e127a5cbc1c90c292e560e884a2845f08bc1ab40b1815e02c42bb4b93857a1ae44214b918b3e13842dc4b8f95f60f7a5c6c1c70c2d2e2e0d5829e9713174c29a85ec90bf0a3c29e885e970f0cc41f24b538d920f925a8c2f311cd2d362c185ec857b0af440c4b4191a619da282c5d51436) (q (ReplayFast.packedGroup 6 0x8d2007c5df05e223c412f8887089e177c178841710fe0dac1b683650bee2a3c1b2836d09ae003c10581d310f61bfe5f285c5880621aa0e9c2c903a60fdc2e2807089af07840ee855a882f181c22485f684bf177c178825f09ae263a12fc07505e2177c1ba8c3f08a2181c2fc85290aa2097c2cc81bb05bd097e20b815b08060f041318937110a1ddc3fc8813176e227444a887303ae116427383ad0aee1c2437f87070d0e24d4370825f09460b4c18c819500fd24de2b289b7101e1fd41438936936f159428d89b7126e269e4d387f2936f0a1c5dc89a797ca1fb2131c8a304c6226a4c7c2f10bbe006c0a782e3037623aa4b5c417109a223c4558075102e1ff41438565126e229c24581e10a0e12ac25683890aba2c64105882e926f14ec49b441785d2105a49bcbe709a224da4b3cbe70dd61c0447cc4d1119314ec14388f8909b16a4247820d0a0213241f88403017d135e12782de882f0b3c499438f95022daa1c3c67d04550d4e34788c1118e1ca44d942cb8b4a2032139c7290b0e1bac24e426d84e615a2110c2470181074e2d682cb136d059e556861a8183177c16f40758442263c628807505da091c52985cf018206cc10a826f0a5220bc416859d134d030612382ed05ba052c00a896b109a1134529858d0b2a08843b4898f09ae123c628807518960e1c0de81bf02ce229c45684ed03a603040bb80ff05b20adc41741d3902e09b41c7852901b21ae438e8693082d059e1238221091e06f40df82ed14a6165416e801512d621343b4898f09ae01d4625838702ce200c4048811102a13b42ce835304da0e3c29480ff0f1216ec61a828b0e3a1c4c38086230cfa24d40e9857686a7205440884ed029611342c682ed04fa03040bb85370d7230d407f871d0e0219f42b98a7b0abe0d4a0b3c2ed12d6091c4c78387109a0dd452985cf04421da426b8c5100ea06a40b388a50ef6259c13e895309d2235c50789f311920a6450fc027068a25524b3c07505da294c0b3896b048e16342ca884d04421da4625838f01fe0b6415b882c82cf0bb400a896b048e263c1c38221091e06f40df884d089a294c2ca876909ae01d40b3838f01b20d562ce89670549059e17682dd029603040bb80d90b3a0a9445a8713143903062c685950182059c26283d906aa14424c7c96b05da023c4264769841a287a26bc2ed12d6091c1c38c5100ea1f7c3f087db0ed2139423fc47f0d7108866288075048e25ac1768a53109a0b742c9808f0d7e052c11084d70fb61f7451087e1131e134c3ef4a2185da25ac426808f048e0b740a584d70442294c2c986bf18a209a40df8c44931f09f448cc565177d135e00a8a2105262462110c24705da294c2c9896b109a1afc625898f0b3a2d9406c82211146204c2768b908443312c1768a530b2625ac42686bf00ea3144047898f048e2d9407f821f09ae0b642ce85cf0b1a138411085b910521c4c15b88d3036629542f64b918b72074445b82a48443312c1768a530b2625ac42686bf00ea3144047898f048e2d9407f84d708f62e4438887130e32233c49a863f176614dc11044d794a6163412388a71156205c10f82d917221c4c4178935056e135c0d98a5496cb023c226859505da05dc1c7818304fa274e2ce86a0931f01d4454807505da294c2c9896b109a1afc625898918a222b45be88a4872311341c84953914a14dc456473592a62daa395c5df122101d620183ff00e90e1e0f28c4904dd01d62038074818b0a2c3e3407585da25ac4268a530b261afc6258c4d07e2091c16e817f011e173c6288075018a0e1a35fc1e50aaa1afa1c3c827105220bc40f827b875a2d92062c2b90eae0afc1648c47036609bc2948c49018a228444d880f113a074439540c5818a21dc62a8898818b310c4c78c5280eb312c62883f105da294c12382dd0b2a0054007896b109a052c04785cf04fa0e3c510826d04d203640b3807518920e1c0df81b3018a029413d855f18ae1cd44e94c5785161f6239ac28b0fa61f343e387d70fb61d143c28b3f0e6929ee3c4880714f61f1a624c54d189131565f288aa98a721cc40988a30f3e0a2c0308a0e98a325ac17685df089e17e4627c5570a9e006a626c24705da163416f4c4b83c62d42624c5550035311e3ec87d10fae2f943ee4c458fb61f845be87dc9887310c27484dd1145310e3ed84d10fb9274e3f087a313a621da620c0e3030a1a2a37ac2cf0de930fe2fa838d0bed30f62bc85ec8e4b017c392409182e205d405d8090987722d44698985054130e630d8c3781ce1f3a4b5c2ed029e178c4b54417882e0a8a2b5c5d908ae18142b584668c4713cc2df862314f530d627986eb11fe12742bd8a1c986722ec2df4c318f9e29d2617c08b04e130b633e822c985709141344c298bc6053c1704c278a422942612c1d10cd5308e61185a5032620642ef882f0ea2206c2e78c25080616ec4164c2588b21c4438d87310dc22c4c234846b0ac6109c5014c2387de2092610c0c9022d307e31b864b022d30763498b829837150c60cc42d0be1305e2e88ba912e617bc2a1842712292cfe45a88d3054a0a7c59f8bd68bcb2af41b8836f0bc92ef607e8bbc982b073c0e18614947728ec0cb4a1f891e077450f486789de219a609c14f02e930460a7880494e30a345384a0f89d2283a2acc3290ab1214e00988528f23) (ReplayFast.packedGroup 6 0x222c01a822f0b6d05b643584f10b7d028655680a30dfe29ea01ac03511160284051c88708ee208a050c0351116028c05082c9104502864118035111602841fd887b081621fc5f2840c814300d444588390aca0e8444787190c7e1c6c37087110e62212c3b287970142181c43f819302da21ac1fb887b08b22c4c2eb846a82db0e841b286a3111e136c1d685750ae211b41438529084a1fc417785f8814300d444585ad0e22233c0518b810b9a220c28589eb10d60cc453d4035806a202c05088230742223c051836d06ca0b044a888390d460bac2fc82a903e2156a0b5c2f71721028601a880b107205ac3f883a1111e0bac1b286a3014602840f48a1102da0b820b5c3a1111e0bac1b286a304a624da01ac5b50e361b8438e88c50e220e84447884b0eca06b441c803503a6109422784410f6e21fc0c682ff050e1fc4177839f0aa6220c411816b05be11b42348429110e08fc2ff847b04c10e7e1d0888f05de0e4e30685f483a700d41178839035a0e84447871d118a074c2fc82f105de1edc3f8828705fe06141c9422f89b21394443822f1105074e0e9887f006a20e41d0888f073e220c2a984050fe21e5c0c989f0873f06b42da83a1111e0db41b284950ab60e76177896c872710143cb41d387fa00d641c81ad0742223c38c863f0e3a231443584f1006a220c0e983930bf22ae429487f1050e15cc2b28823110e16c41ce439389e20e8444782f105de1edc3f8828705fe277c0c2887f08021e5a0e9c3a1111e1094227844107261eda01ac86b107206b41d0888f006a14a429d87f103a61edc17785f9084a11041c9c87f04cf063449841d38a761fc41d08a03111d06b61d0896b111d00d643584f10e2624d438e8693035a1edc01a87f103ae1ac20d6c86b09e21c6431f871b0dc21c740d6887f031a0eb416986030ae106b6312869310960e4c1f6840110f61e5c071818509ae0a84152812f17560a3c0d68b16806b0e8444782f910d613c42da8af9104600d441c416b8146140c2b6403587da21ec1d183a1111e0be422783650d462ae444185f90a521cac38989350e22233c051839f10d627b444382110b621da426684790b2e126c24e8313037e11d41ec81d3006a099c0b54b6b8392185a57cc96b1223183448849cd8b662732520c19507cd246601e832c8fab044415a439d81460e7c1d1848709fa130a117c0a309fa30341cf839d064208bc4d1460989a22462051c0a30fa915b605187d504223032204c59f117d0fd619883de8743208c30488870b46159405187d50742220c29b84d112e611fc391888b119e16b41648af90ad90e8630488870b4615942f380a30faa0e844b987230e5223fc520888b0b5a0b242838b810572102430583f5022221ac5fb887a8743168c05187d50a7a14b45b58be707422fbc520888b08ea2e025f7c5d110961d941c987110e3a1c4c39888c511a62aac17f85ef0826217a5f3c5e701461f544258765072621fc3058b81111628943508bb3884e217a5b5c5e701461f5442587650726060c1d0887f0c1606545c089151116109c51243a187420ffc445460981461f541cf82110b6211dc19c8c0d1116220c267884e88ef028c3ea82110a0230321d0c5e7073a0e842da860908ee109451245c58a7a3062051c28b014617442e2888b0bce13cc425876507260e741d0859d0c12287445f871d0e2614f429688c511a60bfc2f78183084a11dc43f842711a12bce18984a2940314f421985f0909f14dc23f46698a7e17b21b5c2b717de0ad2051c88f0b8a222c2798823014616fc38e88c506da0dac1b289ff0bbe2f9c5b5828b0c3223cc37884491765028e2e2888b09e6028c35c4157820a26da051c7190c7e1c7434988c506da0dac1b289ff0bbe2f9c16f82e116d6117c2e2888b051613cc17f80a3031202d4378857708922802051c79706da0dac1b289ff043e212c3b283930146028430d86370c6619a40cb815b02ae005c06380d304a2213c161880b182a2bcc617cc3705492f9e1b6836b06ca27fc2e2888b0b3a0a2c279884b0eca0e4c17582f105de202c37887f1039616e438e88c50d260bfc15288e1031230e25d9c5c5111613cc2df87190c7e1c7433e876507260ff42fc886b0a5201842b9822b15b215940b34b9181fa26da5b5c87f06d60db41b289ff16d61714445828b09e60dac1b6836505e2277c3784b6b8b8a222c1b6836b06ca27fc30684f310fe0a2c4ef872b0de117161f885c510f52d962c08aaa8b8b2ab420384590f2e2d3c2e24b598bbe17e25a7c193168b0a2c58ccb4f05a5280e2278a02955b0ffc43f4a038a5214dc44782f90bf1176621286fa8baf175c2ec8a02951313741458918950315dc54482d284330bdc5a241b983720862206c40d10d529ee1f8887a94ab04441f248cd84022332510c2c30559283e0e582a4936f0b0c155498f8b6627424b5c5df1071251605b8914926f028c050836d05be0b84128816d036a0aba46ac2eb0555213630d828516b1016602c8a988e6b0164116470983ee2842363c1eb185d0b8e2188a2484e307ac01a827082d703dc0b586c7037a164c1714707850a24522e0c4d30e69135e0c286a084bf0b04154423591aa25ca0e9c17302ee053408486c6801f25ac426800f0b5a208c007807505e2177c4a282df029e06d40dc824f049a006c61f85c30b82)))) (q (q (ReplayFast.packedGroup 6 0x16c42dd871311a600043f08b2d12e6318c5214001810a16ec38e86870d262314388873102b616c409380ff165a318c58c827f0396238417f82a50b060a5c14c8183032a2acc0bb8077048219fc3408643012a00040744c6381fe317403a808918c6175c2ca85e10bc60f6418583290021318e0268c62965b1094226843d079628943518b2d15a92c663fe87ed0e921fa43f78a99944a2786213842d16ed0506042814105f20bc440085bb0e3a1a4c33e87cb0e571f9c13f81cb106a2a6427b87348283021439580ff089e050455385b10bba2c6462f89c302e105060a08aa7011b113c07f81770bb6177404689e111160e2c1964aa78b6a2442395c0850b6a1caa02cc88d0efe219417687fd04fe072c4ec88e1154e065402c4a9990621d5441b87e713b223840ca8a9898cb18342fd408d8bba176c0088451011a05da1c9c54b0725318e02782be98bf16c415c4c4f989e0ab2042c085080e227c62f87c1031a0b0c1f981050556225c22c8baf137e22b2630c0f102021c3a62fc08505862ef44214c5b8b6203c40808137003a085458f4085974a0212136c4c9098e12341364c3184223022042c407010930460c689be963304e415c4aa981de03ec38f408587e6227c3ef889708b2021458c87c1031a26fc20288ad10ea2aa45a2c7fb05de210a58cc815108603fc3bd886111120bc41768c5d18be22b43fd870f0ba2007c5878699116a234c4708b8918612c3e0e5827f05fe065430d87cf053e23043948bc4810b227c1f9889708b21f7c04287c1031a10145a288749553063422c827f16311a2e0c6827f03960bfc34586990d3e039c45a86e111c211ac3e783af0c350216042813f026e2aa2042c8150fbe021445688430e5718343954b0187863042042c40510ea210c2e88c5d18be1c3c2d88085027204ec5808b0f0ff6022c6304b0f84fe072c58788a5090e316c2cc8037079605da587c1cb09de2c3a62dc487065612bc01f852900ee1a12042c77d0b62314c5808c5b010a31860bb83cb089a10f42cc848d1375317e2d88215056e04f43ab4c5d823625d2587cb0f0a8a161c1a94b018b2a17842f189bb089a2c041ec4aa98b6203bc07d8aa90e1d2a6e3fd827f1535316e62d89810149316e2d88217057d249e306892698b305dc629c141057131461e3812301ae26445374c4f83be07bc3874c3792660aac61b82a8989b176c5964bdf891e2f7a624c0f9021a2af2165c0a1059531160a680d69887112c606c011003630325bbc4f70b7e1c4c469871d118a29045bb4c39948224521b6c37306d902862ce80a0986f00ec3874c19865607e4257495983da2562606c0190e2d2fc65cb861a97df004400c801b0dcd2f9e17785f497bf08542644961841625825e5c1f3010a00fa5c8c7eb11152d5e1458b5696b314a45ac4b6b8bbe23aa57cc2c7155b084415a4aa7941a0892050caa70b4a225c05083f30f412a9e20380a10b4a0fc43cc4a598b46169444a44c594b21c3a028c4cd00a2131254ac0f717e12a165b5829e94f7155c1284a4d8aae26ea501c54b095d25ae22588ca92a713c42728870926f028c0b640bb82e205d40bd80bb034d249617882e091d70f042cc48cb8032004400d801c91730c2c25648b389ee13b443841fd802207f2447c01900361be2445c32b064e0dcc443c01900360c2a441c0190036004437c487f8916166243dc3270aaa12c2435c5f7187e10ec4dd435386a60a7a429c04702cd202e145880a90971894088813290931c4c2df483980361b42411c44d064e0f6240ec2f91571202e279894e8fe315e432c47b784020ad23cbc287152d1d960ea8b8c8d8315e43604035806a313a03ac03500e91d0e01a8bca802300d40084019806a006237fc0351039180601a8852803700d400d45ff806a29322ebc0350e85029601a80a48afb00d4459457b91960a7a1fbc48709550db601a8a451092004455e4261889e028c12587a6814316741b685a5112e0fb42ce836d113e210c1b6859d07ee22b40c98261084a16940b485a31152225c2cd80a101b20f641f7831310ea15b42ce88a5115a15ec4a984e7117225ca2b6c487064e16642f085e31375142e27e850a87ef16741b685a5112e0fb42ce83f7108502862ce836d01421f7c41681930b4622a4108857d0b360a8434882bf137a2a9a1fbc59d06da227c2d283f70c1a15b407187c10b9b0bc4395456d832615f4150860117d61a4226bc43b089626ea1b6c36d0b4a0fc4412436d8b4a168c1b6859b17be135a285c487061a268403844d7814216941f887d684ef09dc2b44477890e1662206c2ef16b10fde44b83ef10e90e8e2ed85dd13750e8602784c8845f15ec117436589d21272117c53b09d22a52050c365014208ba1cfc5df10850d962ce85a5112e02841f6889e845f16941ff83f1112102862d285a30af208bc0df81d105160e7c05089af0a520d94542836c873f08bc0e881bf0b46167445488a5134621d43008b4e814316942d1836d045e07442d2859b06ca072c0df84f9090e2a1425683890142154c2a58a650bba23aa1b6c3f111290d961f8889284c315e4300890a845f064c145857d124a0bfa0e9c7c1089e22b20d6c46906f211aa0b6c7c3089a10f456a40a3889e10ec22586f081430fc444c4035806a028444585a3014502862ce80358142222c01a816d0142) (q (ReplayFast.packedGroup 6 0x10fe0008127087e1d3440488130f8e13844c687110e361b2435983f3101a1164202880706620f7c39283e5109b0ef45b1861a887f01cc00081270b761c4438986c90e62234c21f87dd0fa61f343f085d107e610143eb87d108b22c4c198856707ca29d432480cc887f0fcc2dd87110d9210fc3b5845918ed10fe000807307e61014515843f0736221443c85e58d8621a221fc1270002056c20285bb0e221b24183871311a610fc2f288731156278437d45e581fe16ec38886c90e26234c398815b024e179437d84250e6a11645198c5d00ea0bb43818c630112002c2c685d68e6b174455545e5860e22642f28876887f16ec38886c9060e1c7433e88c5087e21cc3fc88ab04fe072c39a8b0e887f16ec38e88c50e221b24183871311a6213421f4307860a0c1c428845907bd213637d8427085a02343f987ed0bcb116463f443f8b761c44364889910ca1ff422c8aa70bca0f82046cb8911a231c2039c00100e6013408d8137011a203c43e88550ede1f644c6871d0d26319c4c6871d0cfa23143ec889d09c21dbc43e812702b6321441e87f50bbe0bc42eb80750112007421f84510e57291c008408d80e6047c0888001011a1f743eb8459080a26343e8871106622d4a046c073023e0444000872b000201cc08f808d080a28ac6358c78811b16d40468a2f0f951cae409880d09c211642df87110d920f941988405100d023604682f900e604e409b85b50002113c517872b02e217744e1408d811a2632039c001109a203c43e88550ede1f644c6871d0d26319c407898d0e3a19f446287d9113a13843b7887d0b6a049c0ad8c8500e61fd2642c27f039631c41168c83815a28ea395c5b5080a28ac2df871d0d2619f439582f9122121361f98001109a320c3ee87d30f9a1d143d287d7031a11644c684050e3628ac3e886e103161b0c45881ad122d320e42683f30002101451585bf0e221c6c36486e118f2116463b8c6b1006202440988070f521b0c198818b031a159c50d8c818c7606b41b14c6b945616fc38886c908b231dc38d86e1024e32040c68b7713be2aec144861b18d61924182811507c9320651585bf0e221b2422c8c77024e1efc3d787b318ff0cc455383de98fb1efc63dc3310f6531e62df871d0d2620343b5887910a21ee45bb89df185e30e263bc04500920f9262fc18b18d5316e0c68c70909b0fcc2da8001024e101451585bf0e221b24039808d0fba1f1c3e987450fa21f5c3e2833108b217941f2408d8e3a19f434984050b6a28bc3954073889e03fc20282f9011221346298177011601cc0a1808d12d91cae3958800945f113c477c5df05e225b2426c58d12d917964c6871d118a0334324884c84370a1417f4085857e0b7c13a821a800316c400082c311de17940428a2f0fb21eec4c6800118b61dbc42a887d05861c7438988c511a6302445085d10bda17bc1c182ad18be046c63a87f503c607d400e4c75953a2e246388363031218ea604c9b715eb0bac41e4a2f810a28bc4c64a8b8ba21164476c18d11d928be04285e500021c4c4698c7518ee047409b8c09136e28bc3d682e3108928be16185b115160b9c15b8217014a029c2028a2f144a10c421684270f4e2e2457a4a2f8f8621dc51787fc98ef317c0004c758e3a231462f8137136e0bd417587e70f5a06343e58c7184fe0bfa62fc2c318bd30263f08a390f4917966048215010a00040b585b1058603f454589e5055a2ef41798c71023617940fd898d18e71c4c46988450fce253441f4c7185860ae24e8c2c313a1302600082c3181131be5de883c98db1c442db4ba581f61c12000cba5000131ae2dd871d0d262ddc617861a8317062c5ed4c69819a18dc3254aa78b761c743498589077a26d414f81cf03861902000c0850002203c43e88550ede1f642dd871d0d2610145538c678f762ddc617865d0d4230e6144861a985f30545214b778532037c4da4aa7907a1f640938aa718ae1a82553c15b0b761c7443784f70e361acc38988d30cfa1dbc43e8aa7114225cc2948a3b0512017c05a822d06a206fc0e883131136121c2574aa78bbe0bc4553467f85de2ae2000c4050001050651289730cfe2f4a066cb67022a03344da4059872e0cd2000c0850002050402c4a99902e0b8c3d4405980b21a063f082e30f49016602c87b30f5e1d043da8a990f85050600080850d0205043e388070f5213dc4ef827f0fc60bbc40041418d02000404281410f5a0634350828b0f95050609382ef0b761c7433e8693118a05043e287a5165b063458cc2870d41290e617829e8283050413f81cb11c20bfc1528297053206343d987af0e8213dc39a8640945f06344ec46818002021434087cb00b21eb2340c0850b62177c2da896d079710ec22583cb189a16641b980110036006418841418f4e01660c6880a800302140a0868100020bb402c874d100620243e38807102e1f8c27b85d1144a22fc4ec8427085a14d446840598b761c4c46982ed07e601643f08bc50f8901662dd871311a61c7434982ed0b622c644708589178a16ec38e867d0d261c4436488771132016422c8a2e8d0316ec3888731108a17445128ab3084e10b44188755106a2ddc3e5400182820214000874d1006202440b85bb0ba20fcc388871d0e26203439888c511a62c4c51289730cff109c21682418a2a30e2000c141010a) (ReplayFast.packedGroup 6 0x5ac5de8c730b6d06ce0d9887309d6228a0d9c4df09a624820ccc1b300e5045636488cf07be16143db84bc81f701ac07d819f02860664052404b809604520a0c0ff0bfe210a08ac3f307f20004454840517ca21d2066c1d50c2901ee22c833100f61ce435a86e107ca0f7c0c5884c80f7063422c8331019a0f9450d83df0b020ef458981150ace191c325865b0d4e18dc0a3842f00f606b40b186630dc903360c684590d921b64214818b035a2d82025c001024e012c20280cd0222047c0a0839908ae116444c88950ed6214443685d109be1024512846310be1a820a0c94502b605044098807101a137c19885b714520f920a0c5bb0e221c7438986c90e6223144698307096a1ddc4428141115512d62dd87110d920c1c38d86e10e26234c398866107c20f942c48581077a0e5c198860510ee159c25a8a7513ce1b543218bf88cc321e444c876b10da28945e9842d084e159c48a819517b518762e8817d8b761c443988aaa819b012c0398001139a033422c872101fe17fc41d40cd824e05f44b48945019a22ac60887be819b01141638519024e23b44e185bb0e221c4c38d86c90e62234c370830713220334324861d01b226d42c1858916262acc1ef8567066229d443b461d8b761c6c37082c71272292c3b8806b0286060c55d846b0cc21a820bec17d108220042dd87110e261b2439888d3060e21144b986fb0ba22f4c0668383084e2acc2b3861c92d303fc2ffcc5d058e067c49c8a4b056a1c5415c8199029625a42c6814305ca0bb403583711641012e03982c70002012c088811f0236047409d84050bfd245e364873116ca0f822ffc9170bbe28bc4a2839908b22254406876b10da1ee426f85bb16ee277c388871d04fa233c349860313a2186c05382850bfe1fcc177897e93a321443b58a43037e08cc100820b09761c0c2418a4e9397146c4094945928a21cc3df818d0b762fac38d49458b761c4438d86c90e621b84183899118ee0f841f2858107760e5c63e8605031a159c350846b035a25124c8c86d0f7206340c58990922f28cc0bec8410b761c443648835170e20ea025c40500e60004025817d0e43116422b8399058e273444a880d0ed6214443687b909be06342dd8b770e221c6c46786e10c060ad410084bb0b0e12044da8a7f01ce11b421789f682fb012c03989cd145e28ca025c001009621cc42085bb0e361b8451787bf031a0b4a025c0730002012c4e685bb0e221c6c36486e1060e05f43d6818d08522aec23581ad106a20ec3aa8721075e245c361417d91da16ec38888cf0d920b1c28c89c302fa040c49c82b50da21c0c100833109be2e3a4e1c5bb0e221b24183871b0dc21cc400986010232060c05289039576029c0d6899118ee240a4c8c1ad15761dac3dc8aaf0c7610a4302856706c523b63a688031012201c3d4880d0662137c0c685b70d861c4438d85670d921b8450d818b190105f616381270b761c44389871b0d921cc449a86e1060e24e452582b90b221dc400f806b0286060c55d846908d606b421283d906260cac19488ed18ee26440d2817d02f21c9c3508011016e144c31b863b06c6192c1dd80cd07c126460538903955e2aaa476c76b10da1ee444983af16ee2fc449d47718ebe1bcc2128902809701cc16380ff089e067c025891d02921c52025c2c701fe067c02587710285012e163804b00d624e43af48d186620d323afc30f0ebd067e036819f02851dc60cc87159496146405241b38b66272a039c40700e502360fd81e7003901ce04687d90ede215443e8001113a01cc161889f09c216fc388871d0e26233c46288d30e2a06cc4508405020a31bc156886f0f761bec2198c7513da2b2a0d9c2c3181203c40808137003a20f417581b305691c5604680730586263c448408d811a01cc1f981050fae26dc22c87cb05d60ba43f08c110f491a0638a85b6811b101c03980010ee2023422c8681115a174408289b70e4a23b421f472585d2210a340c45907b62634388871d0e261c6c3648731118a234c35986e1060e31dc2028105145626dc3928681031a31c447187fd05ce2112340c4590f861efc3da87b317a628941988567085a1a02392c2e905e6211441b8841106a1f9c2e88a250bda0cc45c485490d03109c3928914811b1a0400080730ee2263438e8713118a234c46888990ed621e44288105136e28942168427086202343dc82f30fe5234628280728ee31dc40828baf136d1dc63b88105136e0bd417584051456277c13f87e68ee305ac3d68735820a0bac4db468187e6225a282c5b313a106ce0d982a880e701cc2828407113d14160398001080e1a02233c5d108b21bec48585050e5a06543708915074e119a340c40510ea22a41f98be5112d17962ef8be6887f101c3e043f9880e225a09fc275180902162b28b5680e701cc000843f101e21f442a876f0fb222842dd871d0d26319c2dd871d0cfa231438886c9144a10943ec889d09c21dc43b7885510fa049c0ad8c85107a1fd41768075010a2244553840501fe21bc62e8089066200742eb83e3011616340888c58810b16cc08f83f918a60cec04282b90b2a04fc1f5899102e110fe0398001087e2a643408405145616ec38886c907e60c1c63c87350736179444247358b761c44364845918ee1c6c370873111a20b8c39a87be91a311643e18c5f10ed))) (q (q (ReplayFast.packedGroup 6 0x1ef43fb82e900ea2f445f84ba5888e05da488c28b178a072c616872e9207240c38f4909851613742b2878d18ce24220a4c7a30f3e24443ce41218242052406b44c58b66271c2624b55850e2d52077c0ef174931ae0fa81e30e1d31a618283090971319e628853f0f0d318e06882e498c31f2c17487a493cf07c44f347218e42211417a87e68e430bac39043c9831e18ca05dc14d01762f6406b808f0b2a0f245534c5f921e1e7a62cc82f05821f82629c6e11575314617381f70551307e0228c1e985f018427b822c8e0f209c15ec2bd0bbe0bac5dd8c2f05bd11462288706989f25444134c2f97e203442d682c51506292c01d81b5157901fe16082aa8043008403f4c2b8c1a30462fb85df13712546160895090cf09fc4334c0980460192602c1df03de1c5a5f8c2c505551c1e2a885f88c5f141c5f8446197121c1a1dfc7cf077e189a041c5d103262e0c152862f0c36039430c828900b61a5c34c869d135e1cc446986fb14ea10b45c485150106181423080b8946f0a2c0e78a97135e1a6429688b511a629d451b8c149807001408b436d8bbe2f9c03a85ad148e24940a7836c97ff12242554be788a22e762ab85f8804b02bc01286168ecb1d945c14b538aa63192565c37f15952c262ca85e30bc22d4a280c501091e2f9a120c24116112e4e02582b0940724a400e48dd8912280a1bec4fd09590906203800106fa0fcc3a8881b104220bc41688250ba228942dd842d084e1c4438e87130e6223144698b13048225ca315c9210f710df61be813d000203c21bec40717250956245894082c718cc30d8b9d1485039e23688dd016e290c31b86310cbe18ac0a3816102c6039c1be825501012e4e000882d080a207c1f9882508b220645c985bb0e361b8438e86931042206c3a882f105de1eac3f28b77031618cc30d8a4303aa071c3094b93905a16ec40c85df0e361b8430685f7084a2e4a4c1c4e70a760eb44c14bf989ce126a5f8c4890a9612aa5f5c1ef05610866166821897cf08342644bdb852230aa078c7ff10320b34175893311aa300c078870c9787077c0f7870c977b1f3c0e3829e971f138c1988b8e972711645c9466991a619a25d7c2ef0bbe0f0c16f8261049617e42ab86f09737123c4804b8792621f425b2c4ed0b71269e2b289a6966306d43864aa7829a2ffc00c426b83c609aa4f0c6210e6d25ae0f381fb0e1d1dc60f381fb0df104f6000813d104d196e21d896a827b00043e48001080e0fcc202813d0f560634416875110362084412881f08b2262c38e871b1032231434986e10c9611a447187ff084a196c417413d8002209c0008b310f92056c3b880ff080e20b4417898d0e26234c40c82e913ca239c09e89f70f6e20a44a687e500ea07d438647b783ce27823b8c40707e6049c41687511036208441287ff131a11643888aa70ee21b243db4b318002101c5984b6392da2a845b0c5950bba2d4e44583d8807300e41964b31945e2062587ca2b1152138c43a4b098002209a565c38309452a6605a8a3a94ff07ec00e4a5592020abc23c81bf093d06960d28824949f154c2f241a590562f9440f40b381660692519c1f5055d27de0a68b230b2a035a4f3c1fb03ce1b8a4f0c1fb0e19274617a89da878f0f1c62249c3852e0a6432049b5869a18e631c8718934f233c39884bb0afe2aaa435c7fb05de17942a7886a91f723ec2db499189be263419881150e2125a64d387f88af7160c2bf857a928b2c2454141158d92295408a493f9486186a49dc2ef0fc524863df8be50f6509ee145827a92230a2c5e146d98d26231436c87b89207046c15c44b591a612d2476c8c50d26192a45eca45109b183443547b798d20f823b8c289032a1a82390c2e70ff91b6643c876b10a2192a35ac2ef0bbe0b82330cb9f093d196e2ef82eb12d9192e3238c2f05322e6a323c65d18720bfa322c1ad116224522ffc5e30b3112d629f85f088cf0bc4488443f85d60aa20eecbaf055506ce1c08954834b02dc2354199831a2d7a0b5c6a305c1050645e85ee826f0ef406483e281d70774119829105260292039ca3d1555000620380008097077c0f7801c8003012c000889d00e603ac088811f080a224444f85bb0e2221bc26f83310aca2cc2075c89d139a1014448889f0b761c4446782c710de137c19881150c062da415a40878c2619bc102404b809601cc1638001010e013408f811b026e313c20280ea8233077c0f7870281d70a6c16382ad03be07a40f781f10e0606cc0b584590b6e1dc4370871a810f012c0398001010e1014454877b10c22224163833b10ea03ac44b8331020a0aac15681f1114a13543618567028210fc08c8baf11590466218846681d70b1c2d9893f18c231446274087880a012c0cc829b00e60b1c0008127020a0aac15681bf03be07a40f781f1036605ac0d281190732115c22c885110da1fcc38188930f72031c1e2891d031a05142db871d0e26198c49a893b010e0c4c18a83190a660f641b184250c8a03ac0b041a58ff2228c2db871311a6253442082eb11550466000807300960a6c1638105055a07c40d985b7009601cc0cc82c7020a0ab40f88711119e046415a883b106a20fc10089428233012c0cc87110d920c1c38d86e10e6201cc1638105055a07a40f88001053606cc0b581ef03be292c3b886010232060c48181a482d7) (ReplayFast.packedGroup 6 0x229c60784e711560cc42b289eb119e1bf45aa87fd1656210a0e2c0f5038a20ba4f2c27f13b9071607a88770002229c2778817058a16b4030828b15261a6c4798aff0f8503d60e2881107e220a407a87db07fe1d6c13140f590e20004030889307fe226c0c98459105226ac08881331412194c13f86dd0fee238c07a46f589de14dc14583ad15011b3650d84270d9918262358b39069d071630481c502ca0ffc3e487ff0c161bd4415472585d22792304c1c507e21c943e881650c111c960e2800102ca0ffc4f987250a6e182c4b98b7f0e5a1f643eb86e103262fa2392c7dd10261efc164872493e727cc60787d915161f5a4f9c89515162272488c11113e507160e28807103e0fc4162886d07fe21bc54587250f65071600081c5122127ce1dd83e0922308d413d87ff0f5606fc0e68b510fc90e1e4288a8b10a90716544891100020184583827b038a20243a684ef043e1744062853713e625cc1d8872f02ce0e1a583c5ad058a2c340df8b07021a03e408582b70de608543df4b0d84f6000257fc2c50e4b1c944f24911800208d629b823511e5243e2a1891491af104c1dd83de8ddb02845c187cf16911a2e2a28afe84f714dc13d8b368cff177c33f4685955e18122e5c2891749102e2b284db0971000603d8001102a1e84050890885ab180c25c407b80020b5403d43fb8bc6006a1d0c1d105a10b561fd840b0596090203dc00100f50776177878c80f701ec3c281dd0f15008627a828b0ba214fc0e58b0d12221a141d4802085a3174427488d70a6e161c376897284f72d044b9407b8f12087c1ff83f108061e6c3cc879318fe0b4416a85c90b9609ec3d1845901421e543c7873d0f1a177c2e6878300f61e7c1e585f705de1a2c3c3427b87fe100c3c9827b18fe1e3420183f1017e0ffc3cd890f0f3e121c06ac3a101a909ee3cd827b0f3930361768a47185230325aec0f702121c5a168c78905a22d7462f87a298ff16b43c54c5f843e0fc420180bf0f1a1e2c2ef85ad14960adc15c817f05ca035409f4b5d8f120b442f383ff0f36243c3058c5e85a30fc41ff879b0f3a1e342018793121e1e7c2d4827b0f460a2c3ca878f0e7a1e2c15b82b9040205fc5ae89250cee19e43c188b50d36192a13dc5d104f5000600082d10f420b0c4164035806a17e263ec0bb12df113421e8aa685a30b14168878a800300044b7882c98df2cc4417496f880e00043c54149821625ba000c14918de0fcc2008aa3000131be203814982921e843c281dd88061e4c1ff8c0f0f360fc43cf8be50f3105962d18164829305246378c7d115a04140ee4c7d880e31be0a487a1057a1e8a5bbc10d01f21c5a487c3f108061e645f2879287f316b463741498292087c487813d0b4a2ddc1fd83f8921f10040a4c1490f421e7c2e885e707fe1e6c3058403121e1e4c13d879c8293168c0a48909880209020a4c7a10b5a12cc2f38909029131e608081fb055931d626f84d310e12df65be822c98e7012402384bc949b16c410882be84e30bc461485df164609f414387fb00ea1344522870f149a09c254dc81515361f7a572c18511e62b9417f4aad85822ab255ec14d0df125de16089770b660aa415589331496048c01d8abc8377149c0dd849298bb177c17582df17760b0462e82a9055624cc525803b01a20dc24bbc2c112ed31764a882c116420ad261ac1e914212cc640c8bbb0bbe0bac21f88d505be00ec0688b3086670ccc38e4bf78022006c55e4b8f8bbe11246148451154226ea1e3c123078d2dde2828aa292b313f44ac4a5585e20bbc3d3464585d62952018c369006115f617580c0808714dc61a40218086008204ccabb0c8900c604c803089a30bb42be438f89a20e3a54cc5a7171d269e1ca8a988153168c4d3402181520082567c0a116ed0c261848ace88ef16c423b4bcb8b4e2fda1b6c2f106d903ee00580fa81d70054075406780ce2f2a2e0c59f0b812f9e17c8be686fb121c1be4059809201625efc0f718b9250e2d3894284d70b9c1354aa785da2a9a492c5df12491afe24586be961f028450e40ef81fa03ba280c5a90a01196e10f8b0e8717110432d42758b622f7a01cc38b007106e613a81b892b3121c4ac493b85d624ea637c5b11151319e14c82a0985b010c023874505162efe279822a974b062417f40298d26198c52182a102be00a43e743f789fa0fda1f3c29707cd15f603a877d18520b7c591824504961c3c2be89bb01162e9221cc43910812df60218c8287931a9c1e482fe8e6f24b439b4b118aca2efc145816494cf15542a68a788c13303c43943e78f9e185c56f83e682cb13442b285370ba225cc5be860916221c8c1478395119e299c02381ab02c92fc63388204956322ac3ad882e888b1d6c3c543438aca0d0a21bc5df05de1794222854f0bee10dc5584a8f85de1fb241cc55114c9148600c80111071111622285570bf5106e40c85df17760b7c2fb85f5187e106c2908a8e941b0be42fd44c1941a13025e8c1f5142110e63df84390ff12b5e56c8ad69527194c33c8a9295fb0c0c184849a81eb1ef41798a8317e207d40f180f482e715f40b94a9f8bc62c8a223c18f0c32016c34d86530cf22a7c096443980ea2bf450881f50df2053421c8bd9011e0b842f18aa6887310e42238aa7954e178400c46578cae04ba4a2cbd118a21e9c174894497a3)) (q (ReplayFast.packedGroup 6 0x8604188ad0fbe002440a80010ef622244308b470e5e1bec212812705b2045443a806101ea1f0401087fb00ea0bb40b98a95064e023c1ec81750b2205fc15c40218002020c456881510ea1f7c030877b1112218407a802080130454041887500020184444812703821fec13f8009113e064c54b8a090d361a7c32986790dc22eb406c80c902ba0f6c2d983c1183e2b745ee865b084a15b4509415d90ea2fa444b4009810604540e087fb02ba1f041f68008844b17843f541c18e120b9c08680f9148a1c3c35f83fb14a50576221810b05d2239c614896b13ee2f1c59185e11115002613f808310ea000444b8061115a22243bd8861030a282417f81130d321a6c34188d30ca619e409a805512e61bec5c48a9d0a9205741b18009038208940d88258822b020c4168115108507be1608724822b08d40008083022a227c0c988a5115a22243bd8861024e09140f78815038a0f043fd82d50f8201d41768173011e113454a83c702ea05dc387814b034e02f40f58bcc85ab16cc4df83a708a604441f58a4d067507be16084c503de0b4608682ac848b00040418115024e103a11ac083105a020c45688a5022a227c3ef8875046a16cc1ed80010fbe22243bd886100c213bc0c982450d321a6c46986530cf2305c1448adc848b01840c986ad0c36305c324872f0c4a2eb46108132846b020c00088ad114a045444f88750326225c22c86f4822b04544214165920a30da08ac083105a020c452823507da020c08a8815115a059443a417385da291c61489ba82cb0004430877b1112087c3be8127038a1fec16888a9149a04440bf81650f820bb42218a4718520b744dd8245011e05ca0b2c18501c604bc32888b502ca0a92168c0a109aa2c420e2c94d03ae1cbc0e288c50d260bfc5c18ade822b020c4568875022a0fb444b41158eb622a426a847b0b460b0419886af0ff6253439188cf05aa045213dc1cd13c908d604187df010621d445688a5046a20544c482d0846b000411a827b0f8206fc059c2e911cd020e1f8808307fe02cc42188a1017e138c45580d5105d138e44c8be510ed020e05983ff0106210c1f8860b104e02fc283881f104a2a2c3d5874317ca20ac2438278874f038c32b8a38858b043407c801c81070ffc059800110860fc404187c9104a209c4f9881e81db178c445408381da0fc405f80d5188e028416289af0ba20e9c0c9808308b20e844f9884710e62d1c39d8aaa810702842e8886d10a21dac1a98a3701050e9e05089af0ede21544378891113a2d1c03084e306621adc36986f70e5e0d344b986fb0702235c21a8515070f120425c42c5814226bc0ad8387058a2a2c51c87d70db21cba162c76f10de1f6403080f481db16b41f880bf074e13e424382750986157c1f885d109ea18440c982c50d2e1d3440488070f8e2034030845916261cec39c86250dc22eb4099846b01b2032408883af0c36190c076801f12ea1c12162c7a90f4a0b1462889ab0a021e9a27ac15b0b5213d43eb880d058a31444d587f30a03044428044f58ba21164589891b16d90e9e1f88a59135e13d40ad861103261a5c3a68803100e1f1c406881300c2138c22c83310d861b343048567074e2a3234bc2c50e4913d61f884950d2e18443d487a50d9e09fc27a469795221cb42d444f5952216b427a82ff02221a5c4d582bf0d92233c403880d1026080422c8a988e5b2a2c51c87d710da20343978061109626aa2d4c80f0fb20b144d58c5102221fd4280c27f09eb2a4417f8a090d320184469886f14721eca13cc5a90a0209e438685e10e5900a630d80290e5e25cc5c48a9d0a92245206ac48709f216b406a44db89b61f7427a887289b7136c26e87d0928b2a742198c0a8e5b0f142cc460b8c162e02308c80f0f760b1417488d91506184453f46cf858a2512323cb83182a037453140f5830a038c5c28a05026a073c32340b3816603d43f083ff105e0fc444c88a110ee182c5bf8c548cd708045d840f581ea02cc43b800100c20ffc4508193114e21dc27781d10516277231ec10902ed02ce1f880b286a7064c0308691118226f434d8bad02661864131c0dd183d07164a682850e5e307430d4165839207640eb866a8167071405988290fb60b241ff8c3104c502ce07a800101660ffc40f80a1135e174440d8751104a209c0c98459121610b4213835303b2072439640b3838a03d42e88001014216b41ff81650fa221a4423876110da21bc164819308b2242c2168c31057221cc088847b0166234c59f8bd7175207640e487cf163a162a059c1930d32194436d8a97026604bc0598c0882cb0d4c0ec81c9000202844d785ad0d9e18f40b249af8ba22acc43e87390326314a0b2c5d101420594549819308b20e84485842d084e1cb65408ba90a621cbc39689af0d261b84059861695031af448a87cf0c2a017406e8a048d9f1f5c1648c31150118f63e68855060e0b2436782b7186218f4100894310b92a4e3ec8c0f11392a361d789148cd722d446982a112e62ea454e82990cd52a260508135140a193c2c486c9119e0b541ef45ab962e186c3e785aa9503059444a43538a6e139c139c97304e60d4a0e2c001038a21c444983ff113627ce22c8b4e8c8f194c3e7869b0c8d1bf607b810900390e865618a8d18ed07161d080f587e203d441780f5102e07143f0889910ee) (ReplayFast.packedGroup 6 0x177c041887500020bac220867f0bf21fec35282870f2225ac21f80b3055e1f0406c818505fe051c34d8b290fbd020e42180010012003c43a8897114a069440a8083113e064c12285df01ea049c41682e102fe29345f288a8848b22243bd82ef05e21fec3e081d70489020e421800f105a003c43a88a50012225c07a81a5102a094427385df088217e4294800111121dec430812705c205fc52688a913da020c37b8271051e1a4c0b187c084a30024000800f05de0bc43fd80210f8106e61758842834b06944214165858205920d2c00901ea003c1758115822a05920a3c00f022b0b0441640f5801e225c07a889f08b2000400787df169e21d207ac8430012003c5518441114a21d43ef84ef0002018444b88890ef621842ef80f5102a26245c287c105e217e4294828b166e19d433b86790d9224d438084a315a215dc18c834107622c5c58d40f58012177c0078441114a21d43ef84ef017e225c17585f913261444294828b010620b4454877d07f209d42618c490b2e035615783d90f622462041c9ed0aca1bba014c10b05ee0aba007c0090002210c007802901ea0fc404183ff104e02fc28381a5090e268413c4083822a177c09385ad0592020c4e38bed17020ae41ff8a9104ee06e4088817f04a6038c09782e50ca2094445a8b7b0c5d00a61f880010012210c01487c9103e20941ff89f3104d00a60078029028e049c04183ff0b5a02fc06a8c4715220a2c26d826310d2211c43687b301c6310447988e5088e070c34d8b170ca604ba131c28b00c22c14131862b01c61952131c28b152222443b788550f7622740718c410aca29c447281c30b55051e3ff83ff101e02fc06a89ca80530bac014400f87e2003a010c28703ae3102007c02101ea177c0938115001e21c440f85ad0592303c15c887302fe259c54782e0801f008407a81150bbe179c093814705e22c8c20b80831052208440d8751104a209c007819308b21c34169801f0dca23143498a4107ce2a120a3c02101ea04541ff8146848b116407189ef054a015c348868f137a1b84463812f035a10a4235811306120d1c1a2849e828f2a442ef81270372051c12285ad04c50916414882110361d44412882708b2091213bc6070bbe098e1648c0f057205fc17082ef12d21fd20a3c28705fe239434d8653028d06e63dc87ab0f76303c490414781c6310409a812f03ae071c02e885911022c5c44941158ffe0b2461889cb07fe203a07ac5e7059e0af4637402187e20082014c0bf0bbe0af420d8b3105be181c2e185c703721c1c0d284c9098e149c13b4021824e008401480f50fa2201c438881f03a2020c3d9828b188103d616585df024e045407a82f1082e020c41387c913e6209207ac147032603d422c83a1169e1f6c3e987cd0f4a091616986e5118a1a4c11aca4102c503d63eb80f50f71051e11a80f5028d020e2d6836d010508d63ec87c50c0e10da07ac06101e9051e1ff87ba81eb2e140e8877310b2220407a41158bbe049c3ff87c710221f8c49d85ad00c213bc1b682e10f5203140bf88f3119a0afa014c0210bbe00a441487c9103e1ffc0eb84ef00c209ec5c281930f56209c17884168053094c01081270b5a00a43e8880704fe28d40418c410f6500a609382530b5a00841658029010604540c984590742051c51682350fb61f4c3e687a501c631045c282a5050a015c348868f137a1b84463812f035a11ac214809902260c241a28533094108d6030827f170a277427787bc828f1f1c40884ef00c209ea08ac12704a616b404183ff11361f642778061152209ea041c5df089e0bc449285f905be05fc6138b21057d00a612988930fae203454384ef00c209fc620827b0f72064c2e686071121008615e82eb0f92207c412841b0c0e27cc3834009810620b40048115010622b443a88890ef62184000884300520f6c0b483ed113e064c0a3881505aa1f0401087fb00ea05cc54a88228043064c11a82450e5e25cc37d8b8900420e0c213864d08c223945048c03150109160c988c50c4a2a5c09a8133050a098a11ac05700ba186c31d80210e5e1a4c0aecb8d170500864b986fb084e00820a3c1f105820b4426240298106045400480bf17e622a443a8001112e2a8c42188ad11121dec4308235102a2f9444f80290ff607b40a387c108860bb403a8173152a1554047867b09a20b6c0ba4147866206140718147026a281432786510b0e162436488cf11a62a241ef83e312e6133c30181110a522fd4260414781c60614198805700ba16ac14b848305421a24467840a80530cc4014824502ba1a4c0a3818f0eca2b7a0a3c62500522eac0a3415d8da61cbc37d88d702b9051e462862505fe04cc142861b028e2c5a122c0290662015c02e861b028e2c5c30b86150d120ef457041478f9e17440e38483053e1bb446083bb0e520572014c18501c600a409a8a05170a194c14b81d50d36086c2d5402981c606142e8805700ba186c31b85ab0052197c00281c70906051c1dd86ec846b04540418009017e2fcc45488750002225c42181f1058207bc15687c101b2043407c81850e1e24e4088812f0c9e15945e540098012210a0aec9730df62e241c184348043152429a83628013020c43a80010fbe0184444877b10c2049c00482d9102a00841ed85b307da0ae444f811103260d4c50486471871))))) (q (q (q (ReplayFast.packedGroup 6 0x23141f8878d01661e0a04cc5b501310e1e2b0838687e3063417f43eb85d61e321f3cbc9095d0f261608970878f0f1c03f878a878f005c1e283d911ce00340ff8327012205343c643bd8f06042c17989db0f3a109448285290a6e1e8c1dd85f90b9229a4047817708ea1832041c0830e250d1e38988d30e3a1a4c3cd87950f1e1cf450c87870f1a0d1c2c1898517ae10c43e78783003e01d41a18716868f1cf43c7871311a61c4438e86930f2a0a7c15081d9039217445eb85ed0c2a125c1a343bb889e28321d3c537074d0ebe0508a14874f0284272857b117d0e8e2ef85f6874313a437588ff045e16e21c7c53b071d0d0e07b834281d7082c075439f8d321a6c46988ff0d8216ea0acc5df0bba05621c6c4ed0b3a16e438988d30e3a23142e885cb153a243c45f43858a8a26ca1b6c1fb06d90de603088d086db079c1874363858230020d1c1a304810d5e2d0833109be12f218bc1d10459015e02b831706a10d4e2cf88fb12850d1e065862682cb05940ea8b8286870bb463e433d887a304a18cc2ed011600fc2ac824b04d10c262a68bfe85bb07b43a1831111710b6e21889d68463044411842d589620e342ae42d3860a0c0c4238bfd10b90b46226843d11950b3e35e85d514e905963e7816485970de421a4165854203740b242c983b22e5a15ec2e112ee05fc62e42b98f4a25443d342818572293416c427b8b06196213cc8410ef2175c3fc425f83d2097a13bc111149909c6057827f00c908c615c82bf04620b62131c2d90571094615782510555096e5f3824586e609120c7c18f051e1a82122c01917ed082643c820884372e2423083c8820f041c519420990a21dac48a41d38a6e26ca0e2c61b15be086a040c3850101070610481bc82d705d4047816a83732f640478aa6836301d437c41a58e221cc4559416983aa0a920b2cbbd0c2904560e8866080431e34282883a801313fc3884001813220b405d8099001200841fe80010ff6059408a844b0746249a0b2c09901762d14000c0990002002405d802107fa227c0c985e704a6059440a8169022a10ec26b81d30d4a038c0d2416980120fbc0b441a5933e2a6a0b4c09902ca20540008009017600841fe8253113e064c44b845910860bc43e080e315361424071819306420a1c3cb8c410d361a7c0df86530dc2268c09a846b067a0d5a0b2c0990002002405d802107fa227c0c981b902ca1f7c13f82ff0d3e1b8408a84250896135c47b83a3112e05a42d987ea822b026400480bb07fa0e7c4b64021813200843e081a5017628bc4214021813222940d28115102a210c05d85df01320004306802110d5059e2d98900822b02ec04c860d038a026444f80bb038222243bd80010a7606e40b287970fbe1a6434d869d039a13a434186790c7e0a0408a8227119206c40b341c58ff60bd453584d71086153c2f241b9837202ea0e0c28b050e1f7c4a887fa82e7177c17585f8817705cc04c8815115a02ec00081a5113e064c2e888890ef6218400483ef112e1164545890b0f8210940e087df168e1b94397873b08d62f044b941c186421df428487430382078454a8be10ebd0706190891312820f642458a9482e7002405d83210132210c0e087fb02e61f0408580b305d225ac1e286ff07b105ce04c81a5113e00241f7889708b222b400081930862238c25a86da817702644528099000221843bd8889115a091440a81c50ff6069444f81930ba2002409383ef112e1164545890b0f82210c212807505da05cc54a80bb063a023c387817502ee007c0a581a7014e01a460b861b007e1cbc3e781bf16e109460f482d6848b02644168099034a227c456800907de225c54587c1021609143fd82f316a231ac05dc099034a227c4568a8b0f82116400081930ba2049c48584250176210a122c099034a227c456800907de225c54587c10ba2000434587df03de210a0d2c3fd001105ce04c81731085051e1c585f6822b2a5c495825a81eb1fe403a8aa70df102e63d782ed0fd1026620180088107234c32c405d801e1ea417687e2801f0ba417387a68013210c007800900ba020c1f6882d078216cc48085df05be149c42640839086003c041889f013201e440a800100120bc43e080e3030a0bbc3fd85df00ba0f040508875105a16cc23b8901115211e43cb8287068502660078079102a000400482f10f820bbc3fd8021114901e60078079022a003c03c80830002017400481270132210c1e085df12da135c11285b305ae24144b582a88133003c43a80010fbe018403c8083113e064c00488a509de09ec3fd88430bbe22f2041c3ed00b901e60dc800880bb210c00788970012179c2ef80f5113e01744b6842509ae074c000819308b211a43728663118a291417087fb028a058417f80e304fe205408a87de80bb003c07a889f0002064c551808310ea225c05f88890ef6218400482eb05de0bc440a87fb0f82038c4168a9b17e622a422c805d0662038c0c98099054a07540e385aa80bb064c02e8285075e01e40c580b90dbd026622c86890d221b2439886e107be02642c0898681eb003c0048083034a110433f87fb01ea205444b887511121dec4308001171e051c3e041a5801e03d440a800100120bc43e082ef0ff6225c43a88890ef621840a3c0e3030a0a1c62082ff11ca071c34f85ab00ba18d207ac00f0012) (q (ReplayFast.packedGroup 6 0xb0427388a3043a22aa0c4c8a309da16e438988d307fa06243df844307b20cb401c838903c622ac4a687f905e610e20f1c2f70bf611d40bb418987fa06244558841088205cc1ec87b1065901c63cf84650802227201ec0991152119444e81ef01b2043408581050df21efc3cf8185007a0b040ef820b07fa1e7c03884cf0faa270201ec099115207bc082879f02161efc0c2810d0df2167414d87dd03c6086c245803d0d3623fc2dc84cf128228aa01ec18518e221043fc82e70d7e091c01e82de843706142ce88a3031213b445585b90e3a231463888410ff224ec11041e38b3a078c3b887f9114631c427688da83df119444e81ef08021e7a0f7c0991152119444e81ef1156127c38e88c50cfa086c3df82f707d60abc03f87f9037e1f7413f8c2f07fa21ca274c52915e5127e04c898d1151086e0c2884105d60abc03f81e30fba31c43fc41ef813222a4442885d0eee263438e8713118a234c42081ef0f7e289454e89730706086c3fc81e3142107be04c88a907d602cc0f787f90ee21f741c288a288cb0264454845f0b3a090427488ab05c61efc42080b303de1f74232845f0686127c3fc44e9813222a42ce845f09d209043cf81930fba026440588a889d30b04274810d01f21be40ef843f108113a616084e791aa2102232c1e30ff20e143b888a2870b13b41c2884887d70bcc15781e383ea078c37c4269811618f211ec7110b7d0876272884e807b178c2f08882806717e4019840510e500ce29484f1075a0fe43fc854f0aae00cc08180f30df2294c420403388ca13a445184e701420cfc00889a50bba0c4c01c8033007a17e420084070a52156c44e88a90a1a0eb42db83eb0e2609f449a8269172a1f7411b823d058e0872274caa106562694008446588ca2a8444785dd1572100444e83ad176e0faa232c0a1067e1de4451832d09ce26941ec8401080e16541e2830f113a22a42fc8035075a16dc29487190c7e2edc2bb43eb814217742fc84070a5222a427883eb0b6d0b2e2dc87190c7e1c4c469853f16ea22fc2f885770baa119416544e38cfa2df21c2c8d3126a07341c241898312228c2768c328313138c4518189153a2ea4442885d0eee13a4219891489d32ea4442885d0eee243c2f844e3914613b414587f11291059605085bb0e3a1a4c442885d0eee1fe40b28adf1631136e442885d0eee135e0c280e30142263457386a10e3a0a5c3498625054a009409a42318142221442e877704621efc0c2898d144a1a8438984330856234c605423190562104221815b08be16d409380a10536221442e898d144a1c4438986c911a625cc294838309ae06fc5e28b750ff210d45238411082a104c1f6888b112a2984258823107c1135e4c6871d0d262104050888510ba1ddc5c182a50c362b7c06c80a70d422c24142827889a30284071818502c604d405786a0898f0b245c144c58a6e2fe2260c0a1048112f6085807e832322ec2f8405b8322016c23680b70459106e27980a10396106a25ac0dd18cd128619888d6883714fc14f8583117d105e0a7816a86472dd454e8a01122a302c5d2431d86460c7444343ff89ca2e9a1fcc2870b7e0fae4978576878f081c18d86ab0ce50cde2d2891681db178407642818d521b1213bc5e10b31095e03a878682b323fc52441078b5e23aa041c78b02b20004083879b0b3a020c281821107de131c3cc855f180e116438886c90e622c4c2c0827707c1020e3c2800101061e24083833f0f3612cc2ce87950f1e1cf44c687110e3a1b2446286930d5a186c02c864914c62d9c0ba83ef0f3105d622c83e482b3000404181070f3616742da832f066e1e6460384590e221b241f281110f1616c4140408382b2020c1f587a28107041c000859d0105056608380010b3a05643d180838ba216ec38988d3010617b43ce8529090e13ec4be41598f3600044c6871b0dc21e340ac8425089e0fec3c1848d031a11a422c87990b5e2daa0acc0010b6a25b40a4c5df0f19041e00085b507f21e2420d81070f46052417a896d14d2155c6324149820e1e8c20d83f90f1200043c9879b0b6a1e1c12b814909420ffc3ce84eb131a105c3898783126a042c50983c7062600e4251817502ee14a40bc81590bf10ffe4b68b6315421774153888b07fd128617b84a08293041c3d183f90f121e4c3cd81490943105c3c1410787f21e24000859d0ba210dc0838787093f0004223c59d088b16ec1dec71311a62f12083c79b08621e0c08582f31896041c38b83bd13b6254c45f441b8f36109420d8437944a000220dc4250f261e8c2278783031a24c40004417831a00044ec84450f090fe600083f90f06105c212844f144a1e8a20bc0010b6a26343c683f90f061c4c469859d082e0d1c3ce8bc50f0e0d0c03a871716ba0cac5094417800216d43c683f90f0623bc3d143f980021e6c3c7873d0f2a26343c6871b0dc21c7433186930f2616742da818d159e0b8c35084290f46039c212839d0f0e095c142893e873b177c1ce43e9934e15da12bc7a307f20cfc20b878903ae1e743c685df0f16095c3cf8bf308ee29341f480be84af02643d0859d0b761c6431f84df04ad105e3d183f9037e100c21f878c88070b043c54257875a2dbc2b282570ae90ffe46e83fb12f225b42a88a6887f710ec62143f981321e840df878503961e244c5827f0e3a) (ReplayFast.packedGroup 6 0x1144cd44b381c62cea0b3c0810e2e05861fb89088103000402b898c80272ea425a8a19130a17bc2f8829f002617540e48c2480af002c25980570e361b8438e830f06220d9c1b78371010205843af838b032623dc38189ff02ce1c320b0c00b0cc60d9c1b7837101b2042c379818502c227fc0a28bba8103002c02b86630c4a23141b386bb0d2a0dbc1b884250ebe036408586f3030a0bfc097813513fe04440578bbb0e1a317431981450dc618b40af8c7100aa0202259c71f001612cc382871311a61c7446286bb0d2a0c0451284250ebe042c19186f28967002c2e8871311a61c743498311061625cc2948a25084a1d7c06c82a5037e12bc4fe86e684b70bac1d1405790661c1435d86950602135c00583670bce1a8c050830f06221aec34a830106e21bcc49b82f10bf216ec29487110e361c6446786b30c7e12cc00e83ed07fa1c0c36884f10e1a096c480855306f21b5c2b28057050615ca12dc00b06ce0dbc1b886e70ab627b41bc825a896702842dd871d0c4a1a4c2f384b30d761a5418080248967002c1b880d901c624dc3af440b8aca1f545e540578662233c2b2845b08160e1c5e584bf0906044c102866f0d4e184c1d4805687ef16740004071896601c20ddc4b3037500ce1fb80328107020c0194107820e00ca169c4b305a513465268032899b2ab401944c98eb600ca261cc31006513065f98032893f2564019437d86fa00ca249cb9b006509b6136803287970f2c019448f989a00ca246c8fd006511de23b803284eb09d4019448795f200ca028c05100651196285803288731da40194339867200ca186c30d006510de4af803288371d5c019431f863e00ca204c9a30065085e10b8032841b08340194215842a00ca1dfc48f006508461088032877716bc019438989fa00ca1bcc5b100650dce27d80328677133401942db899200ca13cc4c3006508d6259849283631234019409d890e00ca04dc4b30a19025e259833a809f12cc287404d89ca15d2020c5c1005e126a00ac19311ed004e0728b2680171d4c027804d057e1d4c04d8097013a288c0d885b30eda16b43be8235149616c4019859b0b1a164402082c10e8e13842df871b0d66002c221810b07fa0f643b1831306f1002e27085bf0e3a231400a800b002623cc3794041802a004c005877d0eba1d9c020874f04f2135c3794279931a1c4c469871108be056c13c878112e628941c182db07fa1d8a16dc8cf0d921d743b384df0662235c1c3843484f3027400a82f111e20b7c6148c2714f60dca11ac4010e7d06c62cd81b104821cfa0d8c7530b661db42d6877d002a002c009801d0136025c04e8a230b6200cc2cd81930362263438d86e111ee10941ce8b190e9506c622c861d0f01059626c8408819b2c3c45b841a807b2b3c32e80cd148500ce019889d0802210401e83bf0f7e05944558033113a110417885df08a22a846148882807b0594455803d013222a445788a3077e1efc24f8713126a1c74349881301a21fe40d88840846302842dd871d0d2618942684165807a204c3cf8033113a127c38e87130d26234c11a80d901c61efc22182311146196450c85cf0ff2210413c81a102c908d601e849f0e26234c409871d0d260a842c18659114608c62f38099115200f44098033113a22ac118879e83df038c2988543014212d415082a5052e076424c88c30b7210ac61d8712836300cc44e8441081a155c2a7888305de179c0d8841681eb02842dd40d191be075c29d8a5a8067034401983bb0f7d00ce07a88ab089e00ca07ac033084a10da019c03300010346068879e806700cc0f780f51155088617c88f0806700f44098033115e228c5d0803d102600cc45181c903b2028445785b70e3218fc38e8693110a21743bb899901a2185c3cf41ef807a204c0508033115e16dc38988d31686228a07ac0f50f7e00cc45185b508be14a429d81ef0ff103d601e8813014200cc45788a30b6e1c7434988c5110a21743bb8234806710e4455803d10260284019832b06420c9c4398a31044216e4129871b0dc2210416d87bf05da30a407a42db831a0b6a0b2c2ed071100ce01e881308be16d401980a107b2165c0b282411425059601e8813080a1e7c0c9816510161f7428481ed128110e6110867f1081088601e88130142117c3fc810f04410fae0f0893c80672104068879f00661fe401e8813013222a4087c0a103262c62068c45f007a1304409403387d6034401e81b1021e1efc06c8813087222a423288ab05de177c0194465807a204c218868c887306c401e83eb01a2101c08743eb83621efc08183bf8f3e0eee000803d09b6204a068c1b10f7e034445582e30001034606886b48363042407b81b0871301d40b8826915790dae4b78170857b02841df402585420a5c15280a1032604d401286a0844309043cf409186d20cf40a78037012100f601e882a84370b2c63841ef8c1a0eea0f1c5d5084e17aa0c4c53f132d04fe08682b080e31cd42ef8bbb05be0af409f836a807b0264454803d00e203e40c483c903c6263445587dd01f21c7438988c511a6210438487f918e21bec0c284250f7e2c241748b2283c701c401e80f903120f243ee80991152119444e89d10ff20ff413f8873145616fc38e867d185e21040df82eb055d062601e83c501f20264454800d0b3a119444e81890fba))) (q (q (ReplayFast.packedGroup 6 0x1a4c01280e502b9014e02580a1048216d43d1878d0bbe014c233878280a70284120801d0f1e1cf43ca85bb0f1a1c6c370871d0cc61a4c46287110e62012c3d180830b6a06342148acf07e2039c212842f073a1e1c14289150c362abc2b3848114862c4c0ea82bc80970284120804b00a602e43c380a10b76289438e8713068e109446288d30f3a1e344b982ed00ea0d0c2948b5d09ea2c240bc81f909b609f442d40b98f2a1cf43c7801d01420a1c2dd8a250d421c4c213842d032a234c5c4891480a7007405082410b761c4c46987110d92064c350827d0096014c1838973106214a40878303060a1c6c359815b0fd202e403a8343148e30a402b801101161b1c1c889c50f9a0fbc1d281f911660d244234053803a064c05085bb0e361b8455d871d0c4a2b0c38988d30d4228945d98972809703d40508241003a1c7438988c511a628e43d788d312e600743c18a25084e1ed454b874110bd00a60868bd0803b20f404c80530fb2227c0ac802900a6315c3ec804b07ee04f4524879b0e26234c47987bb05da00740bcc2ff0df6060c2128268825b0a4c14880a4823f05ec0bc894680f705341b5405380a6047c2da807a823f227c029879b025a02842cf85a1101e2244413811f099904b628280538096049c029812d03d620f400ec04b00ea0d0c00e412d825a226c02980290132227c025887d10aa1dbc0c4833f0026203c179825f104d004e272853701420ebc1d388bf0e3a1c4c0ec81c90afe1a4c49a88d3093612d4009837f12a9062604c889f025a226c2728053005221f43b7886f0b7e1c743898693126a234c12a880f074e12d45ba89fd039215fc2ea8bd5098904b60298099009607b4096804b03da0c8428484ad0612165c24582d10dfa0f62096c127009620f403a82ed06861bf400e808b065604b41688a12825b092c2a6826e80a7026444f8189101e014c1c9802915221eec0c4880f01c61dbc42a887d0e3a1c4c46288d31876251417f4053904e062440787bb0132227c025887d10aa1dbc108836d00a607b4118889a80a708443dd8189101e038c0508a910132227c088812d00a607bc11b827d0d4107be26789c0825b1eec0c4880f01c600a45488099113e21f442a876f11d204b42c18651116a234c2f6852903de00cc44d4189904e012c16086af107902362e888be8097149c4078099113e062402581f1113613942a2802880971f640148527101e026444f85350f3606240df87f50506188c43784f300960b1429f83851136023419083c507b2109461985f084370ddc18d828107690626293880f0132227c413818909e6136426487d883131fd40c4815b0132227c29a85430f3506263dd852704aa203a025c527101e005c10d886f03121f64025851104aa1eea288c099113e13c43fa85350f36056c2a141898132227c27880290fea262c389871911a618fc0c483b1075214443dd8a9d16ea2bc2288c7f50a4e203c04c889f0a6a1e6c1418623037e0956059883c8437149c40780170052026444f87f504360234025889b070a1f6210dc099113e144412a87d90b3a1fd404c889f005221f442a8a1d0e3a231414184f30435095612a85590a12226a12ac55904aa226a2acc0290132227c27285458fea14fc23f45118a8a226c0ad85108aaf08540de45118132227c27285350a221e6a2a2c7f50052026444f853f04aa133c23f45358132227c2ce82408a4f000401487f5088b028422244bd89160c421c9c0a1123d0e2e190891307b1051e04e85988053000441e8147101e228401487f50b6a12f417a8a44805300a441e415982b21a6a014c029113616d44508147101e177c175896d07260e2a287c597095d04061618c78805300a43ec84ed0b6a22842ce813d0b721e6c38e88c5107a28bc5488c708053051c40788a100522bd40a3880f059a24cc4948101172512f61c5839c8053051c40788a10052313c3fa40298052226c272879b0a8622840a3880f05ee12f441340298f3616d40a3880f114207c4287852707160fbc43784f10a6a1fd40148543952227c229ac2f516a5149e3cd8147101e07c445085db11ba152c01984d90a4d143e0a3880f03e216d42878509081d149e29383d70792209a293c8a1028e203c2fc82f505ee14463fa8ae30f75143e2da850f1282103a287c8a1028e203c2c785930b2e122424584ef07160f64190840e8203051c4078101140514361df850b86f21662283c0d91349051e04c88a1028e227c3ec8c5709e6028450e871d118a1a4c33e85070fea20f42ef82ef148a0e2c4b64507839631c447082a5045a0a5c14c80ad0046218a281c2f111e1051e04c88a1028e1eec517883c828f20f444f860d0bbe056c0508507028e1fd414385bb0e3a231428145078bbe02842f285f30fea0e2c283869b11fe28542dc889b09e2267c4374507850e056c05085028a0b09043cd450385fe0904548879a828f153c17781468a03233c2b284d906622da420544ff858e130a27ec8c505fe072c27144fb81ee311227cc6c9119e2bea0e0c24d03810db61bc82be8017002c1b6431d80160c7216ec00b05b913d6005875e89df002c62444e780162f3a0aac00b02a90c2e005830a8623002c188436f80160dba1b8c00b06e10c3e005830e86cf002c1b344db8016175a052c00b0149064621881910b750e461948390808b) (ReplayFast.packedGroup 6 0xc3a12bc78d0f06095c5ae41758e221b240ba4443813a12aa220cab50bed10d607c810d06cd04fe53b89050de607d409f427384e614c445a893511a60a7c5cc8b5b006d10be27280d0828313ac0a044218a12250220fc5170a2a002202bc71b0dc21c4c46985ef0ba6015a207ca4f0cfe100655a81ee805f07c4190809d095900b6017802d05490e8621382b0868b028427282c9073a0694168c28f1291002626f82d10662002210dc5b90e3a23141f641a1834202920e6c4590669009e27280270b7102c627286b9004f0e8438e87130e0219f449a853b039a0a0c11684a30aee02c4013834504350d960c2880a808714dc02187290bd615e42bf8a150dd20d92167c379059d0ffe05082c9092e0a6431380cb054104f61bc813c8417082c52e438d97520e321fec3210312269400c43f586361aa40f443ed85fe14fc38988d3187a0c8c16542cf82362c7a01bc037059d004e01b801287bf00dc27e43bb806e135a1dcc03709c500f601b803c859700dc1654025806e00921dbc03710a50ed601b8684864700dc191438d806e0e32138c03704e10e9601b88c2873b00dc56f4163806e058a1cdc03708c10e6601b8aae872f00dc3254395806e23b21c9c0370cb90e1601b8a3a86ef00dc60b436b806e2f5a1aec03717a90d6e01b8c0a86b300dc53a4353806e185a1a7c03716390d1e01b8b1681c300dc07042b1806e245214ac037086908f601b86a6841300dc3194095806e02520fec0370c6107a601b86bc834b00dc30d417b806e217a032c03700c90576260821113aa02fa09ec211091902ee27887d0814f0a0c311403b8bba176c2c9888b0176000409e844b0bb61774445803b0b2a0f6405381e701f20d9a053c13d0896029c26785db0bba222c2ca83d90b7e1c7434980d9037e0a942ef8800827b176c2ee888b0076006400d8166807717742ed85950076004407ec44b07b1029e2ed85dd1116164c05384a8817712bc05cc551016f006400d801102cd029e2ee85df1669024e00d81fc8097107c2108598806f012c2ce8037111a0e641cd89e117a5020e1b9809d12f9012e05d8037806e0a440414037800202dc02580b91012024c09e871b0dc22aec0538183031a1e543da82cd05ee03f446c817712660ac401b86ba827b012c04185bf09be0fbc434409380960d741ad83590126109457686dd11fe112c21d85bf1246057426784df15d212240c48868816f1f4c000804b0b3e04f405b8399073616fc38887310c0904f626e804a816f0264444804b0afe15e405b408390f2000402584d9047a169c1cc8397010501e61458622809704f4434804b101201e4175883680f304f44348079000213ac2ce81a50e6e05ea0d2c079027a21a400084eb0b3a06940258809055e16e438886c90e622acc2c08837027a21a4000859d009620241ae835b06b2024c1cc839707be08241dd83c1092613ba0d2c00100f204f443484eb0b3a06fc025880907320e6c1ca81a50fa607a43f7853b120e0a542b841a589d616741cd8395034901e61ae809306b20d6c574813d10d2012c40483f700f213c41a38ac1125a1c021a3c28b050e1f4c24f87ee827b000420283ef038a1e5443c85a102790d0e0f785f6866b168c4c840f58b461402048c5a701e9021e21e8090808f011c04343298a760ffa18fc253175d0b462d389c8858b13541a941758b4a05d215ec43d1601069e22f81a68527117c207419b88be117200ec19b003906760ce801c85230fb400e428188ea0072137c47300390956238801c8483110c00e41a18342007211bc449003908c6237801c83f3100400e41ef888200720e2c3fd003906962dc87190c7e0a2c02641898a9625f20bdc3990736173c30241798aa20c7a0aec01b0032004435d413d814e188436e404b81322224278804b003a04f43e980b9014216e438c863f15d62b0429482870fde05644408537111a1104206883682b307b4019413d8132222427b80a1072a0e5c09e87950132222405085bd0e221cc43648399072e0284559858107be0fcc43c413d89ee01841a786390b79020e36488cf07be161404140b981720002025c45f009503d61fa8a29139102e605c857f0142069448f40b98142136405bc083119e1c4448f40a783262aea041c397073612e2034c0a10b761c74213842d03261c6c3708abb0c4a2b0c38988d318161a8202bc46d08d202dc22a404b80960002029c5db16c1012e02b801d00a6064c05085bb0e361b8455d871d0c4a1a4c38886c90d4212d402587af060e12cc07183db026a02bc60f404b803a028402985bb0e3a012c0c9862515861c6c3708abb00ae020c2da84d70f5a01a43d38a55073a291405140698142064c2dd871d118a1c6c3708abb0c4a2b0c03440838f86219426b4057803a014c0c980a10b761c6c3708abb0e3a189456188c5009602e4432805700d3020c0e24057809602e4050824100a6007405085bb0e3a064c42287fd05da0d0c03a80570212022c19e871b0dc22aec3128ac30e221b2439580e70212022c176801d0b6a1134194826907b2284c4b181a707720f0419f80a7076e01a444c8391007e11642948555037e0f7c45385c10669039e08485950d46113419483d881730074029810f089e16d405c82f9185502e62da8a2f0fcd020e05081930d420a142dd871b0dc22aec38e86251586)) (q (ReplayFast.packedGroup 6 0x247c38e86930f0e1fa43a481bf031e2e0c0d2406d81420f841f2858906620a843f680e30a120e2c1908a5505a9003600682df05ca318c0aa814d1722299407e82fa80cf0424033405d896a011c14b8b8a802b005410087c5007e13fc000800f0142136448f8711119e159405484bf07ba101404d40158f8a00543fb84ff007e0b1c000800f0142017426785090b721fb4205871080bb00543fb87c5058e1f9c5d1858f1342017415a811d0236029436b81e1038101763e282c7002a1fdc3f38ba30b1e268400780a100da068c4b086010dad00563e284ff0f8a00543f6806f058e000400780a10e92134c2dc87110e3a1c4c38c88cf0d2624d431f866b1762159401581bf039208cc13e8949009a02d45f881a480570a7c5cc86b1052e0a6401681b2802b003c05080010f8a00fc27585bd0e2624d43f4802b0b0e0a5c14c8bfb002a011c162402b801e028400087c5007e13ac2de871d0d261c4436487e905420a7c01581c9002a0b141988137008d005627f87c480271fa43a48012801f1f8c00a87fd00ba1f9c00087c501fe263438988d30e3a23143f487490646003a02ec1390fda04843c380150ffa1f9c3f18001131a1c7403084f70e26234c49a867d0c4a1c44364859d0fd21d2402e838d0f4e02cc0df8229185e080414482fd034a28941bb8ba9139e04cc088864915960a54064836d0942045a02ec7e30fee05443d3805d0286042c05980870bc22c242268a6482871f8c3d3805d01662c8c0ba4121802a1ff43f182c3020a263c3f989b70fce003c08fca8b03f1005600a85df0fcd005609c87ed0fc6000400a811f0f8a04843c38143031706fc03c414383161e1a08fc3c50b220b0427382ad138e13ba00ac7e302721fb4000811f0b1e0de42d984df0fe60cc409087870b7e1c4438d88cf0d661b843f3893b01fe1f14030834d062627b43fb8143084a00540f74143800216d41ec80f9009e05d4256411f8fc6047c0908786823f1f8c2cc800102721fb40a184df0b7e1c74312819f023e122c3f587e7127606740ba8b2f0f22112c532419f81b2042c27787a7036e06144e787e70f8a0b0421f411f8fc6067c0db811f055d067e0dd82350fce24ec528414380020fdc286814709de0f2c3fb83d909d628fc1898713126a19143f341398fc6101409c81430f8a1e1c0e28ad3000106762ef893b09de0aba0c5c7c502a21e9c55f88e682a306140a8417583ce2c2a0a8c80b0001050e08f80fe8277122c210413980021f8c3fe813b01fe1f9c09c805c82330de408c40ff858224cc07f807e82771f1400084050f0e292438e88c51696071209cc2e30389048616189e9023f0bac3f34119836209da07fc905021a1b5a07dc0f702120d9a079c54b107103be55f87c281d702fc19d409b807e1174079406b83f201ac202803f07b602fc28d84c080d700fc04c88150136047408882c7102201ac052806d01de03ac1bc8211047609b450b832f02e903be01f8459013220542d0809b022203ba035c03f08b2204404c88150b42026c08e811b022201ac077c4cf0b6e1c44364873107c21604589856509fd01ae01f83db058e03bc037806b017e201c38281cd04e903be10782c7047208ec0df827d025a1f8c1c784fe81d7204404c8815007e168404d84d30b6e1c4438c88cf0c7e10144038943040203ac4c187e281d7047408d82c700da297c075870481370b1c49c82b5041e026c0c6803f090e10142038807102a137c07786dd007e22c4243874d1006116436181ad0316159c158409b858e1ea404d80fb1666029438283c5024103be2d3892c807f273401f409b8f5203bc0cf403f858e00041fb81190f7200fc4498405017e21b426084d90b721c6431f883b17be047c08e809b0e06078424581c1014a01b41f581f904fa0eb44b2409b80020fdc20284d90b721c6431f80ff0b6a0b1c035832b03e6019c052820f17da15942c7809a807f04643dc80ff0002050c406883b023e2f7c09c813b06521fcc17680750e06022c0f5826907a600fa0a1c1190f720fdc00081510432224c44c85d1135104661638143101a041415681190236047c41d4151820a0f220a1c0010b6a050c4498405017e130426c81f905c6277c41d8899081e2ee20a1c00110a21dac0fc898d0e3a23143498a4102c5047e0fc8143023e1ee20a1c2c70a322f7c07d89390e05047e1638001131a1c7446283f105c6226449c8461023e18040a1806b02cd047e16383f703461c5408f82ef1771040e1ab89430906183a079c59f020603cc08d891d058e20d430081a302a21c52081c4d90b3e16d4163856507e621b41bd86d100d6040c1b188070d721c4438c863f066e068c0ce82b70b1e026c0f981eb10e2259c3f6409b846608e413e809b0ae60cac4fa419d8402083c22f819c866f050c08881f908b20cda039c6b90e3218fc38887310aca167c039437b87e621b42b288470ec213642cf86b90e221c64398863f106a215c3f68073850e15d44a4857306f602d4297839900e5118607981030e05117e22c80a888bb0cc426f859f09f231b21f3c3e709e911562b48050889306c428e810700a10cb617c81ef0bba26941a1832d050209a2139c50705490506050814109d610b42dc88bf0e221c7438985310d26234c13983ff06b10e2e284838a87cf07cc19583e6833b0674052430f878a) (ReplayFast.packedGroup 6 0xf6000898d0e3a1a4c1fb873d0f1e2c643c685030f0600f41c981c7148502e6000898d0e3218fc01c879d0a52152c2a98551000a02dc14383c3038a1e4c3c584f10ae6159423b40a583de00e43ce80010b6a0fdc39e878f0522071406780bf0f2613c42db8711119e029422d83310f1a0e1c2078173000a14a40dd83f8814b00e43ce80010b6a1e2c04e84c10a16002c1e1854b017100e600083f709ca16dc38e87130d2624d401c80a501a21e22052c78d0a760fdc00084e50b6e1c4c49a81ef004e1e140528403087d02960df81df180a128c5bb83c516f100e600281dd0f1a00140a1854f03de2e7405b8529068606dc01c81c50f2500e619f8411000a0fdc00084e50b6e1c6431f873d0f1e08c41408255057a1c9c3c18153038211f401c81bb0aed00e61e1849504fa0a2c0b18785134a054401c81eb17b61dd405241bb875206ea0e0c2bd0f06104400283f7000213942db87190c7e1c4c49a873d0f1e126c1898315134a058c5528577037708f41d8820882c70fdc00084e50b6e1c74349873d0f1e0a2c147878508722ddc0b18788836f00041fb84d30b6e1c4446781c5019e27b43c941b38ba227ec00041a38002136423f86b90a7a14b4388871d0e261cc446288d306462aac37d84130529068655c800482770f041e2830f017e0c3409d419f88fe2524389853d0a5a065446983a10df506764c6800082eb00041fb815b02ea077400241758b761c74462815d850e1e5c1f8878282a307140f78be2828707bc2fc41398132263440a40e18aca0ecc1d588cf0e620ed426e8565075a0ecc1d5845901c2120453e4137821203dc373412980ea090413486e701ee06e2090c1e5000904761df8310823307b400241178a7e15ca08ac4f1022a24bc513411589e216f2089c81109d6201a07fc71b0dc21c4c46987110e62109c2b581e281fb10b457740f382ba084423240f196661ea2074c5e50009037e2cf84eb01a70a1c4a4407185d601c2067c2910f31032e2998547047902ce41787c901e21e2a057c45714e502b60ca8208809f00ec11b881c808b00740d0400b8b2e16441e083c50786002c25584af11160c841958371017e013c10a804514b902a606c86d4813f16542ed85dd063a0f6204dc995162502561d583c6810f0d241a683a9025202161a783e280d301a41ec406f8bbe00ec41f406987820a4a031c5d5084e187a028c50f0019001600287e4808f136458140458a4a0cea016c00b055d00562e985d503d1004e27b8ac6801f00ec0a3400d81420f6406c89e2800b000400780a1001a287438e867d0d26231414584f30fd21d24002822d15b2073c009861906a5004e3c38013080a1fb2009c00f001a00040508a1d0e3a19f414584f3000a08b40e781bf118a08ac56c8b5f0e3218fc38d86b300261fdc10f85b50fd21d2419f80150c26185433782090726081c0ca80b507d2013c2ba8529096e12c4189834a802b1e1c00780010142003450e871d118a0a2c33e84f3000a08ac56c8b5f0e3218fc349874905320a8406f8015032a07e200ac3b7010a0e12002c00f000202840068a1d0e3a23145af87190c7e1a4c388828b09e6004c3f48749015a0e540d281fd012a18a43218a630cca008c09581970f9e03a4031800501962d5c51385150aca17f4242862680270034000800f01421fa43a481d109da16e438e8713118a1a4c33e893505160c5c08a8b5f053e00b405687cf03490036000800f01421d2400a8787001a1fdc00987ed09d628fc38e87130d2624d446980450ffa2ea425a8659074e14dc2bf85d503920d7424d4045802a1e1c00780a1001a1fdc00080130fda28fc38c863f0e2624d438888cf09d61f9c3e285b50bbe011417885030b9a14a455a8993008e11ec2b289eb09360d042b8404786f20844224855b052201442cb83bf0f6203dc08486d68027003c00987fd002a1f9c3c3800d0fee000402285df0a061d243f4852909ca02842dd8713126a1c7434984b5068a1ac2022c001014216ec38e86250d261fa43d380e3030a2b3c57382a5025e04d4350829703b20114057834680270cfc00687f7002a1e1c0008013001d003600a87870fce003c00087e90e9200342ca83c307761e9c02380f30a05011e000898d0e26234c38e86930f8a02843f487490ffa17444b9818f0a5214f40d2804717060e240df8442801b000400a87870fce003c3f48749001a04641dd87a700ba1ff42e881650a7a011a02ec5e10a96140a006c001002a1e1c3f387c5001e1fa43a4800d0b2616342e7803b0bc603b43fe8a6506ea011c1c4821109a210dc25687b1019e0c32023c0a1123e0594388871d0e2614b439888c511a60c8c55586fb082601a414a400d800200543c387c5001e02843f4874908ee136448f85650e221c74467862500de003402e84210b321fb42d987f3179600241988113090612fc10280470ce20e745d5405d8002028448f871d0d261c44467856509b21fa423c848b09761b5c00f805c80db04940bf809f140d00360378001001e02843e2801508ee247c38e86930e221b242b287870fce0a6c00b80870b32003423c8b21057e044409180d3019e1fcc170800900da1fb422c81c4810f000400780a1123e1c442b280150f0e1f9c3e287e90e92163c2d984210fe61fb45e583bb022213ec3d3406f8002003c050801508ee)))) (q (q (ReplayFast.packedGroup 6 0x2343e18265005e139405182a301b21004060c27509d20f62051c587091e127449b852904e9023602f87bd00521ea404c87c1001a0e9a02fc0290f5202643e0898d0e3a1a4c00687ad04c2005c38988d3013a02543e1829f054a160c4c280d90bda109458485290b320bcc187400d801a017c04c87c1131a1c4c46987ad12e61f0c04a84e50f79017e26781bf0a52126422187bc805f077c07482530745003601787a500521ea402f87bd03b21e94130808d0f5a1f0c13285df03be02643e0898d0e2624d405087af0e82123c48080a308f209d417a85290de2126c18989a5001a1f3c3d5821101821e0c068c18f034903061638af6811b026410e87c080bf02643e080290f5202840ac826f0a5202343e1402f837e00a43d4821f09960a2c20487b301321f044c6871d0cfa23143d78741005e049c03082d9177e017c06e8b5f182a0e7202fc20101321f0439981110f560de415d402f837e00a43d4821f09960a2c20487b3013a073c0e18017005e1eb402f809581320bb202fc0990f8200a43d4898d0e26234c38e867d0d261ebc3a087c316ea0a8453189d30b060a6433383590c26065c337805f15ad00be10f84cb039e070c04c87c1131a1c6431f871d118a1ebc3a08641018e1bcc179852905162d7c51383e8802f02643e080290f52263438e867d0d2623143d7874103520efc00b87a50f5a13cc145802f004607ac0de82150f55008e0e58a0f11c231c4011822c805f005c3d2828b01321f0427981a900521ea44c6871d0cfa1a4c46287af0e8206fc116802f141e2384638802380460a640958640805f06fc04c87c1002e1e9427987ad02421ef401785df04ca14343d5402f81321f044c6871311a624d40e987c2802f02643e0820d077e005c4c6871311a61eb41708bc50f861eac1b685df06f226c4083824d049e1152014c28d00521eb401787c305d6177c08e810d055e03043d2809503ca0c3c04e850b0f55025614380990f8213cc4c6871d0cfa06fc11387190c7e1c4c49a801f03f61ef429d822f01a2009c4c18ad1012a128a08ec0290f5a00bc3e182eb023a0abc0da857c84c30de43d5402f850e02643e0898d0e3a23143d78741065e1e9401783ec823b1f0c3d685df077e1eac1e7850a80530a3401487a501830b043d5404385f20b84086402981321f04146898d0e3218fc38989350e3a19f43a0821f09e60a2c3d681dd0052047410c82d5037e1bcc11680c70182092c02187bc81831eb404c828d043e047410c81dd0f86030413081ed04e9010e27985370aee2b4436580431596287a08ec029054e041407c810d05ae04740f58556851b0a34196813e851b0a3419b87a4821b041407c810d01022dda19bc7ad01321f044c687af0e820cdc4f4890505560aa43c1810d010206d4197857d0f850cde04c87c1131a1ebc3a082eb0f860cbe38e88c504fe13cc1f6432d83ba1eb2146c4c30f5500be04c87c1099e139427887bd005e1eca0cac195076d02be0e182971359013639884d30b3e159407080af009a25ec146852b0a720ac2192c0f904910c6645a84b506310c7e11481bb063b30a40084319916a234c263801586d6306c00a431780aa0d1a008c01b00210c5605281e1095d0c461e183d100690c3608681c1055d0c262ca81dd0052091c18740118032004417fc0810e2d094e0fa80a2825330a40dc400582520012036c25300d90bee5338004809f013c00242f9986a001217acb9d000904fe09f800485e7306400242ef865a00120dcc1b900090bb62078004805300a4002422184420012096c12d000901ee03d80048127094c049415982b20012173ca7700090b8621c800484d309a400242dd882e001201ac035000905ee0bd800485ab256c002425184a20012162c31900090af65ed8004856f25bc002425f84be001215ac2dd00090ab6184800482d705ac00242938d8e0012140c25315c909de33f800484eb1034002426f893e0012136cc51000909ae5f3800484cb0c7c002425792a2001212ac87b000901d603a800484971c24002424993b60012123ca53000900c6018800484871afc002423b84a62c8211cc6af000908de5928004846b2c540024233948a0012114ca4700090226044800484332844002420f92fe0012103c95d0009081626d800483ff090c00241fd849600120fbc2530ab907d62a7800483e7153400241ed84ca0012045c08b000907ae123800483d30be400241e584a607fa047c08f0009078e2aa800483c3154c00241df85de00120eec2e7000907360f58004838307d400241bb85da00120dbc2f3000905f6135800482f7124412441758e3a1c4c34989350055058e2ce817c82a731ec3dc415185d6096c61f85f50832309c5f7414985ea0012068c53b132d033e14380b989ca2522052c1f7000900f60fd8373064900e63c6803d0f4600e400085b5156a17343c181750bbe0e8c2fa8c2707f500f6000898d0e26234c38e88c50e221cc42e8803907ee1cf43c780630c3e25cc0bd842d07ee0bfc0ca8463056214545e94039800200e43d1898d0e26234c01e80050ba20fdc30f8973084a14a405287830f1a095c1768c0d00ea30a40dc808f0e2e05dc1378390814b00e43d18001131a1c4c469871d118a1cf43c78322807b000401c84470f4500e60a481ef00721e740528789017200f4002867f0f19) (q (ReplayFast.packedGroup 6 0x64c4cc8ac306a502260008047087600e404281e10bce070c0f48089107d070e0f0877310b2021a042c22104ea070c006404780020214023800d0072070e4188755077502160ef81a1002207d40a1808501d1068622582f4808f0884135804682370714177408980ea0b7407b810906dd016e00680751552046c38f816d01ce0224102403180ea065c048871f01ce022c19e81fd15aa00c402d4197821203dc38f411b8376046c4fb41918b3e138413f894882c704640f5820a82bb06ec006415985d200320a9c27f09e6086a0a3c28b09e202840e585b900f21c744628693072e0f7a0a0c2a513860a7a09fc00114921c7446286930c32191c0d2412d89b201ca066c2d100020ebc38e8693034a12d416482a4810f0eec0064085958a000203dc45d083e0cc40d58084800f001c0018759043a02842dd818f0e3a2314349807b001a061407188f316320a940ed866d041101ee05085bb0e26234c5e280cd048202842dd871110621c6c359871311a61b241b08303000e000c3ac8305038a0a4403d884710a2060c2788349010e1a84573856f169901ee0dd807b00ea06ec1348300819b087442c80a1024e0b8c0c9800d0b761c6c359880b021e1f3408c883100ea06ec06682ad04aa0ad454f8010819b14241698388800b03342ea80a1135200142dd871311a617b429f861f082614a40b18158819b0d7c00e85d5014200ac30f85bb05221f5c20987110d9210541f087c90222049c14d85b50e8a068c06e402b814216ec38e867d0d26087c4058c2d0c8e0e72002c005003b02840314005907e00ac3ed8005038a254a002c5d5082202842dc88bf0e2614a429f88d30bde2cf454e8425001a01d40dd8137000a06e400e812d0dcd00ae41f877306be1044050828b005613cc06689490306061400681bb000904b6096829282771a6c47f8a1c825305dc006411d8916079c4a0410b83e60bca025c1230782012c1ea80d6820f0f0c2ee850a813717442ce809b0b7503be21e800c81bb0de4268826281a3026440a40c9839a0af203dc0f700f50306085800c81230adc0944057812231843a287cd0f960bac0ee87e101821e140fc83f3031a10c41cf87d707e216840c885bb0a92015a063c8c5050103063a287cd030a1674512898d0d4210ac219871311a60e6a048c0990fbd016e08482c4808f07d400840418076068201bc4c10712084404e837908ee268409d403584820032017c0e3001900ae1458a970d3222d4469864716ea171401b4023842607fc52e401584a20b5c173810c801b008c3de801501321f04015800d09a61c6431f88c8805702644c687c0802b0054196802f0f86008c3de8537002a02643e0802f0f86008c3de800d0b8206fc4c6871311a61eb410c810d03520364048878308f6134c49a849b008200ac38e86250f5e1d042e885eb06fe0a443dc87ab04be1e9455b83470e6604bc18d86a9073900be04c87c1005e2632015c7ab002a00ac3e180ef00b60434060813f054e0ae401a89370bb605ec24882b30b3100d601587c3006a177c3d64035802a02643e0805b020a1e0c06c898d0e3a18940c98135021a00ac07787c30e3218fc01187bd001a1ebc3a080350bf2104429485c10446011a060c5950621016e3d6802b018e1e0c0c980990f8200543e1898d0e361b8438989350e3a19f400680230f7a134c2cf87af0e82099410c82f9037e1e944ce894b01820e04212893708d2016c2898a7c818f005407789b70f55024600a82350f5900ae01187bd0a6e02643e08015001a008c3de84d30b3e170445f81bf0b9e1eb410c81dd0053091c086401581321f043d4898d0e26234c06e80290df602643e087410f5e263438980230f7a0c643c188d318362cf400a89350e3a1a4c388800d09a602442f4814107fe00aa048c0230f7a02643e0898d0e26234c5d480d1126a1c44364800d08f6134c2cf87af0e821274020849b117e0b241fa858101920cfc1f980c70f7100a601187bd01321f043d4898d0e26234c06e8ba9126a003423d84d30f5e00a4048849b0be20dfc14a409181ba008c29b87bc8053034404c87c1131a1c4c46989350e3a1a4c01187bd001a11ec269859f0e8217542f78413082a162c14e802b012200a206ec0990f8226343e1802f8f5a00bc38888cf0132008c3de800d156a27ac14881c502a5034604c87c1131a1c4c46980230f7a0034269827b0da9031e04c87c10b3e31ec1f1402380461eb205ac3ad06a1008e04c87c1131a1c4c469871d118a008c00687af0e820bb43e18b7512e6174437d853d0346109c057ca410561028e30a81a4811b167c26c805f850e086a00bc27f002d008e04c87c1001a1ebc3a084d9004601cc014c2910f71008e14380990f82003426c898d0e3218fc4b280990f82263438e88c502ba0eb420287b2802f02bc011400d81321f043d7874100521ea44c687190c7e005c006805f037e072c0ea81c703ae1e943de803307120274204852913421ecc37980c70c2a0a1c27889d30aee02d40d2405f8f5202643e0898d0e2624d438e869300be10bc3de405f8f5202643e0898d0e3a1a4c3d6805f0f86177c14f8299052e0a9413080a10f5e1d040a3830f003e1f3c068864080bf02643e0898d0e3a1a4c14f85830cd21c4a006c05f0f7a00a43d480990f82263438e8693001a1eb41308713126a) (ReplayFast.packedGroup 6 0x229c000859d0b721c6431f821f1562316442288f9047102a60ac82ae8147000427288a681231674340408f823209541568a79011e10ec13b408f823209541568a790bc6023c01b87fe811f205c08c8255055a29e4401874d0ba20f0c2f180010b3a159426c86b90e221c743898731118a234c302832308a603bc048408d90061d34046828715c6205c2b9807500e62d62045c1eb0116023a048c05d0845023e0ae82468117164c0de400d82e20032044c1b70019021e0f4800c80f7022c00640778212003203ac44f001901ce178800c80cf0bdc006406581ee003202fc44d001901760a7800c80a70534006401581320052028c5a301c1013e4e980008093005c07940098b4e0022022c053165d00f627880b4804704840114031813a00f2017c489031100ae244810a804b044c068401f886a1ec200ec09d038a03aa00bc03f09820f6c05f400380060002003c04500190016093808505e5000e02f80a10b761c7446286930cfa000c00384f3051623cc405800d000a013c50781cb1591001600180a10b761c74462800711e60034120880b030619f410f8c2d09e61a4c0028865002e211403a81bb032e09a404884f4800f000c02f8127003a0614003801f004a0a443e5805f007620c43aa883b103204b401b402580760034178805d08a20c7200fc0a10b761c7434980070056000c00e8185001a0bf40c1800500be1dfc43287e1108a00940cb801f05221d0c44c84cf00e60e22015c0e502d100960d4800510ca1dfc05085bb0e3a1a4c25a818f0145007e120829111322c243bf80a10b761c7434387110d920c3c27a81c5029a21dc06b82e502de044411f807704b209740df81d50a52150403d8032800f000c00e8185001a09040c1800500be001c42280750376065c1348b09046d0076002805f01422c6400387e1003a001402f80a11632001c43285bb0e3a189456188450776003411b82050656019a00ec0a11632017c08c80070b761c743128ac300061a4c38888cf031e00142c9858d084221dc5d5887710ca12d40d283530f9e0a4414f8899017e06ac081882f04220ce2003c1270076011a001c0a10b761c6c359871d0c4a1a4c462818f000a017c24a819316962b0c0038025026a0c14001830310361f34432806f00ca2ff401b4007821e00140718030800b028400385bb0e3a1c4c31288d3000a064c00e8ac3031e2dd42e282b0800b021c00f8089001a00bc05085bb0e3a1a4c25a871b0d661c4c46986250e22233c003805f092a049c27880050056023c573829101520a7c07281bf017a021402883130656030c0248ac30c1e06a40d581af061606e43e5883b06ae00ca024c12b069a0d4402483a906b5030e05085bb0e3a1a4c003871311a6007c0448005011e0a7c0df805f005e13c40938087017a0214028831315ce2dd40c7871b0d661a84095834d06a201241d482b0817b001c05080bc810f0224043800c817b0a1c1658b18811f2dd42c189850bda14f414a4089814216ec38e8625000e038c09883ba810f02842dd871311a6001c0ad841116ea25cc29e82951449007e0e280a10b761c7434984b50e26234c003801f01c60394006818f0112021c41a8c29178a06ea044c7610352028a043c1c5000e017c05085bb0e3a007c01587d10e26234c5ba800501c6003406c8761005e1a4c09380870bda17c441a8583052a0a7c1ba81bf00220224042851d011a04f440f408987ce00cc04681b8810f0034294853f07ce06e441a401f838a1d8405085bb0e26234c38e8693000e017c57382a50b0606fc2f6852901120f5456d84af0912007c29080fb010d007e05085bb0e3a1a4c15281bf00be1c4c4698ae70b0617b4294808907aa2b6c0e2868d07060a5c3b084b5000e1044047836f003e14b41d2408f81ee021a044c05f014216ec38e8693054a06fc38988d315ce160c2f68529011e0714148886d103e20d42c4802f0e221b240038b0907b20224195858f09162e441858155123a2ed4402408f8b2e0f3425740898ec216640d18378805f1094120802f0d19017e0478329011e043c41f88590ee6023c044800d024e028412081c5052216ec43887190c7e017c453806f05e217e44a98529050e051c2b987db105215945918981024a134202fc0a1038a023c42c877312a6017a047c089001a032410e80310482023c42281bb00ea065c048871f04d2039c1078044811f0224064821d0062028406681c50eaa20c44a98835075e071c4d687130b0e0a5c14c818f126a2fec0514031801a16d40508193131a1a8438e827d0d261894018844f03d2033455a89b88063064c561800d024e21944228025037601d411480d902da0c7c0b58091011e052c38f8177034e039c06180bd00620b7a064c089001a02843b988590192064c4c686a10e2620fc13e88d30376033403a88a7026e04fc4b980910fb614a414986e681930224006824110b21dcc09f87db107e06ec03a813701221b9c045826901920112044c08910b21dcc1dd40b9978a0a1c4864089830a028405c8287030a038c0558089019b049c2ef80468113028410e84e510ca1dfc066408583c607cc00840478002011c21d8039010a07842948369011213941d7871d0e261c643498625126a18fc3588afd039207640e181c7158604c40c280d9023600320e3c3af0e3a1a4c25a83448387))) (q (q (ReplayFast.packedGroup 6 0x1ee0048389011d014e00480c1049100563e380150f9500fe06080f0801300fc004821d00010036006812900a601ec17f40af858208e2055c78500ae055c3e440a38f16027e00187fe81030564155407f821a0aba03ec06500ee020202dc23300b501e60ac8844802b077400a407190621d54158405d800601e4403404f80ce17da01fc07100ba229c2e88001009e2044001879d014221643b9882900fa1f6c01f8c0701361c742b1861f00c6231421680ae80fb0004027881100ba229c05088590ee6287414584f3033d01c60278811000607e43ce406f814204ec0cc405d8bce002202cca49116e238202ac92f022d013e004804f00aa1e741f9811f1125015602a8009009e061405c404f8002002402a80590fb601743ce88590ee6013c14888930b42054a027c27f0326013c35083ef0b42224a02cc0c11052016403f405d90520b0c4f4805982b220fa02ac83f00aa077412f882880ab20a404c88a500aa1e7402c819310161f6a02cc05500b2022406082af037e1e743ed8099114a071403c887080b30264452859d00aa1e7404c88a50fb60ccc50e4055820a26dc0ee883e807b0f0c53c402983221f82013c00310190096030803d0c72262a00cc003102d004e2788877080a13c443b84f30fc2139445384d90f46000c20481f1102d0026000801300321dfc43288a7102e000c3d18027105e00a43f0803f058e009423d8055066a180c0044055880a21da014c0010b3a16e438989350e3a1a4c00181d1173e0e540a08bfb02e9009e2728000804b13fc4174019802600a402a8801004e01d4000859d00aa00942dc87190c7e1c443648807102216d42ef807300da17e455a852900320a4440681f9050e2a9447c80010e9a200c2ce83f907520ec451e807112220ac200cc5df00ea01cc2fc806d0032017411887268033068400c40278002167402a80250b721c444678807102216d402c806f156a07bc40085df03be009c0d080b7078607e41488231101a108c4f6817f00e300042da80dd0ffd01be010880080b300042ce85b90e3218fc1438983016225243e381850ffe01ac01c4055800216742da805500b220fc0378ab500422cb4036405980b20152036c07500e617da02cc0010b6a0ca455a8021015601d40438c108043077c0104055800607e401c402980520712026c395077100a600984050072000c4088801032600042da802900021674067402983be2ad401040278bb607d40a140218bbe06840748a0b003307d405b4013809a0164000859d0b6a00840148013103e1f2440c88290bbe0bac5dd82df16ca1c74462862500aa235415782d7036a07e40c68c71038206840fe8018802700a400080130bbe0bac39a8039030a009c06c810d048e013c3e887db09d6037c4e081110835013e45989f8804f00a400987350072061417582af004e01b43e8827f009d01b6000859d018e1c7451f898b0fb5009e17585df05be06d45dd81c10466068400cc16702aa0062009c0290002167441a87cb107e1d544188b650e3a2314312867d00aa004c0a48c71031a009a02ac10501c200e2009c001055e26dc0df8039030a018402a8013185e273c09982010512036c088836d034a080c30a40298002019c0608029136e0abc01c81bf00da20d403c87ca80db019c06082af136e01d42ef8bbb05be05cc02981ed036a309c06a823b0b220f0403682be8053030403a80010b6a206412d88d505ae2ad40fc402180b2008403380c100fe206405a8bba8043087c026805905360004010881f103220a405984eb0bbe0bac571802905f10086000859d04ae0b04261807118ea20d441f80df0b72061438880f50041013602c80010b3a01340e2807d04ae0b04202809f00720bac0c980cf107d01f602c804d01460714414800109a6167423d89230e22233c639871b0dc21c4c49a871d0cc6189410f833f053620645dd881b0166177c17581450326253c05a842901860364086813502be091c03e827081870be41578285037e0824065899c816b03040298bc3055d028e0e284c90146101401c40a3800216d40c9898d0e361b84611881907de0bac41288f7084a110204fc933120a04345f58166809b071400080590146101401c859d0b6a26340c987110e3a1c6c36486250dc201341ed88f7060e109422085df013e1f2c06c810d018204bc55b81a9062d013602685df07de20ea026c405007200044c6871d118a064c05185b5009a0fbc3eb883b0882112c21d80b718e206c4184850b0029013605a840507de00e40008193131a1c743128ac30e3218fc38886c90b3a0c1c02687d6816b071400085b5156a01bc0a8883e8147101401c80010b3a0bac0a4806700ae0614638869b11fe2d9441f4027804e20fa02cc0010b3a229c05180b50fc216e438e88c500b2030c000859d004e041439089b7105d016606488770002167405180b50b721c6431f871b0e221f8445387a3038a1b84432877f0326033422c846b035a0004364859d009a0a2c1d98aa500b2286c15840cd90ee0fbc44c40c9800202d43f0859d014616e438e862501921e8c06680e181b203040c289ce819b00042ce80a3016a16e438e87e101921e8c33e88a700c2219c390818b055d03260fc80010b3a028c05a85b90e3a23143f080c3905e04144db88450e42316c0ac40bd905e1c8412f40b58146) (ReplayFast.packedGroup 6 0x214122400581320004008800f000a004c0fc4005800a007c1bc80210015004e01e80050026109403a801704ce201a00bc005001e004c03a8425007a005c037818d170d004e002800f003e004a010c03b0049004e01d8013156a17ca00fc37900c9003e008800f03f1004e05c80c9016d003e007800500762ad4009806d1031004e1fb8b2c801f001404e80f301da004c1bc801f001d005603a80870081004e40c800501e600ec0ef8021156a050a002c011024e00bc00083f7002a001400b80310fc21dfc43281cb04fe004c03c805912921c7414b867d044e0654026403187ee1114002401789fe0042002c011024e001401b84050086041405580e504fe211c51084f7037e030c180895704020b3a00ac01103f20004008802f0062005401b884509fe1f84037815d00b5005600881f90002004401783f7007a005c00a81b30a7a14b42dc87110e3a1c4c36488c50cfa234c5208c2d167a0fcc18382b0807b1014008403790060012018c105014a2882017c81b00c5004604c8010804b02e40648244803f0f0c18780cb042a03ac0bd801a8023009402588610f1e167400f803b007a00dc3e68011100600c401788b71319004600f8025013a041c00580b90192004200fc04b0f1e000c00f403186060c140308846803f012c43088650f1e0094401844710c2014c00f81850062202c3e6404b800200e4001802500fe0de401c804b00ba02e4064801100cb0f0c007405d807600dc0e28015007a002c0a18ae300e62002025c02500fe0de401d809d009602e406481070489012e0128039007a00ec01b808300161f1c40384f7032627e2005c03b006e002c080403d80060274019803b0096032c10a80eb02f600f4286404b813a03cc0768379061e003a022c3c1008a048c537805d01ad011e056807700d101161b780ef00ca012c034402590360092017c29b00f6037c06e80e3005e06fc1398092806703cc07680a101ed0096000807f008e00940f78039038a028c04480810186031c00a82d7061e0434019804504fe2b34033408980fe00940518039038a011c40f84f115c6030403382ae809f000c403402580fe013c0128039011206fc02387c9014e207a044c09d01be038c04480cf01f2039a044c0830192038c03d81bf008e024c28383550ffd009601c804f01ba01fc00a8047013a1f2440f898b125e0eb40128283062629b4044404f809e0204051404f807201fc04f80db01c2027404580c9019a10ec2ce804700762ad402781871631011e02380a50145011e00080f3008e07bc13a8818808f02740798089007603c407980830626027407680a1008e0242050c0f30076052407d85f906160f5c10340918f8e1e24012880680c3295c27b80611369018e417807f03f200042e8807f000a02843a8819d0c3e018c38e842d118a0fcc412809b14822dca03fc005000600e203cc0130d7100762f180e8802b13cc05d400581320054002801d115a0de400f80310fc2012402b8039020a03941618a210186240a02bc28b10ee004c3118ae3037e030403c82ae809302940248105144101263f088ad0f460d94029403186f20b04024402380ae01fa00ec001003e007400b8127020a0394161898f0156288405f84f301860c3c080810301620f642128090803b00040188447042a030c000837900a6008c0bd82e30ad20a4400e40318002111c00f8053007200041b28379013a0424285803709de0f1402b802c803f020c06e80df01fa00c4052830f0202007c28f81f682130de4084800105822634389810d11a61f2c2ec80d88213012401980570551040e1bc809d05b609e410b85230ad1002625e8008820311dc004408f811e002204ac095001100ae015800881ff058c004401d803a002200bc017001103f608e800881f70c940044037806e002207bc3150011008e011800881e7078400440a5814a0022078c26f001103b6179800881d70484004404180820022024c049001100c6018800881d321fc004402d805a0022007c00f0011020e04180088017002c004403b80760022073c3fd001100be017800881cb040400440e382f20022070c3890011027604e800881bf0dcc00440dd8812002206dc37d00110366584800881ab0f2400440d1844a0022067c7b70011033644580088197090c0044045808a0022064c54b0011031e0fd80088187079c00440b98aa2002205ac327001102ce25380088163129400440ad86560022045c4ab001102262578008810b1224004408183e2002203dc321001101ae28480088067002402b890513cd001600a8817000a00cc03587c701a21d342ce81528067005440b8009000a01ac3e380d10e9a0de404e80c5100200cc17d8083100e07e42ce8a1d0e26234c2e880fd022a14b407f823d015a202a02ec1810335001600283bd0271001600481390e3a19f4462878901a20de404e880100f600cc3e38005010a031404188f309e6201c02e8061037e08ac257820101da2e44045830e80670f0c2ff4015905e1ffc00a8039008600042ce80330ea2054c3e44043801204141668970806700243ff8015007204141258818802b20bc00087ff024e00544c6871d118a00cc10f82d711ea03040408818806700242e8871311a61f240f8870b006500560048127002a087c16b826d10310056093881900860052029c08900a5)) (q (ReplayFast.packedGroup 4 0xe00085b50016000c004800d009220ba006c0050002001c01c818500061364052800b0b4617444a4816504fa0a2c3e5852902fa008a005c00700720614001800b001202f2005c005000213642b285a30ba21ae44a487110e3a1c4c0b2828f119e2314469852d0a7a31a41918a9d00e202bc3a84003800e00e400188030e9a04e438e8713118a234c400809506460062003c0390002001c006800b050e003c00880130fc2071402b400f80ce00ec0608075055e17e400780b307b10046002800109b2159402a86b8801b002c04080c1002e035440c400b800a000426c8565000e00e400185bf0e3218fc0468800800f014c00280010b6a00e426c800705b21ae4388871d0e3219f431f800b038a013c00187ff052203d4013400b800a168c000856509b2233c6348003185a031400887c6800f00e40058035000620043ff80ff02ba01f406c800d041e001a005c0050072005400c80010aca026c013800310021ffc047806b0015005e06080a8802700140008039032600a2004c1490011002e00085b50b660f04068800b0196007400d400b800a16cc04b803f0026017c0778a79001600ac0228370802700fc00285b30782025c023806909ea02d4022812314de002c20e80d6802301442ba4009806603ec1868008801f0f14016400b8b26) (ReplayFast.packedGroup 0 0x161000a168c0008039000e000c0c284d901a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471845 : (runProg 6 (evenMask 217) (s2471845,get4 s2471845 0) p2471845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h56 h58 h63 h89 h106 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4018 u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,Z917,(R u108 (R u106 Z2262 106) 108),(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R Z270 u5 5),Z4120,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,(R u57 Z2499 57),Z3524⟩,⟨Z480,Z1659,Z2682,Z3828⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R u57 Z2924 57),Z3936⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4039 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,Z971,(R u101 Z2322 101),Z3333⟩,⟨⟨(R u71 Z331 71),Z4151,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2566 u58 58),Z3619⟩,⟨Z531,(R u106 Z1752 106),(R u101 Z2736 101),Z3868⟩,⟨Z799,(R u101 (R u71 Z1999 71) 101),(R u57 Z3002 57),Z3957⟩⟩,⟨⟨⟨Z88,(R Z4060 u29 29),Z88,Z88⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),(R u106 Z2367 106),Z3412⟩,⟨(R u71 Z368 71),Z1422,Z2620,Z3670⟩,⟨(R u108 Z591 108),Z1819,(R u56 Z2769 56),Z3897⟩,⟨Z865,(R u121 (R u106 Z2093 106) 121),Z3083,Z3977⟩⟩,⟨⟨⟨Z161,Z4097,Z161,Z161⟩,Z1103,Z2437,Z3452⟩,⟨Z451,(R (R Z1496 u89 89) u95 95),Z2656,Z3762⟩,⟨(R Z675 u30 30),(R u37 Z1883 37),(R u56 Z2807 56),Z3915⟩,⟨Z894,(R Z2193 u44 44),(R u121 Z3149 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u108 Z2266 108),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z287,Z4126,Z287,Z287⟩,(R u32 Z1199 32),(R u121 Z2519 121),Z3563⟩,⟨(R u106 Z484 106),(R u37 (R u1 Z1678 1) 37),Z2689,Z3832⟩,⟨(R u32 Z772 32),(R u101 Z1937 101),(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z994 u28 28),Z2333,Z3353⟩,⟨⟨(R u7 Z335 7),Z4159,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1336 u89 89) u122 122),(R Z2588 u122 122),Z3635⟩,⟨Z548,(R u106 Z1756 106),Z2753,Z3876⟩,⟨Z811,(R u56 Z2023 56),(R u121 Z3027 121),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,Z2371,Z3425⟩,⟨(R u1 Z389 1),Z1429,Z2644,Z3716⟩,⟨Z626,(R Z1839 u44 44),Z2773,Z3901⟩,⟨Z873,(R u121 Z2109 121),(R u108 Z3097 108),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,Z1123,(R (R Z2458 u44 44) u64 64),Z3472⟩,⟨(R Z462 u42 42),Z1532,(R u56 Z2660 56),Z3776⟩,⟨Z682,(R u101 Z1891 101),(R (R Z2856 u120 120) u127 127),Z3920⟩,⟨Z901,Z2211,Z3166,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,Z2276,Z3318⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1209,(R u121 Z2532 121),Z3569⟩,⟨Z493,(R u101 (R u65 Z1704 65) 101),(R Z2699 u120 120),Z3858⟩,⟨Z776,Z1957,(R u121 Z2937 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4051 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1005,Z2345,Z3382⟩,⟨(R u7 Z341 7),(R Z1340 u122 122),(R Z2593 u122 122),Z3654⟩,⟨(R (R Z570 u28 28) u44 44),Z1773,Z2758,Z3880⟩,⟨(R u1 Z823 1),(R u56 Z2030 56),(R u121 Z3040 121),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2375,Z3433⟩,⟨(R u65 Z418 65),Z1436,(R u56 Z2648 56),Z3722⟩,⟨Z637,(R Z1844 u44 44),Z2796,(R Z3905 u27 27)⟩,⟨Z879,(R u106 Z2150 106),(R u63 (R u57 Z3106 57) 63),Z3987⟩⟩,⟨⟨⟨Z189,Z4108,Z189,Z189⟩,Z1128,(R u108 Z2478 108),Z3501⟩,⟨Z469,Z1536,(R u56 Z2664 56),Z3787⟩,⟨Z701,(R u101 Z1899 101),(R (R u56 Z2880 56) u64 64),Z3926⟩,⟨Z905,(R u108 (R u106 Z2252 106) 108),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4034 u27 27) u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u101 Z2310 101),Z3324⟩,⟨⟨(R u71 Z320 71),Z4145,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2554,Z3615⟩,⟨Z520,Z1728,(R u37 Z2710 37),Z3862⟩,⟨Z785,(R u37 (R u7 Z1973 7) 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4055 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,Z2359,Z3388⟩,⟨Z360,(R (R Z1390 u89 89) u95 95),Z2615,Z3661⟩,⟨(R u108 Z579 108),Z1813,(R u56 Z2765 56),Z3885⟩,⟨(R u65 Z849 65),Z2064,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3972⟩⟩,⟨⟨⟨Z157,Z4091,Z157,Z157⟩,(R Z1097 u30 30),(R u63 Z2388 63),Z3439⟩,⟨Z440,(R Z1446 u96 96),(R u56 Z2652 56),Z3758⟩,⟨(R Z651 u69 69),(R u37 Z1873 37),(R Z2800 u120 120),Z3911⟩,⟨Z884,(R (R u106 Z2168 106) u122 122),(R u63 (R u57 Z3117 57) 63),Z3992⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R u71 Z1174 71),Z2488,Z3510⟩,⟨(R u106 Z476 106),Z1546,Z2675,Z3801⟩,⟨(R u71 Z733 71),(R u37 Z1907 37),(R u57 Z2919 57),Z3930⟩,⟨Z909,(R u108 Z2258 108),(R Z3209 u122 122),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,Z921,(R u108 (R u106 Z2263 106) 108),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R Z272 u5 5),Z4121,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 Z1195 56),(R u57 Z2503 57),Z3528⟩,⟨(R u106 Z481 106),(R u37 (R u1 Z1666 1) 37),Z2683,Z3829⟩,⟨Z758,(R u37 Z1913 37),(R u57 Z2925 57),Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4040 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z2325,Z3335⟩,⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1312 u28 28) u58 58),(R Z2567 u58 58),Z3620⟩,⟨Z535,(R u106 Z1753 106),(R u101 Z2740 101),Z3873⟩,⟨Z802,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3010 57) 63),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4062 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1050,(R u106 Z2368 106),Z3415⟩,⟨(R u71 Z369 71),Z1423,Z2641,Z3690⟩,⟨Z593,Z1825,Z2770,Z3898⟩,⟨Z866,(R u121 (R u106 Z2096 106) 121),Z3085,Z3978⟩⟩,⟨⟨⟨Z163,Z4098,Z163,Z163⟩,Z1107,Z2439,Z3458⟩,⟨Z452,(R Z1498 u89 89),Z2657,Z3763⟩,⟨(R Z676 u30 30),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2808 56) 63),Z3916⟩,⟨Z895,(R Z2194 u44 44),(R u121 Z3150 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u108 Z2268 108),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z290,Z4127,Z290,Z290⟩,(R u56 (R u32 Z1200 32) 56),(R u121 Z2523 121),Z3564⟩,⟨(R u106 Z485 106),(R u101 (R u65 Z1692 65) 101),Z2693,Z3833⟩,⟨Z773,(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4045 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z995 u28 28),Z2339,Z3372⟩,⟨⟨(R u7 Z337 7),Z4160,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1337 u89 89) u122 122),(R Z2589 u122 122),Z3639⟩,⟨Z557,(R u106 Z1758 106),(R u56 Z2754 56),Z3877⟩,⟨(R u1 Z814 1),(R u56 Z2025 56),(R u121 Z3028 121),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,(R u106 Z2372 106),Z3427⟩,⟨(R u1 Z396 1),Z1430,Z2645,Z3718⟩,⟨Z628,Z1841,Z2784,Z3902⟩,⟨Z875,(R u108 (R u106 Z2144 106) 108),(R u108 Z3098 108),(R Z3983 u29 29)⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,Z1124,(R (R Z2460 u44 44) u64 64),Z3488⟩,⟨(R Z464 u42 42),Z1533,Z2661,Z3778⟩,⟨Z683,(R u101 Z1895 101),(R u56 Z2862 56),Z3923⟩,⟨Z902,Z2222,(R (R Z3179 u58 58) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u37 Z2278 37),Z3319⟩,⟨⟨(R u7 Z306 7),Z4141,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,Z2537,Z3570⟩,⟨Z497,Z1712,Z2700,Z3859⟩,⟨(R u32 Z777 32),Z1958,(R u121 Z2939 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,Z2349,Z3384⟩,⟨(R u7 Z342 7),Z1376,Z2594,Z3656⟩,⟨(R (R Z571 u28 28) u44 44),Z1787,Z2760,Z3881⟩,⟨(R u65 Z840 65),(R u56 Z2031 56),(R u121 Z3041 121),Z3968⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,Z1076,Z2382,Z3434⟩,⟨(R u65 Z424 65),Z1440,Z2649,Z3724⟩,⟨Z641,(R u108 Z1852 108),Z2797,(R Z3906 u27 27)⟩,⟨Z880,(R u108 (R u106 Z2154 106) 108),(R u57 Z3110 57),Z3988⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,(R u71 Z1165 71),(R u108 Z2479 108),Z3505⟩,⟨(R u106 Z470 106),Z1543,(R u56 Z2665 56),Z3789⟩,⟨Z702,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2881 56) u64 64),Z3927⟩,⟨Z906,(R u108 (R u106 Z2253 106) 108),(R Z3205 u122 122),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4036 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,(R u101 Z2311 101),Z3327⟩,⟨⟨(R u71 Z327 71),Z4147,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,(R Z2562 u58 58),Z3616⟩,⟨Z522,(R Z1734 u42 42),Z2722,Z3863⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),Z2999,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4057 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u106 Z2361 106),Z3390⟩,⟨(R u71 Z362 71),(R Z1391 u89 89),Z2616,Z3663⟩,⟨(R u108 Z581 108),Z1814,(R u56 Z2766 56),Z3886⟩,⟨(R u65 Z856 65),(R u57 Z2076 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R Z1098 u30 30),(R u63 Z2394 63),Z3443⟩,⟨Z441,Z1493,(R u56 Z2653 56),Z3759⟩,⟨Z652,(R u37 Z1879 37),(R Z2802 u120 120),Z3912⟩,⟨Z887,Z2170,(R u121 Z3136 121),Z3993⟩⟩,⟨⟨⟨Z262,Z4117,Z262,Z262⟩,(R Z1177 u95 95),(R u57 Z2490 57),Z3512⟩,⟨Z477,(R Z1552 u96 96),Z2676,Z3823⟩,⟨(R u71 Z736 71),(R u37 Z1908 37),(R u57 Z2920 57),Z3933⟩,⟨Z910,(R u108 Z2259 108),(R Z3210 u122 122),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z938 u23 23) u27 27),(R u108 (R u106 Z2264 106) 108),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,(R u32 Z1196 32),Z2511,Z3531⟩,⟨(R u106 Z482 106),(R u37 (R u1 Z1672 1) 37),Z2687,Z3830⟩,⟨(R u32 Z770 32),(R u37 Z1914 37),(R u57 Z2926 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z991 u28 28),Z2329,Z3339⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4155,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2583,Z3632⟩,⟨Z541,Z1754,(R u101 Z2742 101),Z3874⟩,⟨(R Z808 u96 96),Z2011,(R u63 (R u57 Z3011 57) 63),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4063 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,Z2369,Z3420⟩,⟨Z386,Z1424,Z2642,Z3691⟩,⟨Z599,Z1831,Z2771,Z3899⟩,⟨Z868,(R u121 (R u106 Z2100 106) 121),(R u108 Z3095 108),Z3980⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,Z1109,Z2450,Z3469⟩,⟨Z454,(R (R Z1499 u89 89) u95 95),(R u56 Z2658 56),Z3764⟩,⟨(R Z678 u30 30),(R u101 Z1889 101),(R u63 (R u56 Z2811 56) 63),Z3918⟩,⟨Z897,(R Z2195 u44 44),(R Z3155 u127 127),(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u108 Z2269 108),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,(R u56 Z1201 56),(R u121 Z2525 121),Z3566⟩,⟨(R u106 Z486 106),(R u101 (R u65 Z1698 65) 101),(R Z2694 u120 120),Z3835⟩,⟨(R u32 Z774 32),(R u101 Z1939 101),(R u121 Z2935 121),(R Z3944 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4047 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z996 u28 28),Z2343,Z3373⟩,⟨⟨(R u7 Z339 7),Z4165,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1338 u89 89) u122 122),(R Z2591 u122 122),Z3645⟩,⟨(R Z567 u28 28),Z1761,(R u56 Z2755 56),Z3878⟩,⟨(R u1 Z819 1),(R u56 Z2028 56),(R u121 Z3029 121),(R Z3964 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1060,(R u106 Z2373 106),Z3430⟩,⟨(R u1 Z401 1),Z1434,Z2646,Z3719⟩,⟨Z631,(R Z1842 u44 44),Z2786,Z3903⟩,⟨Z877,(R u108 (R u106 Z2145 106) 108),(R Z3100 u122 122),Z3985⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,Z1126,(R (R Z2461 u44 44) u64 64),Z3489⟩,⟨(R Z465 u42 42),Z1534,Z2662,Z3780⟩,⟨Z685,(R u101 Z1896 101),(R u56 Z2869 56),Z3924⟩,⟨Z903,(R u108 (R u106 Z2250 106) 108),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u37 Z2281 37),Z3321⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4142,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,(R (R Z1232 u96 96) u120 120),Z2541,Z3613⟩,⟨(R (R Z514 u15 15) u27 27),Z1724,(R u37 Z2703 37),Z3860⟩,⟨(R u32 Z778 32),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),Z3949⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4053 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R Z2351 u42 42),Z3385⟩,⟨(R u7 Z343 7),(R (R Z1388 u89 89) u95 95),Z2600,Z3658⟩,⟨(R (R Z572 u28 28) u44 44),Z1788,Z2762,Z3882⟩,⟨(R u65 Z843 65),Z2033,Z3052,Z3969⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,Z1088,Z2383,Z3436⟩,⟨(R u65 Z431 65),(R Z1441 u96 96),Z2650,Z3746⟩,⟨Z644,(R u108 Z1858 108),Z2798,(R Z3907 u29 29)⟩,⟨Z881,(R u108 (R u106 Z2158 106) 108),(R u57 Z3111 57),Z3989⟩⟩,⟨⟨⟨Z191,Z4111,Z191,Z191⟩,(R u71 Z1167 71),(R u108 Z2480 108),Z3508⟩,⟨Z472,Z1544,(R u56 Z2666 56),Z3791⟩,⟨Z703,Z1905,(R (R u56 Z2884 56) u64 64),Z3928⟩,⟨Z907,(R u108 Z2255 108),(R Z3206 u122 122),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4037 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z2317 101),Z3328⟩,⟨⟨(R u71 Z328 71),Z4148,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1296,(R Z2563 u58 58),Z3617⟩,⟨Z525,(R u106 Z1749 106),(R u101 Z2729 101),Z3864⟩,⟨Z791,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3000 57) 63),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u106 Z2362 106),Z3395⟩,⟨(R u71 Z365 71),(R Z1392 u95 95),Z2618,Z3665⟩,⟨(R u108 Z582 108),Z1817,(R u56 Z2767 56),Z3895⟩,⟨(R Z859 u89 89),(R u57 Z2080 57),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3974⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R Z1100 u30 30),(R Z2432 u127 127),Z3445⟩,⟨Z443,(R (R Z1494 u89 89) u95 95),(R u56 Z2654 56),Z3760⟩,⟨Z670,(R u37 Z1880 37),(R Z2803 u120 120),Z3913⟩,⟨Z891,Z2188,(R u121 Z3137 121),Z3994⟩⟩,⟨⟨⟨Z264,Z4118,Z264,Z264⟩,Z1182,(R u57 Z2493 57),Z3515⟩,⟨Z478,(R u32 (R u31 Z1614 31) 32),Z2677,Z3826⟩,⟨(R u71 Z740 71),(R u37 Z1909 37),(R u57 Z2922 57),Z3934⟩,⟨Z911,(R u108 (R u106 Z2260 106) 108),(R u63 (R u31 Z3226 31) 63),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z943 u23 23) u27 27),(R u108 (R u106 Z2265 106) 108),Z3302⟩,⟨⟨Z285,Z4123,Z285,Z285⟩,(R u56 (R u32 Z1197 32) 56),(R u121 Z2516 121),Z3534⟩,⟨Z483,(R u37 (R u1 Z1677 1) 37),Z2688,Z3831⟩,⟨Z771,(R u101 Z1934 101),(R u57 Z2927 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4043 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z992 u28 28),Z2332,Z3351⟩,⟨⟨Z334,Z4156,Z334,Z334⟩,Z1328,Z2586,Z3633⟩,⟨Z546,(R u106 Z1755 106),(R u101 Z2745 101),Z3875⟩,⟨(R Z809 u96 96),Z2022,(R u57 Z3013 57),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,Z2370,Z3424⟩,⟨Z387,Z1428,Z2643,Z3701⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1837,Z2772,Z3900⟩,⟨Z869,(R u121 Z2106 121),Z3096,Z3981⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,Z1112,(R (R Z2456 u44 44) u64 64),Z3471⟩,⟨Z457,Z1531,(R u56 Z2659 56),Z3773⟩,⟨Z679,(R u101 Z1890 101),(R u63 Z2817 63),Z3919⟩,⟨Z899,(R u108 Z2205 108),Z3158,(R Z4001 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u108 Z2274 108),Z3317⟩,⟨⟨Z293,Z4129,Z293,Z293⟩,(R u56 (R u32 Z1202 32) 56),(R u121 Z2529 121),Z3568⟩,⟨Z487,(R u101 (R u65 Z1703 65) 101),(R Z2698 u120 120),Z3854⟩,⟨(R u32 Z775 32),(R u101 Z1940 101),(R u121 Z2936 121),Z3946⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,Z2344,Z3375⟩,⟨(R u7 Z340 7),(R (R Z1339 u89 89) u122 122),(R Z2592 u122 122),Z3651⟩,⟨(R (R Z569 u28 28) u44 44),Z1765,(R u56 Z2757 56),Z3879⟩,⟨(R u1 Z821 1),Z2029,(R u121 Z3039 121),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,(R u106 Z2374 106),Z3432⟩,⟨(R u65 Z415 65),Z1435,Z2647,Z3721⟩,⟨Z635,(R Z1843 u44 44),Z2788,Z3904⟩,⟨Z878,(R u108 (R u106 Z2147 106) 108),Z3105,Z3986⟩⟩,⟨⟨⟨Z187,Z4107,Z187,Z187⟩,Z1127,(R u108 Z2467 108),Z3500⟩,⟨Z467,Z1535,Z2663,Z3784⟩,⟨Z700,(R u101 Z1898 101),(R u56 Z2875 56),Z3925⟩,⟨Z904,(R u108 (R u106 Z2251 106) 108),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u37 Z2285 37),Z3322⟩,⟨⟨(R u71 Z319 71),Z4144,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),Z2548,Z3614⟩,⟨(R (R Z519 u15 15) u27 27),Z1725,(R u37 Z2706 37),Z3861⟩,⟨(R Z780 u15 15),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4054 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z2358,Z3386⟩,⟨(R u7 Z344 7),(R (R Z1389 u89 89) u95 95),Z2613,Z3660⟩,⟨(R u108 Z576 108),Z1799,(R u56 Z2764 56),Z3883⟩,⟨(R u65 Z847 65),Z2050,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨Z156,Z4090,Z156,Z156⟩,Z1089,(R u63 Z2385 63),Z3437⟩,⟨(R Z436 u89 89),(R Z1445 u96 96),Z2651,Z3756⟩,⟨(R Z647 u69 69),Z1867,Z2799,(R Z3908 u29 29)⟩,⟨Z882,(R u106 Z2161 106),(R u63 (R u57 Z3116 57) 63),Z3991⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,(R u71 Z1171 71),Z2485,Z3509⟩,⟨(R u106 Z473 106),Z1545,Z2667,Z3792⟩,⟨Z704,(R u37 Z1906 37),(R (R u56 Z2885 56) u64 64),Z3929⟩,⟨Z908,(R u108 Z2257 108),(R Z3207 u122 122),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4038 u27 27),Z35,Z35⟩,Z970,(R u101 Z2320 101),Z3331⟩,⟨⟨(R u71 Z330 71),Z4150,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2565 u58 58),Z3618⟩,⟨Z529,Z1750,(R u101 Z2734 101),Z3866⟩,⟨Z795,(R u101 (R u71 Z1997 71) 101),(R u57 Z3001 57),Z3955⟩⟩,⟨⟨⟨Z87,(R Z4059 u29 29),Z87,Z87⟩,Z1023,Z2365,Z3397⟩,⟨(R u71 Z366 71),(R (R Z1393 u89 89) u95 95),Z2619,Z3666⟩,⟨(R u108 Z588 108),Z1818,(R u56 Z2768 56),Z3896⟩,⟨Z864,(R Z2086 u42 42),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,(R Z1102 u30 30),Z2435,Z3446⟩,⟨Z446,(R (R Z1495 u89 89) u95 95),Z2655,Z3761⟩,⟨(R Z673 u30 30),(R u37 Z1882 37),Z2806,Z3914⟩,⟨Z892,(R Z2191 u44 44),(R u121 Z3138 121),Z3996⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4119,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u32 Z1193 32),(R u57 Z2497 57),Z3521⟩,⟨(R u106 Z479 106),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2681,Z3827⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),(R u57 Z2923 57),Z3935⟩,⟨Z913,(R u108 (R u106 Z2261 106) 108),(R u63 (R u31 Z3227 31) 63),(R Z4017 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471845 ok2471845)
