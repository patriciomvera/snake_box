import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (lf 11611185285) (lf 55530505183301) (lf 68726792478821)) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 12396716465226405969936) (lf 9445818464107210014928)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 14967070875) (lf 1711436586065690684)) (node (lf 14966579351) (lf 139101174472891) (lf 13134568226422340206660) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 125908377182341) (lf 130307900350637)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 6107619411) (lf 13651140118577370775602)) (node (lf 32437673631771) (lf 1499317) (lf 16980287645) (lf 141304358887647)) (node (lf 87046200935750735069642768) (lf 9298023808193998979228) (lf 108203214782563847118798918) (lf 3244315))) (node (node (node (lf 10268844169) (lf 3342681) (lf 10268844169) (lf 10268844169)) (lf 58827831877675) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 15944596496389) (lf 1277980) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 1761367) (lf 7986798679)) (node (lf 10478020865789331144716) (lf 105016045559979) (lf 140202833862871) (lf 141304358772929)) (node (lf 8265006124671624773784) (lf 69823216672799) (lf 57731273498697) (lf 3211559))) (node (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (lf 26941055082509) (lf 12249124497688531337228) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 5839069209) (lf 8523833403)) (node (lf 6375612447) (lf 68723570860085) (lf 6913040483) (lf 3326211)) (node (lf 1351717) (lf 9371810785588483047582) (lf 1925227) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (lf 15369281669) (lf 46734412128261) (lf 62129722662957)) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 963857191877664914) (lf 131956697071716) (lf 963857191877664914) (lf 963857191877664914)) (lf 1499191) (lf 15101288605) (lf 17249050861)) (node (lf 18144022470681) (lf 103916399599773) (lf 13134568226422339960868) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (lf 1368229) (lf 1026937276964839556) (lf 132507057823917)) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446959) (lf 14698586323) (lf 2023603)) (node (lf 10404369013426501148690) (lf 1581237) (lf 1135030266031079580) (lf 140203773386943)) (node (lf 123705863954585) (lf 35738356244511) (lf 108203214782563297027211302) (lf 3391773))) (node (node (node (lf 900803498022609028) (lf 3244383) (lf 900803498022609028) (lf 900803498022609028)) (lf 102815948431523) (lf 745549) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 103367511432038389123694614) (lf 17114783959)) (node (lf 10805813403) (lf 9224227824150620029098) (lf 140202699579551) (lf 141303419248833)) (node (lf 3422855203) (lf 140200686117051) (lf 1621357445551784008) (lf 3326247))) (node (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (lf 90673421238059478307651596) (lf 1679557) (lf 1080995317913796782)) (node (node (lf 117110136348821) (lf 117660227125306) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 6510157849) (lf 16980599019)) (node (lf 4228112407) (lf 35738221977645) (lf 15504023779) (lf 3482023)) (node (lf 29140078338053) (lf 35738356162593) (lf 16040960235) (lf 3408183)))) (node (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 117111747322053) (lf 68726792429645)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 132505178546321) (lf 974931)) (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 15101239501) (lf 2089087)) (node (lf 35736342732825) (lf 139101174472877) (lf 1062977070778040484) (lf 3227925))) (node (node (node (lf 1122313) (lf 3227987) (lf 1122313) (lf 1122313)) (lf 1908901) (lf 127008023060679) (lf 139104127590605)) (node (node (lf 12013723795) (lf 1245208) (lf 12013723795) (lf 12013723795)) (lf 62126769446929) (lf 14698569875) (lf 1859795)) (node (lf 102815008776339) (lf 1531963) (lf 69825498701911) (lf 9445881521099197104318)) (node (lf 123705863938201) (lf 69823350956087) (lf 9076870068535266394310) (lf 3359007))) (node (node (node (lf 24740957921293) (lf 3342687) (lf 24740957921293) (lf 24740957921293)) (lf 129205167055019) (lf 1925325) (lf 13503521126143666995246)) (node (node (lf 46732801122309) (lf 139649520484396) (lf 46732801122309) (lf 46732801122309)) (lf 16174817457) (lf 1108003719927611542) (lf 16577650871)) (node (lf 10805813389) (lf 9224227823600260169882) (lf 6510338081) (lf 3162371)) (node (lf 87650737709102135901454371) (lf 105015911309487) (lf 132506789404873) (lf 3457325))) (node (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (lf 103915728511141) (lf 1679501) (lf 62129722499121)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 6376087579) (lf 17114816731)) (node (lf 10805829787) (lf 68723839311917) (lf 15504007331) (lf 3178761)) (node (lf 10773348923200854310916) (lf 1441187619047604256) (lf 16040943843) (lf 3359035)))) (node (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (lf 1324087980348203042) (lf 117111478853765) (lf 132507057873125)) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 1728595) (lf 1007667)) (node (lf 10330320810210796666888) (lf 11437512784544503480342) (lf 15101173917) (lf 14093884496544365527102)) (node (lf 35736342700049) (lf 139100905971869) (lf 1892455) (lf 3408153))) (node (node (node (lf 9731907717) (lf 3424597) (lf 9731907717) (lf 9731907717)) (lf 1044931881714614408) (lf 1646665) (lf 9298240007368016167116)) (node (node (lf 29138736029715) (lf 105563585773596) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 1531270608053633044) (lf 2023543)) (node (lf 1286173) (lf 94905178124558541550600218) (lf 12913288357932668993566) (lf 141304359002337)) (node (lf 123705863905425) (lf 34638576148511) (lf 9076870068535266164902) (lf 3522851))) (node (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064422562) (lf 5436448837) (lf 140203907735787)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 5839167561) (lf 8389615707)) (node (lf 1302559) (lf 35738222026781) (lf 123710025113761) (lf 3252619)) (node (lf 12013854883) (lf 140200551866527) (lf 16175145189) (lf 3309873))) (node (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 1827035) (lf 2072701)) (node (lf 10671579287) (lf 68723570810909) (lf 59930162520101) (lf 3178765)) (node (lf 99517413499043) (lf 12953460897) (lf 1941613) (lf 3244351))))) (node (node (node (node (node (lf 141839281831940) (lf 3408193) (lf 141839281831940) (lf 141839281831940)) (lf 15369347237) (lf 55531042054213) (lf 68726792478765)) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (lf 3288719403) (lf 12396716473473078722576) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 125359358771296) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 14698569883) (lf 1711436586065690684)) (node (lf 14966841503) (lf 103916399665325) (lf 13134568226422340206628) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 1026937276964864197) (lf 139104127639725)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 5839151123) (lf 2056439)) (node (lf 32437539397651) (lf 12282405017) (lf 16980222109) (lf 141304358887615)) (node (lf 88521357631641) (lf 1564735) (lf 108203214782563847118798886) (lf 3277083))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 1044945627757707400) (lf 62129856929895)) (node (node (lf 29139004497941) (lf 139648446742556) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 6376054807) (lf 7986798647)) (node (lf 10478020867438799912972) (lf 105015911276699) (lf 123710025162911) (lf 141304224686305)) (node (lf 8265006124671490523280) (lf 96114251522628260181950494) (lf 62129454243913) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416781) (lf 14027432133) (lf 140203773485287)) (node (node (lf 117108257235077) (lf 1490998) (lf 117108257235077) (lf 117108257235077)) (lf 3691405347) (lf 6510256201) (lf 8255266875)) (node (lf 2080595991) (lf 33539064438813) (lf 7181475939) (lf 3350935)) (node (lf 29140078338083) (lf 9371806279240076607646) (lf 7315742763) (lf 3506485)))) (node (node (node (node (lf 10872832132) (lf 3522881) (lf 10872832132) (lf 10872832132)) (lf 99517413499013) (lf 55531042021381) (lf 68727060930637)) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (lf 3154468903) (lf 132505178579089) (lf 9445818463007429755056)) (node (node (lf 963870386419859607) (lf 1867876) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638307680279) (lf 16980336853) (lf 17249050813)) (node (lf 35736342749213) (lf 139100906021037) (lf 130307497681093) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (lf 1368201) (lf 1630279) (lf 139104396091597)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 14295916691) (lf 2056419)) (node (lf 102815008792731) (lf 1482905) (lf 1135026967093543068) (lf 9445881521099734106334)) (node (lf 123708011454623) (lf 69823350956091) (lf 131407277777123) (lf 3440925))) (node (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (lf 129204227498147) (lf 876635) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 131952938975276) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 1108007568553951430) (lf 17114783927)) (node (lf 10537361557) (lf 9224227824150620029082) (lf 1008928926708973726) (lf 1157564759124345056)) (node (lf 6644080675) (lf 140200686117047) (lf 132506789404901) (lf 3195179))) (node (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238057828838834188) (lf 15906480325) (lf 1144045712696983726)) (node (node (lf 117110136283269) (lf 1523770) (lf 117110136283269) (lf 117110136283269)) (lf 12148170915) (lf 1549285556453179416) (lf 16980599003)) (node (lf 6375596055) (lf 35738221977629) (lf 15772459235) (lf 3514795)) (node (lf 55528894341157) (lf 11806208975238779502624) (lf 15906726115) (lf 3424567)))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 125907840344261) (lf 68726792429613)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 132506252353681) (lf 974899)) (node (node (lf 1677910037) (lf 2064508) (lf 1677910037) (lf 1677910037)) (lf 11437512784544503578662) (lf 16980386005) (lf 14093884496544902529118)) (node (lf 53328528777241) (lf 139101174472861) (lf 1044961022799544484) (lf 3211543))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 40133852209157) (lf 40133852209157)) (lf 1450121) (lf 14362935495) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 981902380739747986) (lf 1859763)) (node (lf 120409073868947) (lf 94902964506261946789871642) (lf 69825498701855) (lf 9445881518900173848766)) (node (lf 106113677893777) (lf 69823350956079) (lf 9076870068535266394278) (lf 3178785))) (node (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (lf 129205167022243) (lf 1925339) (lf 13503584177088541573166)) (node (node (lf 83418980732527781374738436) (lf 100067638165556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686353) (lf 1108007568553853078) (lf 2056315)) (node (lf 12684894365) (lf 1548349) (lf 1585320401457250336) (lf 3187075)) (node (lf 11476967587) (lf 105015911309471) (lf 16175145191) (lf 3522861))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 130303739076749) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 30238650343447) (lf 116561655005256) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 6107586587) (lf 17114816699)) (node (lf 10805829783) (lf 68723839311901) (lf 15772442787) (lf 3211529)) (node (lf 11611185315) (lf 1441187618913386528) (lf 16040943787) (lf 3391803)))) (node (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (lf 1324114368627269666) (lf 125907571875973) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 5839167571) (lf 811091)) (node (lf 10805780631) (lf 12819292311) (lf 16980385949) (lf 14093884494345342271550)) (node (lf 53328528744465) (lf 139100905906333) (lf 61029942616103) (lf 3424537))) (node (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 114912455614661) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 14295916741) (lf 8523800679)) (node (lf 85835946946058649289785356) (lf 94905178115550791936065562) (lf 12913288357382577635358) (lf 141304359002305)) (node (lf 123708011454617) (lf 69823216705591) (lf 9076870067985174806694) (lf 3178789))) (node (node (node (lf 9887797112474236461060) (lf 3391845) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 5436448781) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 1474612) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 5839167513) (lf 8389615675)) (node (lf 2214846491) (lf 68723839311931) (lf 17248821457) (lf 3260675)) (node (lf 12013887651) (lf 140200551833775) (lf 15638241481) (lf 3375413))) (node (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 1794259) (lf 208915598884972)) (node (lf 12819095707) (lf 68723570745373) (lf 59930430971973) (lf 3195149)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 62129722712165) (lf 3277119))))) (node (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (lf 12148056197) (lf 55530236715013) (lf 68727060930661)) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 1835104) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 15101288661) (lf 208915598770236)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 13134550210374361710628) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (lf 15503646887) (lf 954875284611965060) (lf 139104396091621)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 12470404365078758055954) (lf 2023651)) (node (lf 50031738724379) (lf 1581239) (lf 1135030266031145164) (lf 141304358756543)) (node (lf 106113677910173) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3326235))) (node (node (node (lf 13490069641) (lf 3490139) (lf 13490069641) (lf 13490069641)) (lf 102816082665643) (lf 1044949476249747592) (lf 69826572574827)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 52232641470487) (lf 7986667575)) (node (lf 88521223397517) (lf 102816351084699) (lf 140202833862815) (lf 141304224686273)) (node (lf 1335331) (lf 106115691405487) (lf 62129454227529) (lf 3260711))) (node (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (lf 90671650296583557193433100) (lf 1712333) (lf 140203773485231)) (node (node (lf 99516339626117) (lf 139650191573046) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 6510256153) (lf 8255135803)) (node (lf 4228112411) (lf 68723570860077) (lf 6778806307) (lf 3416479)) (node (lf 55528357404707) (lf 1581121) (lf 7449960491) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 11953868503918762827780) (lf 68727060930605)) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 132506252353737) (lf 1007735)) (node (node (lf 963870386419851410) (lf 139653278580836) (lf 963870386419851410) (lf 963870386419851410)) (lf 30239992635415) (lf 14698586269) (lf 16980484285)) (node (lf 35736342749209) (lf 139100906021021) (lf 130307497435301) (lf 3358995))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (lf 1908903) (lf 56630687899719) (lf 139104396091565)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 14698602707) (lf 2056403)) (node (lf 102814874558611) (lf 1581209) (lf 1826911) (lf 9445881521099734106302)) (node (lf 88521223381137) (lf 35738356211759) (lf 131407143526567) (lf 3490077))) (node (node (node (lf 15944059559941) (lf 3293535) (lf 15944059559941) (lf 15944059559941)) (lf 129205167038635) (lf 181426532859980) (lf 69826438324327)) (node (node (lf 29139004465157) (lf 1409068) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 999917328870719638) (lf 16577781975)) (node (lf 10537361549) (lf 9224227824150619963546) (lf 1144037465621479582) (lf 1157564758318907584)) (node (lf 2886000675) (lf 140200686117039) (lf 128108608659657) (lf 3309867))) (node (node (node (lf 918820095555379332) (lf 3228009) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 13758931085) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 1794139) (lf 16980598971)) (node (lf 6375858207) (lf 68723839311925) (lf 15369789603) (lf 3547567)) (node (lf 55528357404677) (lf 1441187619047702576) (lf 16846266603) (lf 3473719)))) (node (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (lf 56628540137507) (lf 112713432342661) (lf 68726792233005)) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1008921229187940496) (lf 1007715)) (node (node (lf 2214797335) (lf 2080894) (lf 2214797335) (lf 2214797335)) (lf 11437512784544503578646) (lf 15101239453) (lf 14093884496544902529086)) (node (lf 35736342732817) (lf 103915996946589) (lf 1062975421309026468) (lf 3227927))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 40133852274697) (lf 40133852274697)) (lf 1908913) (lf 15436677319) (lf 130307497500845)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 1744981) (lf 1728691)) (node (lf 981871590655615122) (lf 94905178124558541550665770) (lf 12913153249393756520478) (lf 9408965512754617893054)) (node (lf 123705863938193) (lf 69823350956063) (lf 8781695141208057757862) (lf 3244321))) (node (node (node (lf 24740957888517) (lf 3490145) (lf 24740957888517) (lf 24740957888517)) (lf 837765199746654370) (lf 15705260236) (lf 13503584177088541540398)) (node (node (lf 86321931657363) (lf 105565196386356) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 12684861581) (lf 35738222026805) (lf 15101321425) (lf 3195139)) (node (lf 15235063971) (lf 140200551866551) (lf 15638257865) (lf 3178801))) (node (node (node (lf 148437157003280) (lf 3309933) (lf 148437157003280) (lf 148437157003280)) (lf 6936768500368374268044) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 8255135771) (lf 16846250171)) (node (lf 12819112095) (lf 33538661785629) (lf 1053968771944571042) (lf 3227913)) (node (lf 12148056227) (lf 12953575585) (lf 15772442795) (lf 3440955)))) (node (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (lf 11745419427) (lf 125908377247941) (lf 132507057873069)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 6107603027) (lf 811059)) (node (lf 720660063086346376) (lf 12282290327) (lf 16980287693) (lf 115457101795695841518534718)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 61029808365607) (lf 3522841))) (node (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 128107132035271) (lf 9298240007368015970476)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 14295802005) (lf 8523800663)) (node (lf 10478020867438799962132) (lf 94905178124557991190806554) (lf 123710025195735) (lf 141304358904033)) (node (lf 123708011454609) (lf 69823216705583) (lf 1908841) (lf 3195173))) (node (node (node (lf 9887797121270329483268) (lf 3424613) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055131661) (lf 5167947789) (lf 140203907735783)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 6510272585) (lf 8523833451)) (node (lf 2214846487) (lf 33539064504365) (lf 15101206689) (lf 3285391)) (node (lf 15235113123) (lf 140200551833759) (lf 16175145161) (lf 3391797))) (node (node (node (lf 11678236816) (lf 3408241) (lf 11678236816) (lf 11678236816)) (lf 8707709974640019669132) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 10256777031044749778962) (lf 138552693194836) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1387141674136125476) (lf 2056411) (lf 1711436586065690684)) (node (lf 14966579355) (lf 106115557187757) (lf 59930430971941) (lf 3326221)) (node (lf 125906229436579) (lf 1613893) (lf 68727060930667) (lf 3309887))))) (node (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (lf 15369412773) (lf 55531042086981) (lf 62129722662989)) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 819742003801809042) (lf 139653010145376) (lf 819742003801809042) (lf 819742003801809042)) (lf 846776247694688404) (lf 16980386011) (lf 16980598973)) (node (lf 1318945) (lf 139100906021045) (lf 13134568224772871192612) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652258) (lf 1026932878649892996) (lf 132507057823949)) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 14430150867) (lf 2023635)) (node (lf 10404368998033204142098) (lf 1499289) (lf 1008926177527169180) (lf 140204310388927)) (node (lf 123705863954589) (lf 35738356244527) (lf 108203214782563847118569510) (lf 3375389))) (node (node (node (lf 13490135177) (lf 3211615) (lf 13490135177) (lf 13490135177)) (lf 129204361732267) (lf 1044949476249731208) (lf 69826572574823)) (node (node (lf 29138736029701) (lf 117659287601196) (lf 29138736029701) (lf 29138736029701)) (lf 16174686381) (lf 52232641372183) (lf 17114783975)) (node (lf 103914654638235) (lf 7010609527555859234970) (lf 140202699612375) (lf 141304224555201)) (node (lf 2617548835) (lf 106115691405471) (lf 1621357445551800392) (lf 3309863))) (node (node (node (lf 95118293049477) (lf 3424615) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307651620) (lf 15906513101) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 105565599039546) (lf 117108525670533) (lf 117108525670533)) (lf 3959840803) (lf 5704851481) (lf 17114833147)) (node (lf 6375596059) (lf 68723570860061) (lf 7181492323) (lf 3449251)) (node (lf 55528894275619) (lf 35738356260913) (lf 109412288176133265261609002) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (lf 125905692565637) (lf 11953940561512800755716) (lf 62129722466349)) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468971) (lf 123709085524113) (lf 974947)) (node (node (lf 1253401) (lf 1884262) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 16980336797) (lf 1153060609606910140)) (node (lf 53330676293663) (lf 106115557073053) (lf 1062977070778040516) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450149) (lf 179226167279687) (lf 132507057627309)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 14430134419) (lf 2056371)) (node (lf 120409073885339) (lf 105565331554456) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 106113677893785) (lf 35738356211743) (lf 131407143297191) (lf 3522845))) (node (node (node (lf 24740152582149) (lf 3318163) (lf 24740152582149) (lf 24740152582149)) (lf 102816082649251) (lf 1794253) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 138550008840236) (lf 46732801187861) (lf 46732801187861)) (lf 12953460881) (lf 1108007568553951382) (lf 16577781943)) (node (lf 12684861595) (lf 9224218816401005428890) (lf 1843297) (lf 1157563658807279808)) (node (lf 6644097059) (lf 140200686117023) (lf 15638257893) (lf 3391789))) (node (node (node (lf 253969) (lf 3342697) (lf 253969) (lf 253969)) (lf 130304812884139) (lf 1941709) (lf 62129856913457)) (node (node (lf 1237015) (lf 1572928) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 8255168603) (lf 17114816747)) (node (lf 86441664369572614550798358) (lf 35738221912093) (lf 15772475619) (lf 3383707)) (node (lf 55528894275589) (lf 1441187619047702560) (lf 15906726059) (lf 3522871)))) (node (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 125908377215173) (lf 110016382146554406048989228)) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 1080987069898653840) (lf 1007699)) (node (lf 1677910025) (lf 11437512780695877238806) (lf 16980385997) (lf 14093884496544902398014)) (node (lf 53330676293661) (lf 139100905971885) (lf 1062977070777794724) (lf 3277079))) (node (node (node (lf 1188989885118226436) (lf 3391829) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1908873) (lf 15436792007) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 102265050841116) (lf 15944596496403) (lf 15944596496403)) (lf 11879702701) (lf 5704933445) (lf 1126035161941164210)) (node (lf 981886983818403986) (lf 94905178124558541550665754) (lf 12913288357932669026334) (lf 141304359002353)) (node (lf 123708011454621) (lf 34638576148527) (lf 9076843046387410583718) (lf 3359011))) (node (node (node (lf 42334217674757) (lf 3514795) (lf 42334217674757) (lf 42334217674757)) (lf 1053937981860438178) (lf 1679437) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 6510272597) (lf 8389615723)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 17248821471) (lf 3227907)) (node (lf 11476983971) (lf 140200551866543) (lf 132506789388489) (lf 3244337))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 62127843418129) (lf 13577312605488510795824)) (node (node (lf 30238650327059) (lf 1638472) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 12765696389844703002650) (lf 16846119099)) (node (lf 14966595743) (lf 68723570810925) (lf 1876069) (lf 3326217)) (node (lf 15369281699) (lf 17248559295) (lf 9224444023324234498218) (lf 3522875)))) (node (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (lf 15503515811) (lf 125907840311429) (lf 139104127639781)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 5704933395) (lf 679987)) (node (lf 1269787) (lf 9076653868811560468630) (lf 14295867549) (lf 141304358985919)) (node (lf 53330676293649) (lf 9298010295745849426076) (lf 61029808136231) (lf 3195163))) (node (node (node (lf 13490004101) (lf 3211609) (lf 13490004101) (lf 13490004101)) (lf 32438613270563) (lf 1044949476249747652) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 131951865233436) (lf 46732801122323) (lf 46732801122323)) (lf 16174686383) (lf 117112082825364) (lf 8523800631)) (node (lf 10478020867438799962124) (lf 105016045559987) (lf 140202833862875) (lf 141304358904001)) (node (lf 7084274890716363292816) (lf 69823216705567) (lf 62129454243941) (lf 3227941))) (node (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (lf 59926672416811) (lf 7315496973) (lf 132507192058031)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 6510272537) (lf 8523833435)) (node (lf 4228128799) (lf 33539064504349) (lf 1153045214564843680) (lf 3293443)) (node (lf 8338730055520019054755) (lf 7084410014100092207262) (lf 1080992019110461640) (lf 3424565))) (node (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 12396644407632368042000) (lf 141303419363561)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125460) (lf 1794203) (lf 208915598884924)) (node (lf 12819095703) (lf 106115557187741) (lf 59930162274341) (lf 3162383)) (node (lf 12148121765) (lf 46734412161093) (lf 62129722712109) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119421f476794e20b3e3b382fc857b0b3c15e43dd87b60f7403e4aa3891e157a550c0b505fd1cce07781848e631ccc3518730953f12342a0855e95272a4c2c34a9d8bae163a54dca9505fd2a6607784ce952f15a45404a958fbe285437f4a9387fa111a548c0ef0a5a133a547c5f304ad2a361048590951707cc1248274951309240ef4a8785b60d841814a858daa1c5a541c88f0ea2000a408c88b10211dd6445877495031b1c32e85b094fb0b640618a7c94ff11c40364827904e113253ec2ff12df25bc08c4a7b85d20e0c1834a7985b60d5417f4a7785b20c5a53ac361138d29ce35a84be94e31a6434e87030fce160a537c047088529b616c8a4094c303cc078893c949b0d6c526494d86c225324e1c40314c1217e4bf8678859303d43628314857310b42d242b385920ae403e41b5856606d403a47e79386217a3cec6050df91e6e446879a8edb1db43ce47818f0201d23b7c7e70ede20041f74a6b8ac21682534c93b0605299e106830694cb172c2c84a6386b2298a410c8210899298e0c883ee94c315842c04a5f880617142c44a5d8dce245252dc2ad07e5296635585db0b21295e2e7859090470b44345475d889a1d744114a5580d609fa524c56b12591da620d85928ecf1f7c3f087670ed2226442f8a4894a70e2c126827c945f15a42e78a2e92d706a44b54a518ad21b3421885cd0b6d293e156860d1499279e4f386fc949b1b6c1d286fd149725141f64a498b061a5437e4a478e1e11a44f54a45833a261437e4a4381960c1241ec8a3107929061bb82fc947f02b427f8134947b01d41e1878510ee1fea51dc177012a01f23c7c00301a61d44447878e947315a420b85cd0b2528de10484210b2528d629e84ad099528ce0c383ee94630ec41f6496d92da1fc2517c1f70b21228645088a30fb528b615f807c94571864514c56b0b1d289e07184be944b00f420c844293a71aac396481d8dce274a16ac5dd0d150b0616a82c100f9203e207881d111e203a3a9c753103a1132511c2db06aa0bf2510c315062603e410b8a1f842a24f250ec2b108fa19e250dc4370baa10ca50cc6d50df9285e4a886fc942b223444c41c38862260c35885b68383070403b81c28e3705f4280854c8e331c6c346871894271b8419a4a118d261a6438b4a0f8d2a1a642c28a0d92760bf24e2c661057e1a2241dc76b06061a6434f86ff0972226441cc88d10711dae3ef87e30ece1dac44c883b1389282e35f83bb0629282634c86fe87a30f4403e812b07a60d2a1e8c24507a1281e20b858e940b127425c4a0388621352500c56d0b21207e40f844c93ff0b841d2833693fb0e0c1a543d187a20d223d6c76b0f5927461aa89d093f70f5c1ec807c93f31ce44fbc5410d921cba4fac249069d26ee1e289ba93e714c438b49f186960d3c4f0c17513c127be15b807c93db038408e49eb8dd21bac22a49e989e2154a4f3c71712fa224a4f2c3cd079e01f24f1c9991161233e1b4836d119d278614d807c93bf15a42c749dd8c6616423d4c8970f51276e4d0830493b317e434249d78c4a16424eac2c70c5a1a2a4e9c65d0e591f7618287658eca1f7240cc877103127461d283ea939f1bcc1a8498388621b3426847658eca260a4e6c6d51397184c37e49c981ae12ac25f49c78db61bfa4e2c4b90d2e1bfa4e1c8811135270620b8592937f0b6418049bd927616124ddc3c700f926e614a817500f91ebe3b687ae8fa322043e842bd857a01f242dc89710b526de42d876510fa19e24dac62d0e1d26ce222844308c610a24d8c3790285265e358856d132e12fa4d7c541135b1b2426749ab86f21c0a4d4c793134f22443cf47cf912e1f3a4d2c6330e1d268e10185db0471268648f8802933f22443e5499d891a11124cdc32b11b5266619688ee932f035c0054995895602ca4c9c4170bb6110a42ec88d10b926461688682931f166c38a498d85a21a222cec59d0e291f1643b87c4931705f409a498980ea11343c089879122207a4c2c94507e5215642b88549307200c1f94981894e13424bfc89510f925ce4b988a090cf223443347ef8eda1fba4bec8a3114125ee37686b692f312ac35b49778ad2173c2d9497582f202bc08348a7894e133a3f5c8a7111a1faa4b9c8a310011f963b687e492e3129c265496f8fba225c3cc48838d421bfc441896d9146224a4b5c1b900f925a63b7849912cf220c350496580ea00dc3bf888f0ee1258e07483068f13018c13f476380ea1d8c3c4496180c6026a4afc37712bb07ac17e495b83ae089a4acc629041a16424abc6290b2125560ce83ee92a70b6c38182ff12a3249444c494f8ed620ea4a6c2db05fd252e13f827b03a609624a3c19d128d25264a283ee928f0fbc37f89459006225644b8894928712c435b48639146218a4a0c801127f228c3f341d583aa15d249ec00300ea1d5444887808eb3000c3abc7590ead24ee3f089399102217a49bc2d905fd202e3b6880a926b142c499c51d08a924c60778314925f0f2c1ea839c906f225c41b492d8a0e145c22a492b80ee01e41ef4929800611343ab888b1041249e40282d905fa24963b387de92471b6c37e492189260b4c344476180061d8c3b0491f912e1f7248ec2c70d05246e03a82b5036b1dfc44787d4834f06d40d3807c9233085c32485a286af23ac466891106ae0e9448bc2ad07d9) (q (ReplayFast.packedGroup 6 0xd241bf8134970f1ee444c4b85875e2e0e0c783ee97030a7c150872c96fb0a645be430183de0c0256fc2f515bd2dfe17b812d06952dee35f80cf16f52df60eb8256945b0b4c5164b7b86d60ec443b4b7985b20ec418a4b77827a050c0b2805d0ef61e025bac48d088d1fb641287ec96e702c4086483588d220d25b8c4a1094624a25b7c25303bd2db617882f300152dae17182e50ea92da620b8b630b252d9e2a0897096cb1bd439e83d50d962b2a5b1c6b1097d26164c2870496c328644bf867496bf24e444d86fc96bb1bf45adc95105f92d662b6895896af1e944134b55820612bc4c14b53872a036418343b985da0bac00541898242062409e43b787720edc3af44b189620bb435b445988b220825a8c52d150900a6014800a969b0ea45a683ee969f1b6c1b386fe969b056c19b4b2185c203cc5904b4b8cb21bbc3954b49933e1e0246ac35b06c2235243ac3bb0e29185e30b844d10e92d1e0cc83f292132424481873d12192d162b485cd0b212d0e25686b694071b345014b4183321d7a59fc067005d2cf60c683ee96430ee418a458996421624303880c967719045764b398c6e115259bc63108a92cd616d8af896670e8c3964b3186b22cbe0cb83ee965b1d543e04b2b831a0ea41f747c5819629e20afc15f02c21c5a1dfc6e10a660efa3d1c6e1077a192c38a458996421624203880c824f1b8435f83a505c20fbc400893f0fe225f4505831314260cdc59287170e2a03c40798291039a13c4093821b0f8a1e8a594c0cb162f0d5458b4b278c0e2082592c3ab16152c8e32386bb0e252c862fd85630b050efe1df8716953b104c54e4b1f8d7a240258ec9a105f92c6e1d58a62962f29e41d58b168ecb29e41aa8764963329e41aa819d162f26841f74b0d961a134258ac8250fc12c4e1d983b50ebd2c4637083ab13e52c3e0ce819111792c36082854d09952c2e3708b049613106c2c74b07880616124f9c6bd13e52c1635d86470e292c0e0778310867b01d43c287cd0f46090c093833c960314bc299898895ff1a6c3c140a9893e03c40544afd919618ac22a4afb81ca03640054af981960bfa57bc60914bd2bd626684d10e421ac42d84af388ea2622578c5e5151f000c3e682429353049c4d480fc95071ac42654a15847a24f24e7c2ad0cf1258635f831291471b1c33185b0912f065c09e489182f202bc086488f8712018c13a488d855217f44c4488b84260c5c0778889845604723c4c3890f11221e3b18850910b198c2b785f6910309244b0845490ff0bdc50a845490ef0b6441982ff10e7247c3f44871899a133c366843490db15ac35b486985de0f544e7485785ee0bd4005484f85ba0b7c3ac484d85de0f543798348807300e404d48458a5e14c4413875d0f0e1d842b28966826713fc37b813310870bd41a748358d5a12fa419c2d906291ffe16c831282671bdc005813305ee0d3a2dac5b50d4a16e2099c13300151eee54187590f76208430881f087a30e241e847c98ffe1f223d2c7ff0f491df63ff877c8eef1ffc3bb444d909e113203ac84f00e9000e42780029063213c426475b90ee1d6a252c88b0949207e445886c8f87222c3e147bf91161efa3cac88b0f291e464458790902f222c40b480d9122207a3aac8910ea91dee448877a8eff223c3bf41d1901a07423e9c80d0fa51ee644687b88f6f225c3db47f3912e1fca3c6c8570f19118642b8460811f215c04747b191021ec2414c88110fd2096440886889ef228c27b478391461e0a0b7c8a302dd02a645180a88d43222435047b9910e1a823dbc8850d41179e43885e68f6321cc2f344f7908613da3c6c84509ed129641884a48f1720d4252478790661292230c82908c11136412844c83a31ee40e847838f6e07420b7c7b102dd02a63c680a8811f1e2c04740758f0e01d23bfc77f00e91d7e3c1807480071d7c001475b8eb6000a510c6c114410f4617783d0949f0dc452741c38d9a070a48cc6c31231294e3118a5294170b84505495b8532256a51fc29d151d052e0a58a3e95df191c2b085a295db1b3421885b094df10c45374aeb8f2e1e163c28074930f14d42268987108d1d563aa800295d322844a64ae78fe6225c4524ae5849609da3fbc80d0fed1fc645187f0937302544dc49ef858a27ba571c6ab0b652b8634e85828ea3000c0f88751111e1eea4b3c8a312cd0aee16682bb00f92b7e124834892c31bd41a440438086258256ec2c500f91d5e09380030eae1e8256dc4cf0d6216ca3e5c52d09951e7e448879f0f96049c000824295b313f427c872e95af11bc238827a95ab1bfc569c95106092b462a08734959f0bbc1c48a14959b0bbc50ac6f5049a0d223efca150fbd2b2e32c872c959311942378686958f18a42cb4ac58dea17a42f78ac50e5907660ec86b6958b1aa41a44ac38bb21a2a3d9c0750efe223c3d94ac18c52080c2cb4abf8cc61cb2353c379019e2a6a269c1010a86133626686a709a52af636a86fe8f7b22443de49d38d9a10c4269480f901e11323c2c8770f090d3632e89d315010d1e1a686af068d285650a8a74957713f427f834a92c312444b04ab980c6055a55bc5d10cba1a22295c1390a552ad6022809a9567196430e8686956310c42654aaf81fe133a556c5f90b2d2aae36a8a9495531a24345846f154f17a422a4aa589f613e42654a7188d2) (ReplayFast.packedGroup 6 0x26de2e28479136d32fe1b482d9197b312c0f58a0c99770dc44c24cb786e22ee44a289cc95cb268449b431986321a4c188488191321a7442e858284e70e24124827311020bd465b812b069e11bc5724cb98d3a1a3c1894a91927e25f45bc8a910e2d27d606588b091030e24124827303e609f2139c00713ea0e24035827311012a2610f8a889087092400389f50712210c440834700d604ac65bc9ef151532d613d82750bf207842c1488f9216244430289129087223c14a884302f62b72659c6d513e5210e124800713ea0e244218c158a3e1152139c249000e27d41c482f500d6018c22a89bb13f615cc42186f502f60f441f08c15054609cc2fb488f8492001c4fa838905ea07cc545888f00d611542b98843182a05ec03e4cb18832039c25f4c0f981e0bfa657c0c303221f72656c46f0e1d32ae48a89050e7a2442654c3bb12c1329e48f8895194b282417f4ca3819a213a4fac389025e1bdc42b89f499431a242338682993f0a6c13a4c9d83d2213a64dc253108532660f58305185724946154c978c3219643434c9585a20fea649c29d068d3246033827e95971bbc5654a8786ee184c0f58a8690871bd44214c8f8c321642543c6db142e2a1a646c2310d05322e122827499131bdc097834a990f186c3874aaf895e2aba5e5c36d1795321630887048f671ecc0d04c8387460e943978c818de623aa544c2f50ae207cc5444b798d7e2de263fc24d0c3a195c2fb4c7d8dea17bc1a84c638d62163a623cb630b1d2f16503841716c502ee39e8c62815302ec0544b6f8ae62dba3eac2b117890f9e1f387d4973f0dac5cf4af58d8e2bd212cc00704b12c363688b0c91030bd44404bfd8c5e2ff21a6c6c7069902a617280a8912f0dcc44b41fb8c4207ea4e1c5c113852fe63648bf894cb15a45324b6f85ea2dba5a9c2ed16a52a763138a9c95fb2ce457e4c178da2311a600c5d118012ce63118b38910b1bbc44248a38ade228a572c6f5182d07ee0fd8ae498f71a8c352829b054617da63cc3ed07e60e9c0cf875e98ef09341a74c75882e12fa639c19d18e30ab44c24c6f8c461c3a3b7c76f0ffd31b64a8870498d71414634c51108a9319e20281ef0b09319600885848a6f214429b4c638926157c04a8aa898c323ec2538900971315842e0858282f30d440bc8b8898bf176c62ec4e911ed316e073800a98b3137c4804c57820612bc2674c558bb6163a629c4171453176c5144c51884216542b589349717173c5c54c4f8c3e1c3a626c6b50995312e0f58609184d31262b8821f0b65311e257810309a92c1e2e08561160d31162e085610571190e20084051251179e32182410bcd0e66373872f0e560a8c334845108a617a438783990a4d29a630481eb14d2309a621c05f02ad310634686fc987f28dc2b58c3d8a3e30ee2868454977f12fc1fe8bbf0b0130e625f8469084d30a6057886896bf18145af8c28986f17cc1a84c3583c61d62084c60d143102be05781088c9f1aec1d9864f0e2930ce2df860516c130c637682e9070e0d2a617c371139930b623584288fcf18143f38c2896170eec5854c2b91322732614c605184f15842df85828b4715842df85a2984b1b2c36889150a622402084c1790211308e29f86f10e5d00860108428915b13944564c218412307e0fb800a93fb0ba44fe4c1d923e225460782fc8e271a5c3894c1b8c3e2cda60cc62b0c3611522dcc6cd0baa10c42dc4c178dee115260ac29b053e077a5a1c6f10d922d0a609c39512c5304636b86010df91a6e34d8580981f1a6437e4c0d8a821b242654c0b85120a142d1481d8e6e1b1c40e4c0983ce07bc4278755017a0bfa603c2fd0d3a1612602c1e70eb1300e0f582b49803195c2b78aec97ff195c2b785b297fb0b1c52a4bfb891a1a2254bc5cb152d2fe62a0873d0e552fde32e86c70e56060c3964bf58bba1a225f9c5dd15512fc616c82fc97df1f945e44bed8fd224fc44a880107de1f561d683af0fa9223636b86030df91f563bf87d50dfe1c1436b86d9111a262430a82b497d706741f94be98c0a28623f3c7e714312f9e16c86d517a20b225f2ca8512e625525f1c2b1111b182c4464be18d1a1bfa5efc181020d1fb63f685a497bb150426584cd0d5a12bc083817f0e5d2bd62188af497b71c543f5831897b302ec064875497af1b6437f4bd58c161c125e9c6d517a31fa45e7c8950dfd2f361f683f3170a0eb40cf898892df25bc1824bcb860a0bf4063884e97931e043af8755109e02e417f4ae195c20bf242fc85f0e092f1e1d983b513112f0e2fe8bc2978b0aa4446898917871b5c37e42598402019c13f82750bde09625e0c803112a1c12535c5bf0d76191c5354aef8b7e2bba5dfc7e70e092ef650c83b112912eee1fe858097730dc41f64bb78156041a5cecb9d12a92ed658286950b412e8e5d1858e97671dfc3bc805a975b1b745d64bb187660aa41f84b278bf62c9a5d7c405109d2eb636f898897571b7c3894ba98832289a579c47d15e52e9e34d8586974b1a2c34082970cd52e8e01684249743065c2a94b9f832e033c1f98b9d93420bfa5cdc6090ce92e66320872a972f17a43964b958dd21c3a5c9c0cb10ed2e464b387da948f18943878a470d56163a5c7c4690b2d2e360fd820f00152e2e2b485b693af03bc296887092ff17644eb47018e0225fc33b4b8986a2))) (q (q (ReplayFast.packedGroup 6 0x49420385e11311039e3498d69056a25e418e89151a76244c07388fb18fe2be2073cd61096a129c0738d209a971cc449083dc9a770ad46b486910d26144c28b88fb01962be43f1894f1a72187c2b584e7097223dc1fe8c549a271b9c39c872a92f325e417d810f065d20d625a8c61120215044d68a37001602c405586b716861bbc41a8454943716ec50d85b292f3352c6b68d6912f223ec15a86b91a262b8e26d890092f3244c4bc84b5056a1a4c69d82ff124a226457185d30b9e35dc4884ae3844a1ae46aa890b1a5e244432e8ae317f135562538d751aa925e648989791af723dc6bcc4e1120125e615a831d0d26345417f8925113225e46bac6ef0de231a24bcc6b91aea25e46bbcd2f121535d62ea854f122232ac32e848d17ee24844e2807c9ae7198c22a4a838baa10c454185b69adb0ad435c8d6d0a262d546b8ccfd11f535b64808d6d1adf136c47d4d6d8a260ad262dc4e111ed036e06d8c5a9ad335a44778d6b86da244a6b4c2b511de239e1b588cf8a36230245cc2fb119d22de45c836b06aa22da45cc8e706be22e215ac2b51acf33cc4824b0387462c0a6b2c50f0a4611526b1c95f0c26285a6abc61f0b290ad615a8d570fb3243c36187d89ac32404360890e9ab70e8c39a4d598bf218342c88b5d8406233254dc35306f20d841bb88c111d6233437983c915122dfc161800b0402019c13a824d1879255e48086c50fb30c9447142f187aa0bbc18f42b59a9623bc48282f11ab23174336836d033a1a3434986b916ba242c54d80c7018602e44608957124a0bf44af81e700061f6437f889f113a202c42a8beb07de0e8c14382b5011a147c286855308aa14b437786590e692a6e1b6868d0d262a6a6accd57121e23bc48282f106da356405a8d5b18b9357e3788d5d9a8a164a6adc91118b2129c1b686f90d1e2d74485888f0b7e2efa6acc6f90d1a1a4c17f892511321bf44478b5d18b9355e6a5890518b231746a9c4a70d7210c42ea84cb1146151c6a8ca7108a90bc648289131a961b9c6a8890f0d82240425a88ef05e2354c48887370d721b0c4718d3318ba0b4c347869300521774022849112163434345844713aa0bfc2fc83fd119a1f840f589390b0d354e25a890f05e2241436086c31226067418e86931a1a0bfc3f189250f5a215440283f319ca0fbc1548913096a33dc28e850b027a11540b285e1147a1d8c092885115e714ec57985529aa3244c4828d4b0d7235446a98c5c9aab173c2b48a3716da1ada6a9c4a708621754499c4cb1146151c4994d5198b224126a7c1eb055a33ea6a6c38d069525e62ea8569147228dc6108b6d12f1352e18e89149a9315044d6874113ee0f2c1e78107016214144368c689a8f10c45ee4d45883a11526a1c56d0d6d210e20e86350b2d039e5ae841706f20d841bb84bf118223ac46680e701b6210c0054d418a3a142c32c84549a7f32b428584549a7b19745fc4d218d72243c21a86c1120231846904d3b9a2a23ea69cc50708a934de32e85d10d0121361a9836b06d20d5446088cd11d6148c287863308aa0934426888511c61b0c4874d358de60bbc35b4b5d896a1a34349841716ba243c3608c61097e02d454d4b5d8d1a1a4c2e685691472281c0f085f916b90bc61b58cf680531ae425384171a6a12fc28e850b121e115460d86c30ad621b4471859505e20bcc0144d358b9a15a4503850b183534ce1ee872f0e5a1524698c66100f908ae11584449a5f1a343ce4d2d8ad2080c2c94d2b855a2faa694c65d0b65349e14589889a4b0e6c4d24d238d1a2f3a690c541099512ee35884bb0b292f7e5ef84ca92af1a344ab4c7f8d1a2a524abc8990dfd23c62b78c7f05f21ada46ac2030ad2255a467c8eb06aa235447848c5919e23c41bb88c49a3f2aec22a4d1d8a4224d412688b29a37079c3dd4d1989ce23ea68bc8f7161b13a4482431d8d721aec48786bd12021afc471831d16aa23dc2738b0d12261afc471832511de0db418e869311f6345455582fe9a2b030c688c51511810c7648286bf11c61af448086bb121e1c4435c84e511f6241427488f70baa0c72586c6bf11c61aec48786bd12021ae45868d111a272d5467e4d019a0a23325aac2250baa2d542188a350b6e15bc2b884551a02002a688cb0d1a1f13944824b0d91f6144c48286bd11f61afc35c87110d761be42748b0c9a1b030c6764d0b92a2332a684cc010ba210c44b88a7109f21152586c913096a144c5864d0795560bf267ac56f0dea31fa18eccf50862260418e85b69a0b145c28384550dd231ba681c8991995340620a8485087d33fe20d800a99fb139c47b4b0d921e24044718c6111f62c3447b4cfb8d262c7658e83f299f3243c48088f714a2242a67bccef11f533ae1d58cea99eb1ac4586c43112e213e45864cf389ca23ea678c36d06d633be4898ced8a422302675c35507dd33a601d802e99cf1f0c589491786d2245a672c19f19c70ac41f94ce181ea2e4a66fc3a315bd328e65183048acb15943c14cdd83fe29ea66dc1ff04ed33661d28b30965f0dac5974cd7841a29ea66aca830b75334e0cf876299a307fc6094c9184023242667c201199b008c13f4ca985c232a25eec6c917b9332e1b68a189993027c18b4cc7855626224b0c2d907622582662c80d054e0aac3c04cc38fca288a506ca0d0b05330651889451431) (ReplayFast.packedGroup 6 0x202c6a58b8519ca1e043de8d210d261f9417f8019112624fc2bb804315361ae412d8d610a8e12b464184cf01de07c40e3831080532a6c37380430fb2238c36289010d86243c35c80291222197440e872b0a8e30640ed88fb09c623dc2188c010ba235420edc6e70e1e129c49a856f110a11ac35b829b03b60d0412a40298846010c3ec88e30d86243c4778a9b0d7200a448589a1119a11ac49a88fb0d2217366b288c088d71b9c3318623110a34ec396872b048e060c1ef402991de108c3ec88e30d8a2404361890f15361a4c2b4802911f611ac46682ad173e23042e685cf0a1e306c4ef8a8d0a4610922e6c4310b9a228c6b2446b91de2a6c373804304b6349434888c080531f6447186c3121e15a44778a9b0dce108c02186c512021ae42908029118223dc0cb84790b9e277446682ad19f60fcc0f088070b2220a42fc8c1b0cee151c5cc44238fb2238c36289010d86243c4778a9b06da0dac1b4835519e2244c46088cd11d623ec581884c808711ac48587d911c61b144778a9b0e221a4c021890519561ce439e8913111e0db4697889f11321f9442e82ff016a108c47888f688471f6447186c3121e175421148f18d1e17142c083fd080623ec63084be88472a6c021890508d61f6447186c512021b0c48780bb11621ae421880471aa629bc51a88a31366105422a404388d6242c3ec88e30d8a2404361890f11de02ec4588a9b12ae010c39b8a51084624444d088cd040207cc67f800a80872a6c3ec88e30d86243c4ab846b12161a3434989130086358c46640438fb2238c361890f0a9e1d3c2e98a9b0cba244c3628901017622c43468693058e23c435384e3118223dc57a80430b722cfe080822300f923c63ec88e30d86243c2a7874f1536197448986c51202255c23588ef05f61a3434986b911f6318469186ff1006227c3f282ff016a342461c8005000e2cfc37788f0967f12fc2348c3d08aa23043788547032e1cd41d183ee88472a6c3ec88e30d86243c362890112ae11ac48588ef017622c439b891114a212d44d088cd0d222c0c59f88c10baa148c67f842293431a3c34981eb0c12353c15682fd031e067c0cb87e1124a1f4449c880504da161c6a589a0967f294425a8a9b0e6e24443ec88e30d86243c362890112ae11ac47780bb1162096c58186911182359429186630ade33fc576842388462cfa67fc0ff095e260c41a46918d221a4c0cb8b9f019e0ac415482ff0fc624943d6894f100a050c25c83ef08ba005c5bb4b3f9aca2214125800b0076037c59f4b038d7218dc31184550a8e12b426584311069294654d873712221f6447186c3121e255c235890b11de1a3434988fb0a4223040cb8d4f119a1c2452888eb074a0fbc40087f1066a08ec442893494a334ec49a495791de0db41b5836906aa244c46088cd11d61c24426cd3b1ac920d627188f688d723bc426891306da2a6c3ec88e30d86243c36289010b9e15a4388868d0d261ae44ab8905195615046ac86fd113e202c3f28bf103c216442c9846b106a23ec35388c10a12358422a88cd0dde198c6ad8916906b173c2b48835043e31ac33185b292af23bc426891306da2a6c05d88b10fb2238c361890f0d8a2404528868d0d261ae42a7874f0dfe1974449889f12ee24fc3f2821317e2078453286270c3211543788547095a1cd45818870909b255c54d8737122223bc3ec88e30d86243c2b485cf13ba23341568739120a213434988fb173e23046b48803123e33fc5f84d698ad2173c4ee88cd0e6e24443738357122e0e341d18b7f0e1228bc546800a92af2a6c39b891111de1f6447186c3121e15a42e789dd119a0ab439c89050a4223044ab8cff83c21c242c849dd84062772528c5cf0862011c5288af50886087c07f8cfe9ac318d431084549aab0e944754d4b875a0aa41f64d49835a01f269dc24d110934863468693152a0bf268ac38b0e1d31fe001887897f7135c47d49a188ba005c5d94043835a010a04cc0990d0523e62ca86350c42141422a48f593420faa479c8f309ae138c47a48f391f213744794a9b8fb2245435f88e292af0dac0cb8cfa8fb302ec18ec32711610ad628b8d1e81cf151c39740bb81761f6405d82b5063a24543a0810f01ce23ec4ab83251a8e33f2073c0bb056a0c7448a8741021e1a4c35c89570a26150425389131536039c28a88c101860bfc5fd85d30cba24844f2873097f7244c447868d142d039e6ba8d4881770ad418e8d690a9e1a3434980e7121631fc48980bb11f62be4492889909ce34bc47b89111956177424687030bf2184c3458979858e233205dcbfb18fe039c4bc890f0d86238c15a831d122a35842a08d690d7212d42538d21099e345408286610bba01f428280ba97f731fc48980e7121625e448786c311c60ad418e89151ac215046b4854f0d262fec47d8af9124a22642738d2f11ee244465585dd1a952fee63f80e712f2243c36188e3056a0c7448a8d610a8235a435c84b5094e348426781051a2a1cf451685dd17f53456489890b056a1a4c4888d2f113e1f9468a82fe98ff039c4858979121e1b0c47188ef056a0c7448a8d610a8235a4348868d0d261b9c39c851313ee23ec1d183d507b60f740658af911d601fc3ed87e3124a1fc43d6894f100a0cdc19a84e711ee123c2af8187034e145c28383eb118212e422a82830312)) (q (ReplayFast.packedGroup 6 0xda42908353116622dc285851d1a3a24d43118a510e9a0b1c13b827b03e6080453f800b00f201dc1f0887e8d27027c5e245518f021d7c60488f08177078c3aa402f864e02ec01788df11da23f42a8836d0656235a2a8c6d5076226a437f402f805e02ec19388ef1336043c17d84d711c6244c1d885510d26273c45c8a3387122332349c1971a7500be05d832711de238c1d8802f032e34ec4cd402f91c60ec408784d709c6244c460890111ee011c4e788cd13360b641b688b91a0e2af434981e1005e227a4e7c3b106e22af44d4c893113e25f44058a83150900be06f802f101628ca45cc8b912261b5437f88eb077e224a349c69303b51fae2e2860908f2273a05dc8fb11de0cac05d45519a92230205dc8db0176360c1d88d49118213042a88aeb1199154646082d907620c9c0878d2519f6242c4758355077e1f6c4008bf1126e361c1f683ef170a079c05f8755033e15443c082850fd50efe1aa86e105b20ec449f87f112fa2de419b83bf0e2e029427889a895d70ec41b48aeb0fb6200449b8b85017e3612575c36909c60ec4087893f12fa2de457b890b03d62fc43f18925129e20141f683ef170a2bac15582a70aa202fc24f87170972101c5d64af7927e25841098b7901de25f41b488f7008e0ec408785770bb633e457b821517e224dc0f081e9016a02fc11c8755023a1e4c0d180fd145a14cc48886470e3125a616c896915212bae1f68b8505560a9c57580fc9b0f03441804cfb84e633ec005820100ce294c6b24d25840634926a4c1971a9134966b286e90ad634944bf874c9b0b0da43ed8801126e2fc41f680d103c60aac153893c95ef0da41d887db124a24fc4028b7912c22e141f68213042e0a94155875f04721e5410481f701fa027400549b783d6182415689b715ed360e19388e299170adc6454d81832e0dbc1f74d7f85ee1ada4ebc9d70e2d35f62a688709aef224c37f417b869205ec1a74a9187622a426b6c19706e60fba6b4c93f12fa0c544eb8a849ac7065c6844cd5930610c466a4d5b8836165a56dc7e9114a20cc3ff871501de084c3208ada9aa7126c24f80fc82f705ec09a47eb8dc232a43f5871692870bdc4a14cfb8dda0e3406a82f7025a2dfc1a7824d048a33ec0ab806b0a1e11526a8c2f7025a31dc22a4d4f80ce294a6a4c8fb11b634ee1b580cf15cb2b941f74d2f8d5234ba108c1fd0422002a691c97d127e348a697c2d70d6a2a6418a4d238862274c66ac0ef19a93486105830699ab1b3418c831504261a6450887150a5a190466a4c4d8d523132349c0d50d2534261b98d089a2b033c49b4cd3831e334a684c9491579109e01384268d270bdc07f869299ff0bdc3494cfb82ea0f82045c08b0f65328e3198a5083b709cc005402f80ce055c01784ff03b51a4e2578692982f019c1dc4bc58032071c3c74b99855226225a4c89514e92cfe0238992963f23341c58a510c4634fa588c0e30015283634c869514192c0e2b585f696030fbc400880312fa247c50882fc95eb329c4524abf97f62402513c12b144d2ae62eb8bc4953710640174a838aa20fba532c56112150bce0d18d48840b0bcc102464d8e2a193c3268b0094a31bb468a4a278346055a4d9c12d157201f24d2c6250bae16424d0c7f112ce0cdc19d8563074e2d241214957813e1e3a48ec18b032a1d7a478cca305f9228e376870e909b2cc44b98b108e37107c0174205895e040c059871b182d07d60fa820500151f6606e80eb00151ef658f89148d2704b4059446b87222692211c421144d039e37880e6853f328422a42958dde2afa05dc4d7120100a601480bb041f22c41f2899883b711a429240438842083c2ca402980861f6447186c512021b0c48780bb11622a6c35c8029120a0a540ed8910852b150432e8bf906221cc435686f30dde133c4958455020201f414a8ac883b70a7c48586b9153602ec45887d911c61b0c48786c51202010c01489050846244c47781db0a82320c34986051a5e227c44c880b0fca21741f782ff030e02d42af88f111ee2a0c4e9848f167d0a7e35c8a9b017622c43ec88e30d86243c3628901008600a44828423122615043468693053e198c333896b0abe119422a85090a0a230435388fa853f1ae454d80bb11621f6447186c3121e1b144808043005224142a0872b0e621ab437984cf1256040403e829f12ed108e2a08d130cc624b20edc36d06d6233c489402995361f6447186c3121e076c488865d0052244c21180430d2611ac48587bd17c2227c3f2895f119a20762e9891c8f7b1ae454d87d911c61b1448080430d86243c32e83110d1a1a4c2fc86fd113e1f944af8691919a18bc30e845488d71ae454d87d911c61b1448080430d86243c32e83110d1a1bfc44f87e517e2078453283578c4e186422a43118de2151c39541db91de108c01489130fb2238c690866d0d8a2404361890f15361a4c0ed890b111e34bc0f781e7113e226440587e510ba33946a58b8505fe1e0405a875511e202fc47b8d5311f5076e47784230052244c3ec88e31a42078402186c512021b0c4878a9b0d1a1a4c35c85690dfe227c40587e519ca352c5c282ff0f020c440ed8a56862300642b481e10cda23341ab891703c61bcc1d18c830eaa1cb42a385cf017e198c2c98d4511f5076e477802912261f6447184230d1a1b1448086ff113e) (ReplayFast.packedGroup 6 0x2b6e35f8ada907f0a9c57b45ff86d620fa2f3c5ff0bcd29be2ea8a6e95b71b3456d4af786e22bda4b4c02912d1348e35f8d22931f0e246cc48b7805222da3b7c0290edd014e228805281030ddc4c7400f8102003a262c6bd098926ce1c489b2995f1b2c6994b558d9e2d52371c36b195d179e37185e690ef00a443b4b958e862e52670c6c519c12e4e0148b92988b0e246c649f3871627ca360c6c1188935461c48d509a9b1bb46a64be186e62f8246ac5cb11a934d63658d349a5b173c6964833805220ca3ffc0290ffd315e3688c5686231b2418842f18d960bc214ac6c70529109e23684269b2715a44ee4c2b817e2bbe16f82fe80bb005c02e47a18762192e6c188b0898f0ac40cac19507e5112603c8912867b2dac18a41618e321e8434c86df062a131c29a4079922201e41b684490196058461988e282c30cf403c84491856243c1128161199618146c9416198560db436a8893113e25f44058a850e2a0fbc0b0864b15dd112619e807906da1b54580854f063a238c16c86a70c162af219ec3b507660ec403c836d1602153c471833d11621124487822515de332c44785cf0ad23562577c89f10161f9457c8a4315de07bc6c9c4e709b633e2577c2dd15dd0cf61d88d82824f066415883f080f3365c6c98d091496236c6ce88eb06b60c8447182e1024e06340cc8079127e1fc419e8ca9039a284a19ec2e10daa24fc3f8897d14160cdc5098a850e2a1e8c078833c9b3b364c52588cd11b6365c6848d9b83fe2eb453d4d9999120d241268cc58a321152525c371055a292c6624d9791b6365619588b09b270ec446d8d8f8642238a66bc37319ad339e033800a99af236c46688eb175a335a528c62d14a1338e2f5857499330db464c4b418c262d040c68bbc98672aac49b4c2b81960db436a8af516092f8e0c68c2a978f0b6457c4aef909e2f2456a8ce2907f202c3f283ed07de0ac4154883e8fcf191c30286d514321f9c619889305620aa4431897d15de1c540e383b119cd08663e1821896c3066448d4b4181ea0ec436a8cb7185e2f1415588930ebe24fc3e182c906320b8c10d4ad5831a2d02443c3350e03073410d460b8daa224c44f897d10161c5454283ed07de192c0b082b10f65112636a83b3076a11241588b130ec621442fe8be31996224c4be84db0a6a2c8a2fec0cb1b1e2b52224c3b50766032c32386d50bfa11243058ca70e02136c4528477110e2c8a2fec0cb0bfa0664548c78907e517f61da83b31522191c36a8b130ec620bc6c78bc70bfa2f0c5b0889b0b8620a46c8c47f0ced363e06586ff113e22643f2883915f2281400d884e9b1b142428c8d519aa21bd422a4d09832234226c5c9451965339e67382189b1311a42144d8596fe07d26bec0851235359e3678b5515c5355e103897e972b145c283845518322e5234dc69b097135266178613113221744e14b9b855a2e6a692c90f087216f42e085c3121624443a1862504162924546842508a212245d2420b8bb21894524858e83f3082c0fc800a9a3b1d0c36986e111d60e1c3878cfb8a0e3062678c4d9120126762ee899c998f1bf444c885d1386242a662c371021132ce1b986fe92ff29244bf4c338c8e30ca64ec4d911ed1fce00f802b16e9097e279849f025104565dc83ef04be1fa408a8a0a84bf1b543f988951426097c37e48e186422382580cb01120930ae0cc8780867b1794278833c940307f4500447185c223aa1f0c321199e09fc13b80ed08e201b412280ad00ee0f846184c09804e10925edcafb11812eb64668bad11812c0638883e516012f16142828917b52ed6314868a8b5f16bc34249d98daa2004401897d112a1c5437d864113b12eb61398afa95af17743404ac98a6a20c43e3494b95ae11c4564829d1295221e443853496031394580400f801e2eca580c02f11612bde4468cc695d72554573c803112a2af255dc36d0f13329c40143d187a20b343c4464d8c9a2842548c36d1556290a541c7c507562494402891693e332b44f84a7f95f2327452149f38c46093413b49f19576149a4f6c56b0b21273e0178d67116126f609f80bd025126a65c289a8805f00bc48a49a9998a2f324c7c95f0c2631b247ec457090123c6071899691db26f45f8459d8c262ef2262c6d5076224fc4be859d1066131454248df95ce284a45cc6d506da01e42cec2d9076224fc4be89670b3a258245bc3b1127e25f44c78960909b0dac1f683ef1a96022441fc18b0aa11e86323886312fa2ed2017c02f12091e2e2b58d568d2730ac4af402f805e23ba1dfc7610f15014e311838b049a294c13b82c500d900be1958053005e0c9c1df88db096a043c47183b1122633c44808d63196622ac3f287ef0d262fc21dfc8db005e129c260832700a6043c47183b105b233c448986d51ac6230403c893f077e35a45488b7911d6011c35486a301de27b40d68153029227c203cc6d51aed014e19588db005e360c1d88079107e24042988ced032e2134597876f1002200c49f897d0f52247c5bc89f30e3203e407d86dd0dbe0a445808937038e03343aa87590f021e84410812900a604fa41fc0791b060ec4017810f0a4223040cb8b2f0ede2004401893f123e2de407784a7098212d45f88937038e02f406687550a161e4c41f80fd09d6056421c8d7c8d2725845bc8693126d01e6017832706d6)))) (q (q (ReplayFast.packedGroup 6 0x6840f0897e83430224489815d11f601344888d9511b600a438883e5116200bc3a186251492239c2f287db0fc625f44a781a10bae12342c7868b0d020ff414b864112d6157c28d852d1182033c38984b883430224489815d11f601344888d9511b600a438883e5116200bc3a18625149217641058a8d084a1144244868108522e92044c8fb1b2a236c014871107ca22c4017854f06da1b543d0832711c60b643538bcf06da00a440187e9114a28c41f787ff01120a14350403d8bae00f420d8b7482bb23ec02689111b2a236c014871107ca22c401781a1121e174c0ae874307c212342148cfb0d010f866ca88db00521c441f288b1005e23ec026891102ba1d0c0d0890f0ba6242c1f081eb119a18b44ea881d0912195c69c43e19b2a236c45880290e220f9401788fb009a24440ae88e70bca1f6c49f81a1064e238c5bc80ef07621ffc10987e3129e25f448588f708061d0c48785d307e224043668bff0af20f8446080cf097115e624c869710e214b429e85430e3a1154516864119410fc664e88fa87c3365446d88b100521c441f2802f0a36057647d804d1222068448785d31216365446d80290e220f94458802f12260c9c471864503c207ac46682c702ba17e42bc83f111ee011c246899d0b5e08e20aec2d907621b541b68029199633045de88931132022449f897d0ffe2de40ae828507c10fc647d81a1122622c46ca88db064e238c36a836d121e136448086cd07e119161b684d385b2341a214c6571259068648588fb009a24446ca88db00521c441f288b1005e16642b0864512261d0c18e88e311ce068402385dd091a2dd44ea83fd119a07ac5f887db0fc224fc49c8b790b0e03bc2fc8681174a114432d842912d61fcc08e41a18e22365446d88b1005223ec02689110b3215841f2802f11ce23dc21a8d2508061364476890109a628b46ca88db03d623340f381ef00521c441f288b1005e23ec026891111ce0ec42a786cf0fb6200449b8c2b07da0fbc067875901121ed43eb8c0300e60682367c62d0762365446d80290e220f94458802f0e8624fc4be8b7901de133429687190c8215543434645921623ec02689111b2a236c014871107ca22c4017836d0daa0c7447183b10c8a011c2ee899d16ea10ac1fe86cf116e1f6c4498bf10afa332a367c561005223b40f081eb119a0b1c11c82130fda1ffa322cd9511b600a445c849b1202127c24e849905b20ec436a836d1216158447b8d690b82100c6638d490fb623b43008d871a35179618280cf119d1626493891688ef1b541b68d7687e325a46bb43e18f0a01d43cb87c71aa6086c0e787b883f30b8449f87f112fa32a45098715052217942c486510f9221ea093cc4503f1014e3088580809b013401483e1024e014c47587c516521b841aa8a8305b61f6c0c8818d0fe225f450983370f461c5438b84f117c619143cf404d809a236a1f0c127075623aa112c6cf044a0c7a0afc93711c5049e0938a11009a014c087815f005222d428d88ad11b1057e0af812780a603140268711096a0f9446d8029139e0dac0938801100625f448f82ff126e1a6447183e1160a243c2738d6711ed0f8602688db00a603141b581271006247c17f82d70f52064450886ed07460ad4466838b0696047c09e42b586d603140c88a7f162601440a14127809a236c1b5805303220fbc026888700a6064402688db06d60fcc50883b111c60e8c15688cd16020e2c56682ef0569045e2fa81dd0ae90136508832111c61afc58088cf009a16645bd84c10642238c35f8b010a9e0ec4029811711d60b843708a6306b2200449f87f112fa2c8419b87a30e2e04945648588822f014c0c88139009a2dec19088e30d7e2c041d88a11021e1c4425a811707e2200449f897d09ce23dc2ea8d2319aa14b43588b3b0e31045e1c383e519fd013619088e30d7e2c04508804d119d023e6cd88cc809b0c8448788e30762014c02688eb164a25cc531404d80a603140c881390642243c3238b7b0982238c35f83b11422043c38884b507ca0e1c273804d11562294454880b0eda1fbc42d8825024e0fc45d882a5055a23340ff8a7b011e03cc3b1881b085e29ac485863307c1023e47b831502320c6434e82e305ca00c41098239134616f448585a1085e20543aa801318c9013602981910272191c5bd84c10642238c35f8b010a9e0ec4508810f0e222c1438c86990dba1b7c6828315062603cc0788117042a085c29a8849108e212c3ac880d0f0a013423b82b1024e023c4044d05870e12d41f2893f10020fc467fc2a5055a23340ff8d0514f61c241f04b7b95c6014a508c66d089200a446d866d08921afc6c74323820633fa029c8b100a61afc014832311b5221e01488da86470c8c47146a182ba1eca029c05302bf19b422488cf160105760ae815f0cdf1a6418a458985c21b844438ca880a7014c401891f063a238c6cb8167819e0dac49b416192fa24fc0b3816314220c52029c7a11b2e0dac48b83ed07de062c15482b106d6033c18e8b010a9e19b43d0844911c6233416c8b7b126e24743c087630fb61f843f287950f86214449f897d1272354c4b080530cde1c6438a86df098614d2029c97d02c2243c10d8af7038e073c48585890dbe1a82011ca530046014a3c6c49d0f191a6e20386070d35058649f864702c22c1257bc5cf1b25) (q (ReplayFast.packedGroup 6 0x2dac5ec840b140922961d88d8e910f2b8c01e488187622f944aa852d1002200c267893f112a03bc5048314908b0ecc1da819d108921c60618936909b02140a1484581862af4653889f10061f943d783f30aa202144d84825957a030c56948158daa1e7444f87e51016064416783f317620ed415885508fe70e141c188b28fdf129c17786d112f61bb41a485f5126900ce47b803d00662c323f6c51311f51f9e02687e6806700cc2898d7100791f9e6ab89108faf17bc1a746df85ee002a2f2c2ad03d61b8a03cc913007a342403c88c10bb22d644ac839515f61acc53340338bca238c1d889130066112447b86df11f62b9c01e895507de24143e4c1911a211e8e36a894707de0fb40c68199054e1e143b1884b085214d44f346dd8c4e165a322c2e90db917964898033089223dc01e85e50642236c27388fb0c8a23043d187c911d51e8e01e88f7122600cc22485e509ce23ec3d186d105de07e457589048f93182c4aa87bb8a2a2412322c9130642236c01e80330f461b442f286451ac623ac48282ef03f111261ad84488d432c14327891a8bcb00cc47b803d075623ac17787a30da21b7c47d81f9161911261b684488b1307a40f185888af310a4382444986e2335a214c6150c06209a0fcc4a718d6044637a886c80eb1afc1d8819d0daa0db416c83ef0bca2ef45f28b9d100207bc308860101722112019c03d11ee2c34489803d006623ac1d5811111f607e447186bf05c210a4164890118c211dc03a442986b62f4a0fcc03d11ee244c485803311d607e419088da83f30d6c1d586d50052182c16d822519d62cac1f68199085218140fc82a9199607bc0f38bef113d10a648d82890506237c38a41118dbe23da03ac51510022c6c46040339226242c36a88f7007a00cc47183b10d7e01d446d836d0d420b6448084e718c235a43ed880117e224dc1f783ed03de079c088818d03322f145e4407591c6153c489890b00ea040e47183b1007a244c684808e80eb0ba435f83b1007a1b541b88c2f0112292c65b8893032206340cc82a712fa230403a8785150a1c541c288791096040c5a08651089614d2081cc2f113221743098d49171223ec0f089628067242c48988f7007a0c8446d8033020508961b68c2f03d632dc44f82a70af2202c59e4103859e230427380358a2a23ea019c90b0f460c8446d802905de244c47b803d07461e7c4668033121e089454480ef0206002c100803511820e243d08bfd0892147c47d4035801a00f43cf88cd07660ed41b681910186139c47d842903ce082c401879907e6046401a8589123624943028d02885307e42148910806700f4489890b0642236c3cf88cd07461e8c36884c111ee166421a86df11f6318426880ef00661ed646085318a3e1e82019c36d00521f9c3cf83b3076a06440618531018606441b6803312dd1e8e6bd803c8f430e241778acf19121152167c36d059e13123cfc3b3076a0db461781eb113e15e440587e507e61c4e5e58ad48dbf139c01e46cf919a1b3c46046dd870a258a367c38919123312350c3b106da2f9a32dc6270b1d19160c880c3162d182e5a488028bcb0ec449389548b5f030c43b459d8322030c1b58ae48b130db41da83b3179115e661782ab113e1d7c3f28bca8a63082c401879907e6046401a891a8417079c0f781eb06da082a269c4ab18710b7e317868a859f079c0f781eb06da064406183ef1006082e48f889505fe332c6088bd705be1eea0fcc36d0c0a17146658881059d00ce1b685610daa00cc01a8b1303f2082a213c36d0052109a262c1910186276c1f7447792fa24fc37089d71415109e2988be487c31b5401487db123e25f45a88ada841700a45e5884f172107e634f8d0681130dc42ce403d8e220f946ca88db116200a401780890a260f84488820b03c222c46ca88db00521c441f2802f011207e421384170bae00f44cb8592884f07e448986d51b2a236c1b683e11222082c0f088b1121607ac46680470bba0b1c11c83270426238c5e8896083f30f84488820b03c222c46ca88db00521c441f2802f011207e42ec8c6b063b15ac64741f992261b546ca88db06da0f840148089096a109c47583ab063a238c23b893f12fa07e45058a85098a03bc296890118c221c2213c3e11222365446d820b121607ac466808900521c441f288b1005e109c487842999ea31aa213cd951162236c014871107ca00bc044820b03c20c9c47187a112260db42138c6b157a2dbc4498213127e1ffa213cd9511b600a438883e5116200bc48980890416078448581eb119a0f8448882c7064e238c2b08429093223dc2e0836d0806242c25f8bbf0a0a144421385f908aa093413c442985b21b541b680291105100e06b8b1087e3105c2ed89c111e22da21f0c8b10112365446d80290e220f94017851312261b546ca88db06da02241f0820b03c200a438883e5116200bc3d085050a222af422a88930ad625f4582890f0b9e16446b08a4b11990f864588d9511b600a438883e5005e02242898d9511b6242c33688b100521c441f2802f0a9e244c4478ccb1b06227c3f2880b06da00a41d8884d0c15082e4588d9511b600a438883e5005e0224289820a852f0da42c4420b9226365446d836d063a068626988e282bb00b400540899b2a236c014871107ca22c401788fb009a24440ae80891226) (ReplayFast.packedGroup 6 0x137c03c89350e161c342f88682811301d4376802d007a1c441f289110e9a179458f4079896a240463086d112f5013603a8513005b01d4019803d11f6013448880790c4a175c01688e307621afc5808743091a2e54524851b0d160d4c4d288c1054a07840c883eb1006247c5218d5711b500b601988fb009a244403c85d700ea1894388802d1182146c58080290d761ef446d890f042210c406c8204805b23ec01e8d0f11f600f40628191027200cc026891100f2175c03a862507ca1d0c2468b9514921a2c3408353134a2a742c782a503c209c40168b6d0112236c1ce8a430dda1f8c49287ad100a141c1f5813d08aa0e8c08f8c36811301d403c87e711f501e647d807500f2238c35f8b01119e238c01e810f07ca0cbc01e8191009a244401986bf1602123403a8743076234745ca8353070e0e5c47588cd01121c3408183eb100225f438e864115ad02261a9848d0e86064404488030e1a0fac081c2a505a902263d4854f018a145c28384db031204f40a18455024a01642f0898680f300f4019807511f60134488832111b600a41f28711139e1d0c24680790a362304246874311b61b8c15285dd19f61a2a03cc8db121607ac46685dd13a901d6019803d122601e425a8103120a01d422484170112238c1d886bf09be25544808c611006225444087050d4a17e462a4089922601d4224803d020624140ce80790112236c0fe842707de358c30588c1022223aa0fec07900ea00f40818905075623ac0fe88c109be044617784b512023184368851f022230ea0fec3ab11d60bbc1d1808911b600f40818079006601d420b8913089224140ce84b5104a030c55e84df03c2329c44f890118c2176c40187e50f5e1b442cb89c1056a04f4088846f0d56233408f8d1f04de0d42044c0790066082c03ac03d020624140ce8079096a244c485808911b600a41b6807503fa238c4668225084e0fbc6b18be51202318430588c10a5a309447584cf063614c2112c03d1226022446d81fd119a01e425a8103120a01d4471836d07460eac42287b511d50226489803d020624140ce8079096a00cc19088e3076202246b184df119a23046308cb107723342081c103076a236a081c03300f2040c17184171226112401e82cf044a233447c81e1098a3442112c2cf007a00cc03c810305c6105c4898449096a1b5452582251222224c44f85d712fa202c3f28593022a0fbc1f681e105121c4a167c03300f2040c1718417059e233410188f8876b040c019820b00f10ece17185d7140e186463542e38ad631aa167c0790206244c2248225113e202c3f28d11056b00f40c880c307e60c1415585888507183438242258206244c2248abc8417105c2ed82070b262da42b687d8820701e401e810311b6082c47183b10b3a3442105c03d1216244c08188db00f2082c1678d10841700f448589130206236c0fe88cd06da01e41d183ab076a0ecc475853111820644061822507e61b8c1058802844b00f40fe836d11822054061819112360214112889f157908963d7814283fb1e7c11241039226242c0198079096a1b5401e8103119a0c8447183b10a2a23040c88373177a0fbc2fc888f100212342ee82c712fa1a1432081158e221c5438c86b90d761af43de852d121e31845584103922601e401e832111c61f2404440799226040c22488fb007a0a0c471807911b6032c6194079922623ec08182b50506238c35f811500f2233208ac103122623ec2248ae70506238c0fe88eb05c200f415a8449022907f615a803d0506238c68488c10d7e1124019804d1222175c36a82e9070a081c1838afb140207f42fc84ed0dfa227c40584db0f450a0e15a8449009a00f41e888eb0642236c06582e30505084650082111ab6002a1e8c2b5007a34244608449009a2444019832111b60b8c46682030c5229641e842e3807a032c3c4803d0daa136c01483ef07da1e8c0c68199054e17f43af42b58892013448883ab076223ac471832111b60ad446083e1119a080c163862905c60e2452a43e1807a032c1f0819905562a421f0c03d07660ed436a8b130ec617f453f84291a150ad601e80cb07660ed402686d5032232cc44f880b0fca1ebc1f98143056a35f20fec5d70ada07f454e831d08a9040e47d81031a1e00f2081c90b11f6013448889130daa00cc01e810311b60db40658c990bba194448086a111c60ec443b893701e61f6c49283e112fa2014487864f14622d841f746a18ca2240401e80cb193201344888033091a2d5448787f70d4200f40658aba8d430db401e86d507de0fb40c6819915ea1a823fbc03d009a24440658c99119a0b1c01985dd0daa1c441d183ab076a0ecc47587f711820b8c1c48acf00d618bc13d8685048a19aa3fbc0cb06da0644659889f10161f943d783f3109a1542328c4db00790a0e594860b14f20b6c0c6819907da1f6c48d87f10506284a171c3a307561e84475410391f601344888033091a242c489803d110e1304452832111c6342446082e3119a040c0ff839511d62ff4328890f0d9a10c46008a3508a919460268911119a0b1c01985dd0d7e2764170835b007a1b5451883ef16560664350891b11560a0c3fb833485c71afc01e804d0daa0dc404489cd196e0a9c0c6819917c6224c44f88990ec625f4405883910f61c543d1844b093a19442b0888305c6))) (q (q (ReplayFast.packedGroup 6 0x4e00783e9033a06640c68191005a00cc08783a30512013c3068331147a0a340378bd7111a2f544068753105a1de402d87cf10fa004a02dc26904ce005402d406f851a0a4c306889f11361f4c414826904ce19dc00a845b00b61dec416801389ce004a019c00f07d20e8c1d684db005a06440ce8199031a2b543b18785109614e4174803305120d2c1a48297023e08ec0e2806f08522f5c167889c80df1c14449889f01521f4c3ac8269002a099a00dc5f316f9004e03882931b21003e00780c500de004c1f9814b130a200c30986030f5220dc44a814317ae32cc02a86970972139c407401380de0aac00780c5066200b400d8bd719661c14135869704c610a40b481430eee1eac273879b1072046400984b880370a1c0628893113e22643b687af107204f40a1816504ba098402a80590ec61e043bf8a3d1026269c5b5877104be12e4273840f006e0464187856514c1003e037800f0036183465d41cf920a24043648ad0829718544c240c99956021e4fb89008037136c1d1802d021e006c13784e5009f021c470814b195627da00dc4e5075e0eb4016803300de003c1f98803112a22345eb88370f9e200417483a305120d2c1a4811f047602a414b81c5130a1bfc0e786150d2e24a4064804f0972006c132414b80660ba4144834b069202bc043831917b6075c17888e2801f003c0378287055600b401982e906620e8c144834b147a0c640ac814a86330ba4019828906920a5c0e98306852f0ba40198289052e0c2e6c288c0801f01bc14382ab055a00b41d7826b09b61394007426b97ae20fc0e8c6150e09073e007876300af2f5c2bc4033870a2302008c7350d922402007c89d05d20e8c14480330ec60d2c1a48851105e047c29c82cf0852139c241800f0022102402b84608023139c44982e907460a24019834b023e02a41a4823b0f02226442e889f0fa624fc5b5875512ca071414b81e104d611740088113039e07442c38213042a33e20e7c68f039e0c5a008c8991072227c3b68893023212e41878afe801f1d8c40d84e7085e214429c889d023e0b3c2148893015208ec43d886f113e1f4c3b6889b04b6209c2f086d716fa0c643d886550022032400786c3113221744498863061e0c2c2d288830b9212dc0f6858680231e045d9875504d607140f08296801f0464007801104d50c662b1856719f10a5e5ed830684df1bcc043c32111c900ce19883850066230c45f826f117901be1d1808f010e200c037828707e5021e06282b480df0cc404780c5074600b415a880307e6021c037889f0f5e04f40a1827182ca021451e406f805a0e8c04780c509ca136c15a880307e6021c152879909ce32cc36986970dae1c142fc8bd7018a04e419883a3096a043c4668271070627f414b811f027a1eac41c84b90eba20843fd8775078601bc0b481190027004c01b42b58f52225409e8cb3023e1b4c4fe88cc810f023c06283a3005a2334043889f0f5e04f408f89fd05131bcc48a4087811e23341528139074612d40878cb30e0a021c36985f904e30e0c4fe80ad01da07d46664087811e32cc36b86970d2a1b4c5eb83af09b61394016808705622f544c440878e0a0e8c06282e9123609c40438085070627f40a1829706920a2408f87a70f5608ec054879b1072046425c830f0afe102c15a42e7974e12e2167c6d90f190ad65eb8a090f0624a214bcbd50c220a26174827114ce23fc486890912061bcc4fb427191a2232446588c70de609be39e89f6844b0b9c11f8a12843b08740ef42118dea1f5a102c6f518ed04562368c0882232e8c2c840d985b62e444a64079809a01d606881e9060901363ac884f03c6290201ec4130db900ce4748385117500b60168033007a242c03c8074807b013447183b100ea00b425a86f9007a1c441f280d90a3a24d42898cf713d6044446686230e1e1d342ce88db022a0d64475824d058e336a08ac03d009a238c1d880750df200b425a8cf70a2624142ce88db0e220f9406c851d13d624d408888cd0c461c3c3a6895510021fc431188e3058e07fc13b89f3047623ac1708a12822300b4019803d009a238c1d880750a26241426f84b518c2148458786f919ee03641b78d811002200c49f897d0f52216c088890f040a050c09f80b5023e12fc1fe8419022a030c46d41158ac20ee418381e103ea02cc07781150b090816019802d096a0134471803d07621afc03a8513120a137c37c8cf71b02200449f897d0222243c028805500b207f434c864c83fb0c4c18a8217042a298208ac6bf062a0c6434c859b022906260f5829682231afc4808c6119a9036602688e3076200b425a80750df200f406c88db0b3a33da081c59d118103661a9804d11c61afc1d8803d005a12d403a838711d61b8417089350a261c1c386890509be25544808c61100224fc3f8897d1416284c38a871701de08ec320852d0bee1a9426740898f1624d2026c03300ea00b402680798a1624d460d8c52809b01d401684b50df233dc485802d00ea00f40c8804d0642236c1b580c3162e23ac044807901b2233449a8acd07460f4c26282bb03c227ca06cc0791216013419088db120a00f40c880c3162e23ac1b5802d00ea07ac26283a30fde316203cc90b009a0c8446d8905007a06440618b1711d60224177836b005a01d4019838b119a07ac2ee87dd054a) (ReplayFast.packedGroup 6 0x24438783e506420e7413c820103e6002a043c191001e244c16786d30db623ac26d83d5010d041636583dd029502564888ae301261b2c2a08b4b006604e41f2810f03be1ab437884550912139c2af89ad11ee04140df8095039d077e04986cb0a822d2c4fb8caf0926139c2af88f71372073c22a84ad063626b20e7c44f17e505660a1845f0e05024e571802d0066024c0948a5d13f21b242a08d13054606441f288e3039e23ac03883df0a2e141c0ac817f08aa17842f48663121e1b0c48788e305c21b242a081291a2619040628191001e043c2738bdd0abe26b447b842b087a10ec24c8c63121616fc2b085a110d62194405883710b61edc1f5869b0dca0ac45cc41cf805a2974007850704d20e2c1c388cd03be0ab447a41298322003c471891307de0b3c40088030d321a3436b86d90db624fc3d48895062a0a045ea80f301e22d5c09440939222024c57186c90a822d2c4964093922600cc0c8800f012623ac36d82ce8193122432e85d308de1a02049c9110a9e00b425a810f0de6139c26d88f71202032424681cf1a8e17742a083d913f626e40498aa90d16111c27d89ad0632041c0588b428633162c616800719c50b7e02a81fc859f362c1f742cd83d6297a0edc8c10393146c687418d85b20b6c46e41758e72343a019c0331a1d0366576890080e305d41ef4033919e244c0198d0e80b71b6c06c40338066016c16688db1182244426d80cb1202150462b8789001e0fbc1f68917031a0aa4466807115aa24945e58c2b15f21f140e4875911d600340ed42cd99fa236c0658789001e0fbc0c38ae3039f1cf454f405b8066016a0d3cbf707bd016e687805b001e236c47181df172624940798805039d016e460800f11b6238c02d8b93120203bc3648541099e1ab40d341df91b62f1c47141cf91b6238c4888bc71a962494038405b91b63384471403380660c8402d414f8c4e175c340405b80b6244a093c9490df9016e4608385072a233426d800f11d61b6c4a3890511c6293c48888c11202069c37886ef198900ce19084db1226003c02d86db128e049c01688c111c6241465582e10e7a293c28c81cf0fe20cd411d80330e3e1c8c28484550bc2053c40188950dfa17e4581888e829f08ec46683ef07da352c1528be3133e07fc1218b5304ea0714673403380b6238c170800f0db6049c01689471956073c3f88335047624fc4608905149e233428c89010a821b240a787350a1211542f88663121e1b0c697831300661adc10981ff095e077c00541cf801e200444983ed16560a5a093c9131a1e053c02d8087024e238a0d3cbf90cb214642848454824f0b8436d833107ca043c46089010d92150439582a307be069c0bf84e717ba157c26788f7087610c428c85090932243c37f84550d8622642f48a2914ca1ee202dcc8111d6073c1eb84e509ce244c46088e31202241447b89fb0a82069c551854f001e00b465589fb00fe049c156860d07da2004401893f0f9e22546208bd717aa2f0c37e88270d321df418a831300b603cc693412791820ba44668bad024e0c1a0e7c2e9021e0d2c1a4897509ca139c48081cf120a23dc14e85f313ee150439e89d30cd10a5e5ea8bd70fa90a3646682ad19550a060c880c50279003e007821884df11a431889de801f136c016800f14ba0e8c056c4e5120227e4482400f801e244a015c353118224141b787391a01007e0168a5d06a612d408788eb18620d2413789750e6e240446086c906de2334126824503fe0c1c05680ed009e00ac00f87350cd2139c47b8a0308621754281844108ca1152137c38713e109ae2f9829d0cd109a66568aa70e1d098e0308278801f003c10cc02d122900e62338038801f003c687419989160b3416f40e58d960c244758a3d05e201fc5c0807c801f003c1b680e50da61bcc4758a950f8901c61b68070829f1bbc3788cc51181039626d83a30a9e073c32089010a82098c07284e711ee2d5462b890f04d2114c2f9814f03320564135414f801e0db406580e507460a1c1d388eb05de0d24434814f118206445484199801e0db40cc87c5124a01c644c8bd700e10666007836d0a9e0394184802d11d628f41e1886903320ac43fc87fd023e0fcc40b8831101210bc29c82cf043109a62a0826309ce23dc0728b5518ae09a448786410cda003c365830908aa19a42768a3505020a742158219075223ac27f886884330db4014802d00e224944338af90f8a1a7416e83c30b5208643fc407186da201444c807084d3098c33680e50746113c2288669050201ec14e826904d70ea447582ef069221a40a7813484d3115c2278263001e032c07283090a32230409a819110d209a447582b10ec909a61b680cb005a1d7c51e86db0f8a1d942fe892511321f52131c3a3005a136c2a780c8801f003c46d40e5801e03941d288d30fbe1f12072cd0f001e099413188e3001e0eb41d788db178e2494402889901c909961b688da84c7153c47586f3074600b426d80c884bb358446641d796be242a0a5c73d0e5e1cb42a28d3081cb2f5c038cbc317aa26243ea8b46801f003c47583a51b1d01be5168ab4809f14044c5403381ca3482009c1ff060d003e272800f06e600b402783a3001e0dc41b98032801f003c0c88013011d013e37986f50dee241c66288c280670ba43f98349119a093417486cf1209)) (q (ReplayFast.packedGroup 6 0xdbc69588071052200c42d800f11f6129c364830b121618243f588f7061a243c2df8561023209a401b430d8d92129c2188932806f0dbc695880710521fac30488050f36200c3d4880110c624fc36185bf0ac2246450e803684d3003c47d836f1a56201c41487eb11ee182425388030f522004431893f032203bc4c089830856243c36185bf0ac2169450e82688617003c47d82071a2e022620b808885bf31642de836f1a56201c41488050f36200c42d87a91002218c49f8191001e23ec25386c918be242c30487eb1736287447b85d5121e1b0c2b0864905be00dc08cc0b5177612fa01bc19106de04640a1805512ca00dc1d7833d0ee50b7e36185bd01de260421585a5022609a6187830d05be050a130c00f0fd908ce00788fb122208cc130826918b10b566438d3e84d31cdc364850b126a306432c8b4b0d06152451642618bba3172119c00f11f6069e289890481b311bc31e40c981de21da008c0bb07ca043c46688c1122609a448580c900220cba064c61306de06446384011922609a448588cd0c2602ec460836f0322238c48880c90e0a261444f889d054a0aac153880b10aa2e146b6877f07460e9441588eb0de6004448786c70cba174c396873509d2137c47b826101b1004647180bb119a244c134890b01922304309836f0e0a227c4058d6d074a23ac0c88985054e0aac5c2877f10560e8c3af889d10aa226442e87af054a2444007810f0b3215840d384e909be0ba437989111202318436486b70466098400884cf0cb225d42ba81dd06a1098629687210aa611cc240868508ae17ac31f42338d922444397872d0a5a151c32c855311fa11520d3c5bd0bba16042c188f7080a07941308759016e050a064c911001e23ec38883e5120a32ac1858233121e197449080c9034e10cc24689c500fa31ac3778bf6834f1974363834d150216d44fd86ab1702069a064c65d0d8e15041888b4b01921152119c30b0e2232ac4828911001e23ec2cc82d511ee123418c8437133a14141198aa886331b242a08b4b18d50b562cc800f120a10e416a430b801e241448885d30bba23dc16ac43509c20a0e4808c61181909a605d83e5021e0cbc00788fb119a230448982830c1a09a2141c8cd06de0644638800f11f609a6134820b89d2082c47b4269801e23ec10389110bb20c74141826912090a0e3558d5e84d3003c47d83b311ee09a400788fb07660b54141890e85ab2a5c69e8432850723dc00788fb0b3210d45b38d7881d30fbc4008803127e2254620866f0df902ee00788fb0a42233407483090e22244c19088db0506242c0f5861306e2003c47d85150a3e143460e890508aa200c429819d017617845f583ef01021c1415582a7147a05940b686990d3a1a7c449889f113213dc2a987e510ba2f2c22c8586850703a4466800f11f6244c19088db0a2a147c286890508aa0a0c16a891111d6176418e8a7503c2330c44f42d5801e23ec48982831222176461f82d518b10c1e5eb882085ab129c69a856d0016036c19140bb85b61b6c1b886fd148a224c44f82ab054e1fc440587e5169a25345118781018e02e405d428386e2183463940e981d21be409c800f19ed0a060f58bf084cb071c3a841db938e23aa074c1db033a2334471891306e203a446d802905b20a0c15582a717da099418a83ef01e6200c48f828085070dc40ce8beb1006247c44a8a6d126e078c0f480b90ec21bfc36c8429130909961d783ad06e20aac1f38951050103a61b8800f11f6067416a88eb074a1b6c1f78803112a03a44e5890a81d30e941708371033a0fbc400893f0592240436486db0fe20cdc08f800f18c2200c44a88fb01d20a0c48840e9840e03a42ec831d187e09941dc86b70ada15a4005890f132a1b0c49842d586e204e437983850c8a081c185890b0746184c5e083ee859f184c0f58b88850329b40f18280856b176c62d428194da07a45e442698d9235e2132c6ab0de2164412cc46f08a9088615681df8c1a26120edc00f006a24120e7c3ef128220ca0e4c0ef01ea240463089ae82eb07bc602400f801e0862094c6cb04420f6c18f40ed825203b4396412980ce327c12c40ed80ce096414e82748057061449f8930803f2ce457e861b1195003e094800f003d008e1398b7f06920d2c005824502562b74648400f801e0dac0ed401f99fa04a400788db039200ac62c800f11820d64475836f119a07fc1a982e9060e008c0168a5d02ea0c84015854f096a043c364801f13f60b1402280ed0c6e11542a38b430e121cac1cc85ab0b5a08e2076c1ff05d20c1c3878ccf0e4a03b425780ab1359007e260800f005623041ac88eb05d2153c00f41c9839204a20dfc27308aa354400582011a9d05d639b89b4829712b42a384ce8253244c0948265001d04a60078913015b0dcc1b8835b011e23aa007c00f0431021e4008803127e225418a86990f3900ce3c483ee801f00cc0438d0f018a003c0c883ef100602b4488889502521ce44898b4f0e0a329c475860d11b60f5415a4129815a24440ba8128815b1cf4687409589220b52043c0871a1d024e4e188f6810f00b40198093010e2974365809509ce136c47b89010862150451a872b0a2e35ca04ac02d0066024c04a808714ba19b4365813909ce136c05688f712020f6c1ea83dd091e150462b872b0abe19a42f485f31372) (ReplayFast.packedGroup 6 0x23ec008871111c6021c02786af0da61bcc475835b074a0b8c1f788db100607fc609889504162304485879d01da32aa043c00f056a23ea027c03700220f94087804f065e238c489800f11f60f940ff80ad07de2004401893f0fe21ea444a8087120a1d3c163808f18b21b242538088811f003c47d825b016a29ec47586db05c20cdc19a80a10476023c4608be101821c1418985e3039a0a2c547408983fe022447586db05c20cd411d808f1182050c382804b0bf209e2047c3951826305c13a408983fe096c0478089023e225a043c00f11f602b41f78803112a07fc47187110a9e072465580e512021b1404380af1215039608786c9094e1504267897503b602261c182e914f61adc1a781dd0fb1013e1f2810f0022003c47d88e3065e07fc1104037801e23ec0088089006e1b9c190852101b6236c46083530716030c4758513120a013c05dc9551006247c53c404f8022022401b800f11f6144c48283a318b21b2c373872f0e5a129c2a489350c4617cc33285f100fa1adc1628b6d0402098a01bc00f11f60ad40088089006e013c489832111b60b8c47583d506da003c47d8531006723040618032809f003c47d82b5009d02be1308c5a809f244c19088db001e23ec02786f30de21bbc475845504d2030c032c51f1181013e032890112260c8446d80bb1182030c26f890504d2043c475812905de0c8446d88c101861b2c1d1872d0c821cbc488836d0052003c47d854501ca059403e82c503220a542f985e9121e21a4057804f05e212ac109822910da09e4485804b0b4604ec3d7886a82530bbc1228c2902510396061836d021e03941438a9083231b2c6118c6881cb23ac1848711147a039403f80af00fa091443440bb8616019648989110642236c365830901762304061806507460db4388872f13ee14b44828ca704d2200c4298ce507e6154c1548671147a1c140b2889f0f5e225a05dc00f11f6244c146800f11f60e8c488832111b60db4365872d0e5e151c2a4853111d61b6c60a82950be617a4332890f00fa018c162827903c2080c0eb4037806e244a032c6f304d223aa01bc10f001e0044044832111b6077c0c880c3006e240414180ba806f04e4163836d0d960f9401b81c104d200cc47583a30de61cb43978caf0cb2151c22a80650916066411b809a85c70db417141df9182077c185c901001e23ec28a80ba83bf0044044832111b6008c475836d001e00dc482819d03be0b8e30583ee80470f5401141df801e23ec0ef828d8de21bbc60a41df81120e8c00786cb11f61cb439786590a8e3052011c6f305de0e243d0862f00450226008808911c6003c47d86e701b60e2c47583a50a4223041cb859d11b5036e6378d3e8113238c00881df12020a3404488db01ea003c47d80db056b06440ce82978f76230206dc91306da24440e783af01b623040618937124a201444c829707e5036e1d183a511d61bcc00788fb00220e241398b7f01b6002c03382010a2a241427488f7007e2a6a044c9131222238c48080f50d8a003c47d81ff015a022435286a90d46304c460819104420fbc043890b01d20ad46ac422187460e9411088ea8113003c47d8913015a07fc48888e3120203d43628089032235ec17183ef010e242c07484170bb62ab2171c3a3074a23ac3798221870629ec56f87d8811323ec489825b011e022411088eb054a223c52642df8bba080c20b8ac6851b077c48080bb00220a0e00788fb058e35ec2468ab318d5077e00883e5021e077c197420b8d561bc43778d611a8a16520efc6c91226238c00788fb021e07fc05681df1222082c447828303220a3448280ed0e0a23ac44f86f3070629ec40587d919be35b2146c6c9001e07242a08c8301d10a0e12d808f011223ac1528a4c8417003c47d80ad03fe1b2411081910506082c48242838d92130400788fb03920a0c2a08c8304c210d42e785691ab203a2130c5db05c62702110c1ff11f623040448c13077208d461f41df83fe23ec25386c911c60b1c01b8905011204e407688eb0de60e0c1748a7b0d6e03743ec81dd069e04164ba804f099d03b61d28b4f128a35b2044c1ff04b62304047839518261abc07683b8802302240088901001e23ec28980bb89be2412008c089120202ec4608191119a0dbc38889130022137c655828d03bd00464898089120202ec4608191119a0dbc008832111b6137c482810504422442082c00f020a23ea08ccd450cb5041646080c31aea0414169849318d62d9464b88eb150e242a044c0bb1182233400788fb0022098404487390e6e241448882ad06420462044c0bb0022098400788fb1182233416f8911055a0c2c46d851301122412185c32100210b7e37386cb05aa0c844978d410e5909864608191119a0dbc4898261055a18341f98803123e225419088db0186303a130c261122623040c888cd06de0c243888cab0642236c0618ca70066200c1f982ab054e09a451e8165112e1eac3d68925113a3292134ca7512a22532130c91311820644466836f04422304489800f122200dc4828191119a0dbc365832111b6030c653803310060e8c1f982a509d223dc2ee8ad90a5208ce2328aa8806f0c6447d4011802202ec00788fb119a230411982ad04c2241401b811991b6022637185e503c2242c274808911ed00de130890518b2238c130890505be))))) (q (q (q (ReplayFast.packedGroup 6 0x10ae21585a0896f1ba418883b10bed128e30f8c5289430e543a282d10c360ec4341448b9952282c10d80f11659041e083817382fe05cc1fd448393760d2a127c3a301de20ca10ec379157905ee17a824f04390026004824904e605ea240c4a707321ada105c363041511de10f832288db030c233c379126d11865ef84d0822f166408b426b8b3209aa129c253121d02b6056890e84df09bc487445f9892243a22ec59919c5116e57b890e88b325dc4874457903a243a225c8d5121d110669b890e887b34b4487443b94de243a21bca1b121d10d64e9890e88632a2448744298b72243a213cb8b121d1046576890e881f277c48744099802243a1f0cbff121d0f7e5a2890e87bb2adc48743db945e243a1e9ca39121d070e0e1890e87a3260c48742238446243a10fc21f121d0f0e218890e877b197c48743b58cce243a1d9c663121d0ec632b890e875715c448743a78d8e243a1ccc6cd121d0e562e9890e870b173c48743838baa243a1adc5d1121d0d662cc895a869b166433442278b32089a19ec5bb121d0c8e2da890e864316cc487431f8b6e243a18dc5b1121d0c6632e890e83ab16640ea43118ade243a187c569121d0c362cc84368617166433543058b32177a180c59908690bc62e5890e85db0dd465e42e38c321a0216ec2d115850b5616183fa858f0d7c68a414982920d1a063c0c706010106020811c819313341d180c882130ddc08442b7872231ba15ac17510410a6e16d836105f90a562eb8a06851b1b6437d40a9824602a2141c19706d60fca138c33704c725b437e42618202047205cc0b915dd094e2b48a5683a322340e88306805f00a425684cb146a151c01742378bb6356a114c4af01fe1342110c2d50dd224d2105c6e1066e284c09081231429014e25184a116e2190c0294169862e0c4c0b480fc815f02bc00c83bb141632a45098715013e071c578419597862f5c5ea89890faa06520ffc41108a907e61f885db146e307a0efc0f50b5d077610987fe83b732fc48541d7802224520e4c3bb08ed07063708874837f1b6c4b3419d86ee1a4a0ccc5d7148d06464a8895e83172e1c381416b8c1a0dec382416589221a220a5c2b105521eca09bc6750cf2192404541298702228a089cbd707da0fbc0c587d4820b0b6c0f5835d05f9040e0cb836f07e5039600888b08183094c1a440bb86820a6c12a40af877a0cd41478714815b1b1c694408f889e114c31f40898bb22ed2043c16b106500de1d682a7177100d6313868a804718844f640158b3e19ca009c89f0e0900460088037002a1ce4482801318b2236c00788fb1a1a236c00788fb004600d447583550e72241405d88db001e23ec011803511d60d542608739120a067439b89110e220e9c1d48033126a17843b28a7905621f8c3b187ad10aa214409e812515e5013e101878a806b0e2c1ea8acd1269008e0078739120a1be4471802311d600d40618cf6806b0e9458c402391c6008c081838b001e23ec25386c9021e0e8c28e850b126a21fc1268105068d008e291850f037d004e01b8015001e23ec37386f900220c840ff839711c6088401180b519ba004c35982d705da33dc4758739120a2cc440087f1127e0f94087813903820d64373800f11f6142c49a8709026e00d411d83350d1a044c18a4035910a17dc13b890f0e421c8c33282c50d8601f439983148047005401b8739120a31640118011001e23ec00a803511d60d640194035894e1b24373803519b9008e008800f11f6005419088e30dce07fc1108397006e1ce4482819d07de2004401893f0fe21ea401188eb05c20b244808c610d9200cc027868d062a03bc04380351672004c0a1804b04fe0b1415b807d0a9234ba043c9010d92052a027c3350476142c59c827d0096050a01ac0eb01ba0ee400586b70ae624d2019cced11f5008e190839703fe1b9c0878cdd0c8a0ba407580dd09be002c48082490d920d3c0bd89750295005601b801107ca244c027832111b60db400a8035120a1d3c0ce82e311d6008c0194035801e23ec3e480370e7a00544898011009e0c8446d836d001e23ec17183ef11d6200c37982ef07aa247c44a80350186263c460403585de244c36582ff060a1a640f086fd111e09840fc8d7a802b003c47d82b51226013c19088db06da0c243888035120a021c0618ca704d2200c1f98287002a227c50482ff0fc61eb44d88271112d005614380c306da1f943d7830505fe26c444b82dd002a02140b28bc8810f00d44828c590022013c01b83e5006a1d3c460802311d60ea41d389130db6241419088db06da13040438a750172031c16d866d0052003c47d825b1126227c44e87f110161f9442a83f31446246c04684e911ee0b7c48581e70112112c4f48a8f067502263ad87f10eae1e1c19d89670ac62a3a043c913009e0c8413488da806b244c0088037009e0c8446d836d06121c442a7873d195600d4061808912022a44489836d010e227c0618269001e23ec0478165015e1a6405686fd0406223a057c0c305fe1f8c3d6813c815b244c34c86fd015e223a043c0c304d2021a047c2a9056228f2044c9130d960c8446d8035018609a447587110642236c184800f11f60cc417781f912260db4043889f111e1c12043c0c306da202c3d783f305520ac451e8165027900d600780351181013e4898037001e) (q (ReplayFast.packedGroup 6 0x9cc46641fb83f62332366ccb511991b1e56f88cc8d7b2e3446646bb90fe2332159c2b311991ae654588cc8d5b294c46646a393aa2332031c0631199018603088cc848f091c466424d849a2332125c24b119918f612d863c8c47188c466463f84b618fa31dc25b0c75019e03388cc84930924466439b87362332161c2c31199095e12d825684fb09f4466427984f2233213dc27b119901ae03588cc8c6b18d4466427784ee233213fc27f11990e7e12d839e8c3b1874466462f8c5e2332316c62d119918ce31988cc87170e2c4664201840223320f9c1f311990b1616288cc871f0e3c46643a184b60e822cfc6c90b3d1a86376834883fb0e8c0fe89ba85470a8c1a6446b88d211aa122c24511990a4e0f381ef151d0a4614882930ffd021e0b6808684eb09d4466469f873213dc1e18383043e2894005415b8d622ea40ad4415882a36221cbc39711990ea667283a918f20aa43af42af855e09b234ec2e112cd189e01688ae8bfb189c2fe46738b161504398420d841a2332314c62911990df6246867285970b2c1be83fa8d3313e42af46938a0e1a3e28b84548ad318342b443e187c20ec41cc843306451a3663a84a904b11a2e306837718da29b214dc7df0535179e29f825880af0dc402b45678ace179a33cc37107de0fcc1d7883e8ce706a42af45a785c20eec50945a58d8624fc43185a70b4a19045998cb88ce30b2c466466f86fa233215dc61d057519ae6a5865d100119a61eb83488533065c4c24255947e095414c832087230e444664667924a2264281452f856e24d20e4c4a70391067e2978baa831f063c0cf878089071234241409981321252252c1f7094919963748c4e8cc713a4458465f8672238a060c6f505ea0302280c6ab06221c3c656863a883312ac253810c82fb14040be854a81d7106407584be8b57162c2d544118706104232ec863127e246410b83ad1971196e1d783148caf1f94405836b0bfe131c6a583af0aa119561d987348ca31f0c3af464f8ada0bd435b464d8dae1b6441042e585ca33220dac675036a19ca289c4690a2514561ca868889e716242d441b5811a06d2131c6f304c50f762c583dc843f0e0c10f44a58ada185a131c58b0a29029e05380f50949082e02a805105c2082a0c5c263066e13cc0c5464998b222c2322ccf3116101be248806e8adf15bc1104643916217560eb88ee867b0c442fb4339864e22c40eb832511dd0cce2ee8332815b02b418c835b08660cf2199c0470ba908961998699067106e616d81b88417089410544358b1224421aec4f90a9506e61ae8a68835306e40d4807c83a312ac0054079912a01e40e8439d84b60e721c4c6f3071203545bf89fb07ae0f640d689b2863f0c7c21a821301de186231bc589192914c610485308c630c3c2c843078ece180448f885b112a0bf46038baf060d18862c4899089071224212413185ee120c098807c8c3300a453b46178bb6270203ccc2b00f1182e0c0811c88c7111423184428c0728b434342bb8cb22d2c2a282ba8387084c07781c28bfb163c23186808a8714fc27641ab8356150c2af45f18bba27122f5c5dd05a22aa20fec07f03f91196232855e8bcb10cc18d43a987522e0a2f1c31908ad024613f827701222782227c44f08a618e20b8c171068d0aee15d86868bbf06ac0de807c8bab123422245d38926157a2e8c93b059d173e36d89528b5317742d445cb808a08e22e4ca2d0d1116ee18e8d5c816f048c05b813c8b73206442542e387620b8a276c3a709d916b61cc84a70b5910362068811104116de125862304ed16d64fa88fa88d327ac2da82310b6e1aac234858e8b6f1bac3748b368b6b1bac3558c1b13d611a42ca45b3805a23ba265c6c90a82132a2d8c48f037a157a223c48d087d07fe0ff84468b5b0f0c26545ab8d9215045a545a9891a1a2a10fc3ab043e0c7a2d1c4450886118c22a459f8a821caa089c373022507f636181fc84e31b6c1384119889e046202dc02900b5058635f8160859b1824166406f80ee01ba0e0c6bf0381053e243814e85030da4140459d8bb22b022b7c7450add153e2a7874a8a53153c29445278a9e149a292c54f0a4916662a7874e892b153c24a44978a9e125a2a6c54f0a99152e2a7854a8abf157c48241b9837224120dec1bd120906a60d48904835706ac482453d8a7a2412284c5091209141e28389048a0b141448241bb837624122adc55b120915762ae89048927124c48245598ab22412247c48f1209123624689048aab155448245438a8624122a2c545120914fe29f89048a83150448245578aae2412244c4891209144628889048a33146448245178a2e2412242c4851209162e39e8904836306c4482451b8a3624122c4c749120916163a189048aff1ce448245798e8224120dbc1b7120915d63a389048ae311bc5c7456f8e6e159218fc39907860c7a101c20304a515a65208377142d159610c88ee8ac7140c47541d7805a075a29cc2b50c2d056e20b8996815f0b6c1b086db005229d41348d07112624fc3f8897d015d052e63f8652824f1b6c5268271024e056c0a5413b849a188413e404b809604ea298c5db0ed106fe17081be87e3105c1f88b3f03ee0824186800b094e035c25f451f8ada002a28ac3a706321cb2289c30f0d6d140e1b0892289ef0f0c11444ed86321caa262c3950645) (ReplayFast.packedGroup 6 0x157c0d4846f0cc21a1c4dc867280a7197c32180ad061a014c19988f680a702b411f805308aa122448088ef0052076c0348913029618bc131886b0fca0942131c5c1085a15842d0864112f21a1a128c5110a3223ec0b388c0829707ac2e88a6c815b08fc0298455091223bc2d9891503b60e9c18c814b04a21f6c49f87ff042602b435584ed04c6179c22042638ffe084c21984c484a30a0431785e2829716cc48a88ef07460e9413188ea80a716cc48a81db0cb2014c5a58545145a052c1ca831107ba17920a5c1db0b6624540298acb07462d2c477864312020ce447186ef0bc219b4186833311ee17040a585550575014e03489130b6623bc1b6864312020ce447189150dde196435283a7061a0ccc47b805303ce08545f88b150d81014e2e0856105b2178401482510fb61f8449c82cf18ce014c30e89670bee1b6c12688ea84a30b642f0836d00520bf414081ef0c3a17dc11d824d11d61b6c1d283350fea217402987b8847f23bc12882d71162003c11f42d7891a16cc48a81db0a7e17c41be425183b6090602f823f8a0a23ea0edc66d0b1216cc65541b18a12230202fc8f709ce22c402f88f709f606c418084cb19e106f6308870283631bc42a14153818a030c46b40698a0e01a2086c23f048224a203cc45f08ee0e64219406980f201a42b240798b0a1a3c30d81a711f601e447b84e7041d01e616885a880e30d4c1c985a5126d01a628b80690a0e1152034c6590b0a01e43988069037a2792034c6e70b0a01e432c861b034e1cc4387872b0d4a17dc1a088fb00d231ec36580710abe123464e40e7801e23ba03cc61b0cb216142a285550c0501a62c286e70b3e2402012c91f00f1007617a86df133200740a980e701be0ba417786af0d52009446d85090a321154034802d122a06c432a872f0b160432034c0250a12146422a83e505d2054c03488db0dba1eec00e80e701be1abc35486b3005a24540d8872f0e6a162c32085e91226244430682ad0e0a226c2988829022216f433a410d91c6076c48840698a360096012852107ca159417480e7004a143c06f838d0a46115400e815305de1abc35486b303620cfc32a873711b6238c47d8911197e242c2988834804b0f9400e815301ce037c17486af0d520b5c35988db004a00b448a81b10e5e1cd42cc867f0cf6244c040890b16120bca012c3e5003a039c06f85650a1a1abc35481b10e5e1cd42cc8659182900760a980e701be0ba435786a905ae1acc4cc83e5003a236c02f81b100d21eec08680250e79043606f806905d2054c00e88db05ae244c040890b08420824674406985d2054c00e88db05ae1acc489810d0102242c27c8525083e11bc1048594804b01a4012802704a216542cc8b970c79043617782f700be15142a0810d01be039c01d811c84a3009401385d90b25017e10c8998803b266410c80df01ce143c1c6852308aa1abc35981b1067e1c84128801d02ae1c241a285f6803b0e34073805f003a01f2128c38d01be039c0d8850f0a46115419f87210d5e1acc12887090bed0d0e46d88fb11ee26dc485401d81be0604513801d02390cfe3578ac50e1d0bce359858f083e04420d8c9fb067e0d0c62141af80521afc46941539466019c06f80e702ae0d1451381498e26080413a40e785e61c2c0a980e705d20b5c3a040e7835e054c01d8149035a06c406f86b30a62082438d845511de0ef431e859508421664016891513f6039c47943bd83621acc0d7814905d2236c06f803b04121c6c22a853105e61aa41de85d9060230fc01788f28e3701a438d41539aca05261798251035a054c48a89fb02911c2e519806704021c2a3a0c8db0e7b244c040890a82a706bc2d9414982a6052239cc9bb068d1cce2538c74882b10fc222841500410f7624683dc8e4b150c48a4409808e177420483990b470f0c01785a28e3f11343e64719836223020cac891069e0d1c0bf8b7282db05b40da40e181c22302089c8051132352c5ea8195075e044a1c7c38f11811c5e27b841b087507e620b89c903f10a86150823889ef0e6427b465b970a1d7a2d2c0c311810bae16d86db0ad10a4628d88c0836f06dc46042878e2a16920f8c2910cea0a1414387fe837b06f42e940e78d92039a0b2c5dd02c9034e1758d42800307c400080d287a3129c1e844f7843e13dc005464d85b206722d2c62d072e1c3c37486eb08aa25e438b43bd877a088c22c4035891200d20c8c3af075a0b6448d819107cd101637f8c850c9903ee07d865a80af334c02b414b885a0b642b080290e220da40f5828111da1f6c202893f10c6169418a85a1042a085c07c814a8ae715cc12585f688d7176418e42b78dd20ada165c46b1199096e16588cc84ab096c12a450184b61402297c52f11991c5e4a588cc87130e2446642bb857623322dbc5b71199010e02188cc8e2b294446645e38bc62332048c091119904ee09d88cc80130024466471393de2332101c203119910f621e88cc886310c446642b7856e233222bc45711990b5616a88cc81b3096c06c40bb84b602ea047c25b011d022604488cc81b7036c466470b99162332383cb391199013e02788cc8047008c466459d8b3a233216fc2df1199081610288cc8037096c00d46f39946233222dc45b11991b8e4f988cc8dbb096c46246d190862332367c9dd1199112e22588cc84e7))) (q (q (ReplayFast.packedGroup 6 0x149e229806908de18fc14e850511f60cac073429d811e23dc03489130b1217e4314835709f213f428281b111f60a74177c32911b50a761bd80cf04c623ac0dd89251132136438189010daa0f241b98546837724dc32f408f80d2244c2c485f9091a149c46d808f06ae175c17784f909fa13fc0dd88fb0b6a22c413184db11d6240412885b10356177c4dd82c10d120a741a886b30a62215a047c0691226149c46d848d0b1217e42c284ff0a0a023c0dd88fb0b6a22c413184db11d6240433782510356177c1fa8c930af1161623784550bd20eaa2a6ccfd1161149e1d584d586520cac2f4846f08aa141447d80e781ce22c2250c5890a860f3424385df0ba5121e1e783cd00f90eae2ee848d0b1226321adc395074e15242a2855503061722191c2f303a61c9422a41f585e60d8c2a441d986c60f2c2a341d59202136c45841d388ee05ce2288454821707d4085839303a60d6c034817307320f0c5528a710a4d042e0e9810b07860752085c10b0732075622e8172804310fc010844483330eac0ec410b833207543a284f909f611741928223021613540b9cabf00d1042e1688aa5021605cc03e410b80ee0cb4085419983aa1d14375870f08ba074c0cc835b064619f420a41d583a61d140ea86e9190d075622a84870c56075222ec74504410e1e1e885850b59074e0e981f5894224d20eac3951045074e47b88fb09c601a2099c37305ae229a00dc3d9145a0f5c03e83d5051212440b280950d4613cc2f483190bf23064312801b121607542e58227000e04cc46d81eb03a504ce1c3813283ab15dc0f081d503a612c40fa41d38ac2011424888e311b60a043f089391525006e00d825703a6172a178c2f1052a02620b6c6471126226c431897d10522464591816d160909261a28249001204bc1a74117822e117413e417d82fa15920c0c3d10b5a0604285854c8a97152c2a4458583021532102c12d040910ae21584cc81370114247806301350a8e2a482a30a8d15fe2a0807c830b04ac0c24579945a2fd21d0c50f0a8904e609c83a0873b04e41ce45278272149a294c1390a510e7e09c839e80db04e40364135827204d20abc15711810e6e1cd88c08a33146446041a3834623020d2c1a51181018e03188c082a30544460415582aa2302033c0671181037e06f88c0836706cc46041ad835a23021c6c38d11810dfe1bf88c087270e4c46040d581aa2302035c06b1181148e29188c0825f04bc4604147828e23020a6c14d118104ae09588c0828b0514460412d825a23022a7c7110a9d0f8e38883e28a9b1c442a6430b8e220c2a2b2c7351229152639589148a8f1cbc48a45458e5a24522a1c731122915062a289148a7f15e448a43b3876624521ebc3d712290f661ec8914879f0f3c48a43cd879a2452290c5471229146e2a48914876b0ed448a43c9879224521e5c3cb1229143e33089148a1b196448a431986322452284c723122913ce393891489db1ca448a44cb8e4224521eac3d51229131639f8914896f1cdc48a44898e7624521d3c3a7122911de378891488a31bbc48a43738d9224521b1c6cb1229062e36c818a84170d8c10541c98d7e0722012c37700490a4e0f5829285330dcc14c4447803a23b21b6c2e106d903ee36280fa88830de42d741cf803a073a0b0c3c102c110b600e876e86671bdc4a142d38dea0cca0b2c2d302c9002617a800887530b4427942e385e20b8a048c9b9012102264bc8088812b0b4c04a42cf803a2fc20fcc6e903f100f62eb803c846f186c25b4209841208da15cc28b0e0107e630f8b0282b7056c0fc4265803a14142e780cf11f5078e16c81d7003a00a40f189171002200c49f891f004a0c544ab89368107007416786db074a0b6400e8029127e1fc41328315014a27fa02bc01d17e224944028d4b11321f843e882d903ae0ab448b826d163a0ebc04180570f6509961b68a4f04c9072e00e833f02cd071e0e381cb05710a3e1478af080030b6c0eb801d10161f941d482ff05fa1e443df801900010dae6a5865a86d314fc48a435583ae22c200ec01d1ad60dac4608521067b23ec00788b0803b35ac1b588c106aa0da41a9801d00ee018c475833d049a188c389827a867b0dac4608d651ad500761aa801d11d508662bf8914803b0dac460801d1ad61bb41b48353085a04ac03e833d043110b61b588c1003a35ac6a689fb0431107e1b085b50b9d0f7606680bd12510ef62b08b890b06161c47b85bd07fa111a0ddc1db091a06ec34c411988a204621d8c4d702d10e2603a8c2b186a0bf21b6c3a50625018603b871300c2080413f428586260a140c7435986b209e21a2ca3311810cfe4928112867b09143344333849a0cf2179c58b12290bbe28284170bae28ac174c51108a90b5e2a08914859f1b6c6bb40338186032c01942c782be236a15dc5031335026604c868084e732a443982c684c7199c4a642518a7a157a121cc3d118108fe28788c0824f143446040e58762115a009c2450bbe0b52008c2d90df215dc2d988ef00a62454488888f0022039447580810025039616c83a50a06049c2ff889e802723bc2d9891500a6244407286f90aee223c00982d90fca195c17f88c1016a28cc13983890016142428c806708aa289c1268148815b0cd419b8243024a1c7a029c1db0b66245411f864300a616ac2a084550912) (ReplayFast.packedGroup 6 0xca446d81bd047a23ac36d865f08da249444c853f0a86143c44789aa847b197c23687e1127214fc14485470d520dcc1d3890109c223dc0ff891104d6312c33741ff85a20ad20dec47f090a00440db80f5006214fc1b9854708ee1144082c46508a903d6485801107460f2423f80f5020a24020b2c335066e08f415c81210ca1041632f83c911d60e8c19488db06c2077c67083bc81eb23ac32f82e10db60ca446d802906c203d4061846d0fb6249449f87f111320c4c19a89ab037a2a1c0e6828b0c0202b207ac01511ee0a5c68c403182ca11fc16b80111216197c48080f506ce184c17483650942136c47d84c706520cc42a082bd06d214fc46d839f03d604141fd87e1030e177c2ac893914fa0eac0188911184e07fa263c47f05ae35ea250c2d708fe121648084db077b0a5c47d42e98c26240432f88eb06520a2446d837709b60b640f588fb12ba1f8449c82e9061a312c1de891086cf0b5c008847f02ca240432f8541057a0da429f83290856236c1bc80c308da249444c836711d61b6c27088f7090a01f41d5848f911e098a1d5c50f075507fe203838303fd121624785eb111e1c0a1b3c53f051219bc0098349068e0bdc09a416580220f2447586db090e13b423f82d70a7e240426d84e10cbe23dc47d826d02ca1fa44478895052e0d9c381447f841e0042238c6d90dae1032215c1b7071e0fea203c3a708a20ecc2a242e9874e14fc2a2854707660da4174426d87460f2423882c8826703bc07a8133120105ce288850508aa11441d980e682830a24250401585ae0dcc0db853f0b62157c2438485036205cc2a340118022069c00a40118022190a00ac0150b0a23bc47d800f116201a4488821914ba242c19c88e30282039c34983b3197e266a0a0c58511de23ec00788b10672238c00a8069122224044cd86c5055a242c304801d03d632fc14082d90fb61f8449f87d101f6099c136829100aa014402e83a306260c5414581cd01f224f202ec3a7043229742938544802b1614477890b11f6003c45880691222086452e832b064e236c014801d0522033c47181670fb6218c00a837305ae039c2a3864107461a4c43b83b301de15842df842a802b003c458832705220cac46d88e302ce1f6c49f80691222240426c88f70b16059c3ed802905b2126c2b089670b7e197449f80fb124a201400e84c7002a1d8c2778536802b059c3ed802905b2126c2b089670b7e197449f80fb003a033c26c8925100a1f8441489390fc6253c3d6883d098e1d8c3bf875f105e1de400a85fb0c0e262427a814100ba12e200ac5bf0ac2126c01485830b0205d420380f908fe132400a86188b17086452e83a70706162c29385488b170e9c19588db11c60b64014821914ba0da4293854507460c4c109832106221a3a28ac3190a291616477833d0023242c00888ee856b014c2d441ed803a0b3c6158c1117ae0ad2008c327002104ae1a2812b03da01f2008c9130656236c00e801111c5115e18c84568a63069c489452787661a4a27ec4510a1a039a19dc07b067513ee1d985f689e70a2412444d5951e0cd2155c8051132040c6b682ab07cd0df614483d707410cee2a0837c83eb0b441ca853f03e906560ca811c833711f40cd833b13d21d5a041c29b01060344134424985ea0922269c2d7063d12861e4854684d70a242a183490a8e09ac1d341f586321a24650849303e911be0d9807c82570a241ec812a83db0a241eb81ec850f12dc143412b868a04ac1a5440188a2151a0fac3a7090e074c0fa43eb85ae151a1eac66311ed0dc6488890b0b8a23da1b1c067040225e413f846f0c3a0d6e0938454853b0c642a24265861e0e9c318863d07661144120c31b01ce10ca0fac319098a15120f6c2450691079625785310015076e00284d283ab014c341855b0d09062e492885d15c1039e16b83730a91029e16b80a586e625c2029c46f03b6075422a85ed0bd207d402988db014a23dc073854905ae029a073c0a511ee07d402988db06e6029e480832b09c222c2052c1db08de075422a85e903ea029424680e7014e150a073c3d90af1029e2a08578814b23ac052848d0bf201a448981d506ae242c348824111de0dc436d8703113e202c449893f03ea11bc22a85e90bda076c19c85dd06b615e447186890ac201ec2a086c305c20e941b682a5037e0df40c58315042e0fac45880e7014e2b52052c5f900d2244c0ea835712161a4412088ef06e21b6c381889910ba224c3f8893f03ea11bc22a85e90bda17840ed88f706720d6c47185c10ac22e2436182e1074a27fc2c081e503da062c18a80a5080224a2120c2ef00a707d4034891303aa0d5c485846f08aa17a42f6869103b617e4029837703d6023c3b388f70b820d6a0fac069122607541ab890b0d2216cc19481d991b6193432f41d583b607542d9808f048107560d884fd09f2076c03489130bf2075447181d903ea0d8c47784d50a8e236c1ea826511d5075603489130a0a23ec0d884fb09fa13e40ed81d512020dcc2a4854709aa0e8c46d8379019e2a6443b41d589fa13e40ed81d50a860a742a441d58a0a23ec26084f903b619f4287855f0352075214ec50511f613e4279829d0c52242c25080531336039a14ec50511f606c427c845303b601a4489846f0bf218fc293829d11b623bc073826511d613641eb837d11ed)) (q (ReplayFast.packedGroup 6 0x10ec1008027005e1c1c13f400591de075c04688b1000633b400188ef11f617341cd862300220cac46d809f11d60e945fd890106e61b0c52e870f0056024c27188f7008e114c1848005000e002a015c62305b200741cd8a5d03e616dc2b9824b054a1c4c28484cb04fa0fb40d1814d00562002003c4d7120203fc557811d02ee06b40a8871300fa091c13d4005808e0cac002800701be019c10082f9022e09fc35b87130966068c130409f873613cc04f80a38016028617b8204813f019c10086ac811b000c67688ef1b2a236c19e88fb074e0044046801106220ecc27184d711ee1044480409381be0354005408d89c6135c47b8901008e0e0c2d140858786111415b811c802f188c073400391de075c48988ef0022242c050891112f2365432f88db05b200a400e800311f6005c2de80930bf21804308857d05fa1f6c3f18925127e1eb442a880511322e145eb8827101a2f343d280f707de0e8c1d283e711d601fc04680850512027c47b8285137a26c204fc2890b7a25e421c85c1074e0c642b286850a5a12545d08064812716f404988b111ee011c6ca88db003a197c48889790e0a224c44f889d127e202c3f28855059e24dc0f081ef03ce028a049cd9511b6007432f82d90e0a027c5ad4017800623ec0b4813f0c2218046ca88db003a197c45880171126227c44e893f10161f943d78855059e24dc0f781e70126065c1418b2f07ba064404681ec802f244447b85dd008e184430085f911f6007432f82d912f229d45eb86ff080a23ac22686d30d2a205c43c8285032e005c0f081e70a7208e41ee8213194e200c3f48865179a186407c80e8802f0bf450787e3081a1eb4066801713610a16032812708aa143412685f70d0a1acc248812a82d304fc30886011b2a236c00e865f116224444bc81691126227c44e893f10161f943d78855059e24dc0f781e70126065c1418b2f07ba064423d81ed810a0a720b4c6110c02007432f8bd702d207b4653830703ce0f720f6c01d17ae1d74425880310a62e145e68b2f07ce11ec26e853b174105a653a88eb003a2f5c30886010bf2197c07084f3068a05a40f0853904fe0274033800a82d3007437f869517ae203401482d9088e0c1c1fe88030fd22f3407b83ef07ce01fc539812a827f365446d801d0cbe22c448889790ece07840f781e70e0a027c449889f113a23dc49f880b0fca215402385dd126e028e11c809304260a6459780bd0c3206443b0808d10822e8426184ea813f365446d81e703de007432f87051126227c44e893f10161f943d78855170a24dc049819705322cbc05e819102ea11ec042884909ba2e8409f84f10a75024e6ca88db0cbe24443c7809d013e20cc1d288eb09e60d141b1800a8007365446d801d0052197c16c88b1122225e405180030c0218442bd857d05fa20ec3ed892501a202fc49f889909ae2f5c20289290f2a207c0b484e3042a171a001c5bd003a00a432f82d90e0a224c44f8899127e202c3f2885d170a0b3c6158d8703c2079c001875b09ae1f1c3cb816901fa084c4198239075a011c049821a8147365446d801d0052197c16c88b1122225e427188f7008e177405186010c2207b4449889f127e1f941678c2b1b0e07840f3875b0472135c3cb821302d107b600e865f03da2f5c37f84050fb624942268695102e218c4028879179a135c07440f787d20a12074c8f700522444480842f0812168460586528147007401482d90ece1c140f081ef03ce224c44f8239127e1f941098c2b0eb61e5c1d840a19162242c05085bf0b8a23bc0088d9511b6007430280a30e0a227c32b865e8147365446d801d0c0a19b407488fb0b3223dc34f80f711d6028c14d40f7874e0a24032812708aa101c1d983d90a9503a600e86050e0a227c40587e519ca30ac32f82cf02ea0daa050c90b11de365446d80a11162181400e8705113e195c6c140a1916223bc485801105a603a46ca88db003a18143b381e703de12d405080e1121623bc008801d0c0a1d9c0f084f311ee011c382889f1016339415e809d0016019c54d40e99216365446d8011003a18143b381e703de12d407480a1814223aa074c01109e6197c23c843912160074302876703ce0784014866d10be0a9415482b101d2224c44f893f10161f941b589370f8605d4172809d0426086c0058305007608e2074c2b105520074302828d17aa101460883e7101a1f540ba818f01ee03a2169c6051b2a236c00e88fb0e0a226c4148a1d113e1f944058767185622c415ec01d02ea0dac6c140fb89d603ec2618a2108fa154a15bc097092d0a764f4813e847f0e9c14e41ff8d6a2ea20dcc4b71221007e1cd870f047e007a073c3b305a5028e0f781e7014300a416d86db0a06224c44f87f110161f945a68ce505fe1e3c05180a1134100c60d6812a8023004429f803114ba039c0de82b681cf00441e483290062297429f81a703fe0cb445880691222242c14888eb02a609ac073869311b606e41d941ff8062004429f85070a2e07fa15bc32d1162069c135cd6f120108f60948cad0c7507fe15b8454806300c448941bd86e60faa07ac2c3085500c623f80110a7e00c407a890b0652236c0de80c3047a23ac135890109c207fc47b426b802200c407a853f06e6151c23b845108aa09ac2ef846483ff07fc247426b9216004401880f508fe) (ReplayFast.packedGroup 6 0xe40d281b307f201f4095824505ee0d1c0a282750402002a01cc00509e60a24001838f058602141a5812b069204b40978063049a002c22a803900c102160018005058613cc1c7801b0df20bdc0058067040209fc13a844f049a0962040c90b00360d8400886050a06227c3f280b905b60bf40f380c711261d5444e8855113620a43f8893f0db6000c0028029021e0f9432f841f1642019404081f1036a1e04147819a8103242c00d810f00221814001841f000a0b0c1b08503113e1f9405c82db05fa224c0ba81e1127e19b42de85bf06e2020403f85cb076e0772040c4970102137c4808429078608aa040c3b306b501ce1c783a307920f2c24383f511d6063403183610a0609c444f811f0fca2a840ab406f800a000c1c780590036004448884c50ce201cc475806f05aa061c0d281b300fa143c2a1852d14ea13a444e88f710aa15e4239855280df19c4262838f090e0fd4031806f11ee3464093806508aa1a442868c8d04fd01de287868280e70f241c784c500e60b5435481b30255016610780028037006c48980050006122452e852e8037006c322801080ab139445840418912244a002c0550082001448540418082000c0858a5d0912016447583c90702101c11e405991b6197c16c807706ea242c0f5801b1162030c18187db127e004427288fb09be240402080030216122402c84071269016616c890b12221824014804100060e8c243831500fe03bc02c83d106e101de37c8cf7003622c4272801080b30b6c1ba81eb05fa28340c587db0fea24fc0b287fe80ab0ca4001404180060ca4485801b00060044020807711b60dd40f585610cbe244c45880810c26052c0c980c30fc61f8449287ad127222640a18cf30b0e1c0c02a8059096a11c203bc8db03d601dc4888c4b10c21f94040c8db0cbe29b4489407791b607ac16888b10cbe244c3098a6d124a226426f890106e6158c039c4c505120f241bf837d07f6151c0bb846e8083006c001801112160f5446d80411222197c16c82ed11b6312c43087e503d633b4028c8db0cbe16d44df404194ba122446d88b10cbe19142b7807109be1f6c480893f06e6010404288a7049e151a020ca5d09120f341d0401b865a000a003c3770e09000e47783550656075c458800700060044485801b000b244c002865e8037236c0f5836f032e197c1678925100a296c46d804111f6297448881b90ade0e7400d8395063208fc1a083d9046e28b4285829e803724440dc81eb0cbe0b3c3f089390fb624fc52e801b11ee0c0449a850d013e15142a483a307b220cc1ae80ef1301006e2b080470bba002400d830d0886118c1fe85870bf2142c22a84bd0a1a1a0c2a182bf145a28ec305404191b6010432f82d909c6135c47b8901081224441568b9e8083360c46d80cf03d600a41b78197197e0b3c48881b90fb61f8c49284e309ae24fc3d6880511ee240409e814300aa014400488eb13a20db40908123054e287a004c3730bba297400d837d010a151a003c8ef001223bc0eb88b11216000c46d8007002201cc67688ef0cbe0a043ed893f0fc224e425b81eb14ba23ec02085dd17f624041b980770101021625b85210a36306404a807c810312dc52e85450a92060c51686831832148455f40778a1a1732020c65f11ee2c1c1d38395063208fc22f85490746024c0c18833145a03bc28a8ca1092a025c0204073800e33b46c188ef0006244415680111216182446d81eb003a001c52e8189197e0a041d183a5074e1f6c3f0892511d60d0c49f87d1100a0e34023838304ce339411d836b0d420d1c3e182f50572024c30c80ef0a46173404283b302f9001e477800706a9005e144812d0d6e0d2c1a783d70bea095a003c90b0006244c32f832b000b236c16c80808007004400188ef000a001c488862d096e115c4bc828714ba197c19c88db002e0e2c475801f11f6147449a850d0d061a1c2ee849500ee24ac2a2854306e60d7200fc01d0d86065c0b380cf0fb61f8c492893f0f5a20141b6813d0286274410b81211af9005e488862d0e1d001e48884b714ba007a002c8ef000a075c325400591de0044001890b000a001c1a98397071623ac1d2819711b634ec47d8935032e0e940e78b2f1006247c53c80cd017a0b3c0f387550f2610b410981d70bc2005c039821701fa0e9c18883b3098210da00bcb2f1006247c53c80cd017a079c3aa87c102ea201c41488010fe20a4c10d82250b7e04940908b27143a1542003c8ef000e0d52004c1d71b29001e4778011000a065c0018a5d1216043c19588db003a0b6400385bf0cd6005c47d80db0cae2164384802b087200244758cd9074a200440181cf085a24fc48f8215059e0bfc0f780bd0ec2210407d4009926a142c28e8009011900ae47b802b013f1374048c37312010236201824d0656236c023808d07461aec35081ff001502361268197165e073c40180ef123e047416781e10dc602440b8871280570c0447b847909ba154c63087cb1201005e16c801d032e033c69d8167173e0e941d787e30fc20ac43d6894f127204f434d878116ee269c205825f0971001e19588db05b223bc0088005032e0c240018a5d074e001c47d802b126a0c441d980170ae623ac20183a5085a084c21b869f0902076c17c402b8a161c1a003c32b11b6135c2718b9f120223dc15284f70786)))) (q (q (ReplayFast.packedGroup 6 0x31e0fb8002818b175c00140c38836000a05cc635000502de20e8002815f163400140ad8842000a051c5910005027e2cb8002812b15b4001408d8ad6000a042c629000502062ec800280df1894001406b840e000a02fc4130005012e20b80028073176c001402d8096236c177832b0c4e00e4001830f070a28dc1dc802c8073189c01c402d80060c3c1c28207005a164c1e98433083a074c240401b80060c3c00d404b85de175201cc003041a0e9c1878385146e1b44011845508ee12a425880d3001500b600183a7061e0e1410382530b260c6c20e8319076618f200dc593083a0992009c44b000500462bb80038672004c04288e3000616cc107806f0022000c2d9805f0722012c00d8647002602540d7810f00d6240401c88eb005a0f5201cc03911b6030c001835f03822284163402d8872004c01c81931216004400185b30722012c00d85bf0c8e0b0c01684c101021f6c3f0886312fa20a4535819f085e205c593808d0a660f04079816102dd020601c88db018600444df81e10dc624d202fc09511b6000c2d9803900be244a037c8e3000616cc107801318b2025446d8013000601bc489818118b901be00185b30072017e10e889f0fca11b41074039800616cc02f8ced0071017e19c805e80c3018c13f405f9226238c001801100720ca446d83e500be01bc48880610ce20e3c121861d049a09ec031814d0e7101be001890b0b7e18142b086d5002205b437d405f80be00e2035c4df0025018605788ea80bf083c0098c590026000c09384e9070e23da02dc38f034a06cc15989bb00fa0914037827a809712d401cc0850027004c47d80610cbe016c37c80130022000c01688ef00721624447843511621b54485854d04d61bec02585610b7e05b2025c01307060f0c2ad84148073016c37c8003005a23bc01c8011071e0b0c07a804b11d626ec1e3805100c6017c28c80530c7209340a480a280bf018c13d824d0a3206c422a404b9162000c01688ef007206dc008832911b6032c02d890b06c2253426d87db0fc22494480893f0fe224e444c8ca90b4e2fa4109823b1222012c348805f091a0942025c003005a23bc008838f0586242c1d4827704f623dc02f81e1046201ac583804a80b700e414889128073197c01c8003005a23bc17788b100061b5401688ef00b611b44888925113226ac2fc83a90a9900e601c80810022244c28387068103000c01688ef122615d4094403991d6242c01c809511b6033c4a682630fb6180430887f10102197a04ac003011f00b419488ee8073000c485802d11de22c406282ef06be2cd43ed87e30fc224fc3f8894f1272244c034891109b6197c13985a7051607340478039091607bc20582e6811f242c30385fb01030b6c1af80030dc200441dd82730b4e0a2c040403980060eec48589c3007102360088003121615843238919036902060e680ac80b324fc0e482c91201004e0018059000616cc00988b10cbe0ca446d8531052e016e485800306f211b44a88be880a3092435c86f70dea01ac22a4013800616cc19689110b1200444bc80810cbe0ca415a88f70026162400885110a0a1a44072845480970f8422a401391b60b6445880030d7e162400889790daa242c25a85610b821384028829708da0de406187db0fc61f8449f87f112ce1eb449c8c6700b623ac0fe86370026061c1a386cd023e012a02dc3bb141632a4046833680a3242c2e0856105b2000c36a801106a60e3c3378051018623ac3ed87e100b60eec49f87f1127211043ff833718ce02360788215024a0efa040c91100d2244a028c35310e20e3a010c245068d004604780111226069c01088f7000600b447784e9041d004601088f711f6004417d84e71b2d0046001802d11de23ec01088f70022242c46d81eb059a21843f2832d00a100860478003005a23bc19480211226069c04688db06ea197c00180950102025e26f81811201025600882d9197a242a010c003005a23bc19480208073242c2b080030c8e0b8437086bf0fe2218c4be8039066e29ac38e849d024210bc2dc85348043244c008890b11b602341ba865f05b207ac47d80cf06061f8449c8c4b07061f6c49f8003005a23bc336820f19e615d426d89010786025447583810a020c7c28b85550041025613981c314150236046808f800600b4477865f0652000c485864d11b50236489829119de02166798081800600b44f14011802216cc0014071811e0ea201cc6e10d390046194800300220764485401191b6244c001802d11de00e400d838111d62444034801106ea197c1dd80611162030c03881930fb61f8c3f887ad0416050a030c00300b300b44cc4039922624440348003005a23bc19680548037244422e88fa8023236c00889130006197c16c819d12150046001802d11de2444034874507260cb41108644800b0dcc23b85210a8d000e001832911b6006c01c8059000a000c008890b01860de419c80610c0a1c14039c89f0fca0b1a030c0c306f2064c48888e3058e13143ed87e3124a1eb444c84df027a240408f837300e623ac14483c90cde1b1c12d837d0696151c0bb82f70a4201f4005869100c101ce061819306f204f401486db016e098c09281590bf2180422b875d0ac206fc272878680df05141a34039800a000c1c780591216006c037866d0c0a01cc04088eb09e6) (q (ReplayFast.packedGroup 6 0x106160807700f900de02a803680430dfc01c82c303ce00b4028802308aa1bdc0978041078a0082020c0010072089c2e58239026200fc0054037806e23ea016c1e7007202e401640378652244c01b80390096236c121804102ea2442020c65f048602340c581e10d1500de01c81e7036a008c1ad40018672000200dc191012e1c3a009c0c30402032a007c0c30402027a000c041001e145c00081610026023c0208507001d004e020800f0036086428b819100ba141c06f84550e1e05341d980c703e202ec0e6400f8036010403c8911015e23bc00088fb001e238c48980d3000223ec05788ef001e22c419580410162004c28c84548027006c05788ef1226238c02080791222000447d88db002223ac14480b10246003c1d383b301b61834156802500ae200c0f481e3006e0fcc1d183af0f661594009807f0afd036e00d81c301cd02c64898041003601e405788ef000223ec007891111c602c4069cd950396236a058c041036102be1948913065a000447d88b119fa22c446d801b11c601040b08383015e134c00a87e9123e11b2057c00104d622c2047c0df02da044200dc5b3065a010404785170002058400d816d0222025e28380de803722c40478191000205841358399043e0f0c0f2801b0d6d023e04780af1226025c36a85b312260cb447188db000223ec45880b10c1a0ddc37e8951178d02c60e181be815f244c47188db05b21b5400088fb00821a9c0d840978b66025c19680010137153447d409792220b4402084350569020e2ba81c880f30c641ca82f300f212340a18181064501e603c816106320bcc0c681d280f30e9c0b0831905e60902031c53f058603d404d848680bf0e340c985cc80b30d1402c84ff02ae019c0318857025501660b785248083000447d84d709ca240427188b1010623da016c05f013d004e1d383b50025001e30680068037134405884608003010402c800101be0e9c00d819102c205b4099816502b2066c0d180f905ee00b202cc50b0001010604b85b2805b0ecc2fb816102da054412a401b839a000602c80008027088c0b440018002010448988e3005a0bec00988eb0036244404b8a4f11dd006e03c801a80270004020801280f3056c1d3801b02c20c641ca811906360c840e98433094e12040cc825505f2035c55784bf0a42062422a80af0bed004e03c8289074e05840b680d3002604b406381d10dbe1ada03cc289074e0c641ca801382c20c6c00d815b01a6117c06d8432800702dc29440018252238c489802d0026244403c88eb012e23bc076801b096a05840b680030002227c15d4079808201e2094c16102da079c0d24079874e05840b680d303ce10c403c83330015036e36f8480812f0cb400d4059864e006a020c01b064e016200dc339012e006c48986430082036c28580de81b705b40a781c9074e05840a8812904aa036a099c16102da034c25481d101be054206dc19102c2142c27d8454802f0bdc00b409780b2069c02c88b118ba025c458401b8df2006c0d08149005a01640f0802911c6190c4588a6d05b214fc09987db02e624fc480831704da084c20383a702c205b40fa814b0866036406d4081810224420a4c1e7003700b417d832f03e6068402c853f029205b40fa801a83e706840b0816d034b141403c41a191c6190c01680590342078445883a702c2079c5368925113207cc26f816b120224441ca8119063213140d281d30a4215220f9c1e703c20b641d3816102da068c2558127034a2444175856911d61b4c6bf41a582c2046418c84c503b607ca0d0c14907a9016602c85b2825b05b40b08165019617a405b863c80f3032c01180f880b30cb448981a5005a01641bb81e1034101660d2802d06ee238c4588059155611b202cc02d034a238c16c814911620ddc0b081f91222183450c889302da034c0b280cb016e18f42f4807900160164475812d05ee0dfc10841f982c20e540938188834b244c0f3802d11c622c40d2837908da249444c8a190bf206fa02cc3bb00b106960d2816d0046049c07c40039ab2000a0fbc51f000507960f2800281071c5c00140118022020a0f9c2f1000500f601e80028233046400141f183f2000a000c011000107be16e800283db11ac001415b82b6000a01ac035000507ae3998002809f013c00141e796ba000a0eec4a30005076e1ab800283b31af400141cf8c66000a0e6c45b0005072616580028387097400141bf8406000a021c043000506d6368800283671bcc00141af8d1a000a0d6cc750005069621e800283473084001419f8c9e000a0cec4a50005066e289800283271994001419188d2000a0c6c5fd0005062e30b8002831316ec001418185c6000a0bec0110ea104ee09d800282ef0fc400141759456000a0b8c295000505be2b8800282db0e14001416988b2000a0b2c25300050586187800282b3103c001415187b6000a0a7c26f000505361ef80028297109c001414987a6000a0a2c2090005022604480028287053c00140238046000a09fc59d000504f616f80028223044400141238892000a090c31d0005047e4c98002822f2ae4001410f8846000a085c4bb000503ee367800281f3351400140f798a6000a079c1fb000503c6623800281d328a400140e598a2000a06fcc1b0005036e503800281ab165400140d3946e000a065c5930005) (ReplayFast.packedGroup 6 0x23dc2e1866b0092027414b8113007e261449280cd009a2472024c001000a00d42d9800311b623bc489802b11c6010c0bb8301014e293c47582890c1a0ab43368505003a068c024804b03a20a5c08580d90076261409c85ef030e0652025c001000a00d435a86b10b66000c0bb8301014e05ec0d4804b01b22dbc4448891083205fc63e404b8d62000c28280a301aa03e41168b6e809300d400285b300060a5c288810f027211540058c9b01820f6409a4043800a000446d82d911de244c015801d005216cc001804309560a5c0d68113060223dc49288670092029c2e182fd038e2402021c0030a0a070c021802b0016071414b8049800a236c16c88ef12260074089803f124a033405e817d05f900ae00280030a0a24440ed85b3010200ac07880f90a1a08bc0ea402f8006069a015c0030a0a07b40c480f916c5000e01a832b006a000400288ef0006065c0178049055a16cc25a81770206202442a802a8007000c6774049800a000c48988ef19da236c32f8049003223aa024c1e7039e33b41c589350a3a039409d86e3058a01b200cc00105b2065c00e83a519b210b44018215123e0bf449b8019017a05f2017c0050006244c2d98911037201bc49a851d011a14340b880810131000e0208035000a00bc46d88ef0246000c05a80e1008b197c01fc33f08cd000e0028001006a23bc091802f0df205dc18088f70b8611e426e8045000600fa022c60d055a217a01fc005000200d40f38177060216cc25a890118c20dcc052810f024e0194114851b0016070c22a8713049603cc0aa8278805f00d401780b501c2038c06b81f7000a23bc48888db0cbe02040d18467014624941558084800700142d984b512023184001402f800200d400286f9096a244446d85b3010205dc18088f709ba240463084bf06e600fc05b802f0a5100fe000803500a20c041b984a7021e08a409381f7007e002a021c0ad16c6010a020cd95006f075c0194035800a190a019c00511dd008600285b2802b029c00a400586520cb4002401585ae0dcc2328aa50a550016458800511ee34640008021002a22c400288f70602029c6bc4021865a0ce400088b111b6001400a830111c60084489806901060a442ba8033003624441c088eb00020eec370864706ea00a40dd81df10ee1f6c48080ef12fa1c7429684cc8043236c47188b1000a23dc00a8049004206dc020891100a615740f740218092238c458800511ee236c00a803500820a5c2da802100aa23ac01b81b1038500d602486f911b6238c458800511ee012c23687db127e1384480809b000224441688015010200d447180050602011402d88eb073e282c31b80ef130213340c1853d07c6076c63d845480b7005402d89bb0926014c0f7405b800200541688035000a0c04029850503aa07bc22a85550dea17cc62684cd12ea0d42022c91105a2020400281e7010a04fc044862109260112025c005002a0a5c04d404189c20102024c00511ee22c46bc8015086a238c45888db0982010402485b5004223ac02a83f70095015646d810906ee01ca025c00106fe005400283010a3206c42ab84550d76313426686f5049a05e2010cae90041012621a84c1052e010600086d508da0de43ed8925127e25f444c8b23010e0102022c001015a07b402482a1061501065eb8bc317aa261a01fc0c70311000e1b98971097e13e4001403780b60e3c16a82c303ce01844dd4015865a22c462e8005865a0ca419c800111b6001400a857500360e0447582db0522020c1ba8029006e23ec03489111162054c47182c709b61f6c3f08925120224fc3f8897d01521f442b3803f19522c8432386e10776085c10a871d04160cdc09285351092211c4258759101a1e140f4860f055d00fe002857503220b5c0de85b1090d00de0d38004802b191400281dd12690016489832d065200fc0028015006e22c40a98041122223ec46d8ae30a7e0b5c1b981410b6223ac2438263037a183401681d2808300fc45888fb000a00dc29f848d018a136c48082d7035616c40298040806f00fc00a88b111b6054c1bc8036807f0ca40008055061a00fc00285110a7e14140258039023e10fc0228555090e150c22a85e901ed00fe0008055061a005436a88db06f21bfc0ce811f007e07440d680b500b901560028015094e07ac035805503d6018c46d406b8a22141429f82d706e616c422a84870801018e1bc80b5006f00dc55e405d913e1f94192815e800b0cb432489130c8a0174002405581d6015202ec4a701d607ac02ac0dd03ee01ac0c54005864a19140f580b5002a0014488805500ba0dec0b58037806e236a02ec00106e600e40f5801503ce00b40c580230a521aac29088a705462edc1fb807b069a159202ac1eb016a005402e805511b5017636a80050a9e00e40f580b50096005416181e7005a062c04f85290d4a17e427c86fb114e227c05587e5020e0d4c1634005807207ac05a8015027a0b4446d805506e6131402e80050a420f3c5db88a680bb08cc294405586f6087401bc89f0fca06ea00ac32d06520052010cb0b0001005601b89131162008446d83770cbe01c4488860d052e23ec5e389251132286400a826a8043236c14b85b50002015448881b70cbe0ce403180210c8e23ac57481c080ab02141d44037865a00da028c0c50096038408b8175035d))) (q (q (ReplayFast.packedGroup 5 0x173428681ed045e1a0a000c0210066000c0dc8191122201bc387806911c6236c1cd8715000223aa001c0330042238c46d801d1226000c00380ad015e0044475800b055a1834012805710061fa443e81e11a96245c1f983a3075e022c04d80370cee01fc025805111ee186402380ef00a6007c04a817b00fa15040c2400b804213cc1a281b10a32115405081d90086002a003c0211222000c65588e30102001c0198021122200bc47b804d1956244c46d82d9003a0094401800f008a02940478089124a1b64041889900c219e448081870029003e0108911005e23dc00780611201003e01080af122232ac16b84fd03620412003c0270075000e471800f0066244c00388db015a000c01840078066236c16c801d004a001c401889f19ca2e146a587e501561d7a001c0210072244c0f3801711d613cc00f800300561acc17b80130015005e01988db14ea09a414d83a51126016c49f87ff00ba01b40be400f922624444718017016a003c01ac0671201005e01988db003a329c49b8803124a022444c83fd17ae1bfc382813f0dae18544d4400f81022444018800f018e238c0108033007a074c04a837311b600a4051808503b6009425685210fd2067c35b8d551a5d003e471803100660084023837311b6003c0f081e7034629b414d806b095e249447580530556005c17b8147016500c603288f6804f021409f8979004d003e010804706e6236c16c8029024200f422a84ad0a420264267800b00e601dc0078a2d004a08e43f480968007000c02c402b806200d200fc09300690006015801f00010046008802a815f1c6401a4005800a0e72056c1cb005502ae1c4802a804b009401540a9973e00aa03ac0750055029e0018114814b059c0154037806e04dc000409f985600aa045c0370115027669d802a813700dc3d94099955e00d204bc88b0069023e353802a81131dac015408387fe00aa03dc49f005501e624d802a80ef040401a4073823600d2038c217000101b610a800080d703fc01a406789ae00aa032c4e30055018e001842480c313640154047808e00d202ec0bf0055016e068802a80ab12e40154053823a00d2028c59b0001013618080008097170c0004049806e03f2022c0cf0055010e1a280670276115201fc373011a00e407480a3018e05740f280168077000c09f8483011100be01a82f3067628b415a400f810a03140074027806a00040f3803b004e0d6411c402b91f6000e0178041000a00d447788db003a244c01580b501c2011401580351222000c07180d703ee02040d18505031100ae19c8005000200d447789130056236c00e800311c6010c156860d02ee) (ReplayFast.packedGroup 3 0x1c402780fb07fa00e402a80630d2e01ec00684d4800300c401a80330002236c47182d9000e0ab405480030982002c475800900bd002e019800111b6238c16c8007003a00a41d289171002200c404893f0fe2247c42a836d062a027c03a806d00e21d543c9818f0092021c0b18553066e089423a86e502190026010838d0b9a1c2401f40078066000c0e788db11c60b640f380070152065c0328019054a027447b88eb074600b40a2838b0dc6215c68f400783ce073c1cd85cd009e008c01c80a7046a09fa000c0210066000400181b903222444037870f00d2001c0338005120200240184007804202040dc891100de)) (q (ReplayFast.packedGroup 2 0xb5c06481bc8017002403088f6801300cc01088db11c6000c000821900be02943f1894f008a006c0c880390d261c3404680e901460ff40d1805505ee126403c80910d6d001e01080330006000410c851711b6238c16c801d00520a440d98045014a23ac3ed87e30d260e9449f87f1129e02342f0836d00da) (ReplayFast.packedGroup 1 0x2083390042000c00082190036001c00480050521002601980210006000410c819111c6236c00e805f008a0024026800b1202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h60 h64 h84 h92 h110 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z902 84),Z1724,Z2758⟩,⟨⟨(R u7 Z335 7),Z3830,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,(R Z2034 u39 39),Z2906⟩,⟨⟨Z526,(R (R Z4144 u60 60) u124 124),Z526,Z526⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),(R (R Z3182 u46 46) u64 64)⟩,⟨(R u71 Z749 71),Z1530,(R Z2562 u58 58),Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z948 84),Z1758,Z2786⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R (R u57 Z2929 57) u58 58)⟩,⟨Z602,(R u92 (R u84 Z1422 84) 92),(R u110 Z2374 110),Z3245⟩,⟨Z780,Z1552,Z2615,Z3445⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3732,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1032,Z1867,Z2806⟩,⟨⟨Z451,(R (R Z3977 u60 60) u124 124),Z451,Z451⟩,Z1217,Z2170,(R u57 Z3013 57)⟩,⟨(R Z677 u46 46),Z1475,Z2414,Z3300⟩,⟨Z807,Z1572,Z2650,Z3500⟩⟩,⟨⟨⟨Z285,Z3783,Z285,Z285⟩,Z1088,(R Z1931 u46 46),Z2841⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,(R u57 Z1248 57),(R u44 Z2232 44),(R u57 Z3118 57)⟩,⟨(R u7 Z714 7),Z1507,(R u57 Z2490 57),Z3327⟩,⟨Z864,Z1604,Z2700,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z906 84),Z1730,Z2766⟩,⟨⟨(R u7 Z342 7),Z3841,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),Z2051,Z2910⟩,⟨⟨(R Z541 u67 67),Z4154,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1341,(R u110 Z2359 110),(R u110 Z3198 110)⟩,⟨Z759,Z1534,(R Z2567 u58 58),Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 (R u84 Z998 84) 92),(R Z1763 u97 97),Z2792⟩,⟨⟨Z410,Z3884,Z410,Z410⟩,Z1191,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R Z625 u5 5),(R u92 (R u84 Z1431 84) 92),(R u110 Z2379 110),Z3257⟩,⟨Z791,Z1556,Z2620,Z3452⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3753,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1054,(R u37 Z1875 37),Z2813⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1222,Z2196,(R u121 Z3037 121)⟩,⟨(R u110 Z682 110),Z1495,Z2427,Z3310⟩,⟨(R u1 Z819 1),Z1583,(R (R Z2673 u20 20) u60 60),Z3506⟩⟩,⟨⟨⟨Z291,Z3789,Z291,Z291⟩,Z1100,(R u110 (R u101 Z1936 101) 110),(R Z2855 u103 103)⟩,⟨⟨Z485,Z4057,Z485,Z485⟩,(R u121 Z1268 121),(R u44 Z2241 44),(R u121 Z3136 121)⟩,⟨(R u7 Z722 7),Z1511,(R u121 Z2516 121),Z3335⟩,⟨Z881,Z1614,(R u101 Z2729 101),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,Z1749,Z2770⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2056,(R u57 Z2921 57)⟩,⟨⟨Z547,(R (R Z4162 u60 60) u124 124),Z547,Z547⟩,(R Z1362 u28 28),(R u110 Z2366 110),Z3211⟩,⟨Z770,Z1541,(R Z2589 u122 122),Z3415⟩⟩,⟨⟨⟨Z141,Z3701,Z141,Z141⟩,(R u92 (R u84 Z1011 84) 92),Z1799,Z2796⟩,⟨⟨(R u65 Z427 65),(R (R Z3957 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1202,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z637,Z1447,Z2388,Z3261⟩,⟨Z797,Z1560,Z2641,Z3460⟩⟩,⟨⟨⟨Z261,Z3757,Z261,Z261⟩,Z1064,(R u101 Z1892 101),(R Z2829 u39 39)⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,(R u84 Z1226 84),(R Z2220 u108 108),(R u121 Z3041 121)⟩,⟨(R u110 Z693 110),Z1499,(R u44 Z2442 44),Z3317⟩,⟨Z833,Z1590,Z2679,Z3531⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3805,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1113,(R u110 (R u101 Z1940 101) 110),Z2875⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u121 Z1276 121),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨(R u71 Z733 71),Z1515,(R u121 Z2529 121),Z3351⟩,⟨(R Z887 u20 20),(R (R Z1631 u28 28) u64 64),(R u101 Z2738 101),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z938 u3 3) u20 20),Z1753,Z2780⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),Z2064,(R u57 Z2925 57)⟩,⟨(R Z567 u28 28),(R Z1366 u28 28),(R u110 Z2370 110),(R Z3235 u64 64)⟩,⟨Z775,Z1545,Z2594,Z3433⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3710,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1019 84),Z1818,Z2800⟩,⟨⟨Z443,Z3965,Z443,Z443⟩,Z1210,(R (R Z2142 u46 46) u58 58),Z2999⟩,⟨Z652,Z1471,(R Z2407 u39 39),Z3293⟩,⟨Z802,Z1565,Z2645,Z3486⟩⟩,⟨⟨⟨Z267,Z3764,Z267,Z267⟩,(R Z1075 u69 69),(R u37 Z1906 37),Z2834⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,(R u57 Z1239 57),(R u44 Z2225 44),(R u57 Z3111 57)⟩,⟨Z705,Z1503,Z2470,Z3322⟩,⟨(R u65 Z851 65),Z1595,(R u84 Z2686 84),Z3550⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,Z2028,(R Z2885 u64 64)⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,Z1282,(R u110 (R u101 Z2304 101) 110),Z3158⟩,⟨(R u71 Z742 71),Z1519,Z2548,Z3372⟩,⟨Z895,(R u92 Z1649 92),Z2753,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3615,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z903 84),Z1726,Z2762⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1132 7),(R Z2036 u39 39),Z2907⟩,⟨⟨Z535,Z4147,Z535,Z535⟩,(R Z1313 u58 58),(R u101 Z2320 101),(R (R Z3183 u46 46) u58 58)⟩,⟨(R u71 Z751 71),Z1531,(R Z2563 u58 58),Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z950 84),(R Z1759 u97 97),Z2788⟩,⟨⟨(R u1 Z396 1),Z3881,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨Z605,(R u92 Z1423 92),(R u110 Z2375 110),Z3246⟩,⟨Z785,Z1553,Z2616,Z3446⟩⟩,⟨⟨⟨Z185,Z3733,Z185,Z185⟩,(R Z1046 u5 5),(R Z1868 u108 108),Z2807⟩,⟨⟨Z452,Z3979,Z452,Z452⟩,(R u84 Z1219 84),(R u44 Z2177 44),(R u57 Z3014 57)⟩,⟨(R Z678 u46 46),Z1485,Z2415,Z3304⟩,⟨Z810,Z1579,Z2653,Z3501⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,Z1092,(R u101 Z1932 101),Z2843⟩,⟨⟨Z481,(R (R Z4047 u60 60) u124 124),Z481,Z481⟩,(R u57 Z1250 57),(R u44 Z2234 44),(R u57 Z3123 57)⟩,⟨(R u7 Z716 7),Z1508,(R u57 Z2493 57),Z3328⟩,⟨Z869,Z1605,(R u37 Z2710 37),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3619,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z907,Z1732,Z2767⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1141 7),Z2053,Z2911⟩,⟨⟨(R Z544 u67 67),(R (R Z4155 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1353,(R u110 Z2361 110),(R u110 Z3200 110)⟩,⟨Z761,Z1535,Z2573,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u84 Z1004 84) 92),Z1765,Z2793⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨Z628,(R u92 (R u84 Z1434 84) 92),(R u110 Z2380 110),Z3258⟩,⟨Z794,Z1557,Z2621,Z3454⟩⟩,⟨⟨⟨Z247,Z3754,Z247,Z247⟩,Z1056,(R u37 Z1885 37),Z2815⟩,⟨⟨Z456,Z4013,Z456,Z456⟩,Z1223,(R Z2217 u108 108),(R u121 Z3038 121)⟩,⟨(R u110 Z685 110),Z1496,(R Z2430 u103 103),(R Z3311 u124 124)⟩,⟨(R u1 Z821 1),Z1586,Z2674,Z3519⟩⟩,⟨⟨⟨Z293,Z3792,Z293,Z293⟩,Z1101,(R u101 Z1937 101),(R Z2858 u103 103)⟩,⟨⟨Z486,(R (R Z4062 u60 60) u124 124),Z486,Z486⟩,(R u121 Z1270 121),(R (R u44 Z2247 44) u60 60),(R u121 Z3137 121)⟩,⟨(R u7 Z723 7),Z1512,(R u121 Z2519 121),Z3337⟩,⟨Z882,(R Z1627 u28 28),(R u101 Z2732 101),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z1750,Z2771⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),Z2057,(R u57 Z2922 57)⟩,⟨⟨(R u44 Z550 44),(R (R Z4165 u60 60) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,(R Z1363 u28 28),(R u110 Z2367 110),(R Z3232 u64 64)⟩,⟨Z771,Z1542,(R Z2591 u122 122),Z3424⟩⟩,⟨⟨⟨Z156,Z3703,Z156,Z156⟩,(R u92 (R u84 Z1013 84) 92),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2797⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,(R Z1203 u20 20),(R Z2112 u97 97),(R u121 Z2943 121)⟩,⟨Z644,Z1468,Z2392,Z3262⟩,⟨Z798,Z1562,Z2642,Z3469⟩⟩,⟨⟨⟨Z262,Z3759,Z262,Z262⟩,Z1067,(R u101 Z1901 101),(R Z2830 u39 39)⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,(R u84 Z1227 84),(R Z2221 u108 108),Z3105⟩,⟨(R u110 Z694 110),Z1500,(R (R Z2459 u46 46) u64 64),Z3318⟩,⟨(R u65 Z843 65),Z1591,(R u84 Z2680 84),Z3534⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3806,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1121,Z2011,(R Z2880 u64 64)⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,(R u121 Z1277 121),(R u37 Z2294 37),(R u121 Z3144 121)⟩,⟨(R u71 Z736 71),Z1516,(R u121 Z2532 121),Z3352⟩,⟨(R u84 Z891 84),(R (R Z1632 u28 28) u64 64),(R u101 Z2742 101),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z940 u3 3) u20 20),Z1754,Z2781⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨(R u92 Z578 92),(R u92 Z1373 92),(R u110 Z2371 110),(R Z3236 u64 64)⟩,⟨Z776,Z1546,Z2601,Z3434⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3713,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,Z1845,Z2802⟩,⟨⟨Z444,Z3972,Z444,Z444⟩,Z1212,(R u110 Z2148 110),(R u57 Z3010 57)⟩,⟨Z673,Z1472,(R Z2408 u39 39),Z3294⟩,⟨Z803,Z1566,Z2646,Z3488⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3776,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R u37 Z1909 37),Z2836⟩,⟨⟨Z473,(R (R Z4031 u60 60) u124 124),Z473,Z473⟩,(R u57 Z1242 57),(R u44 Z2227 44),(R u57 Z3112 57)⟩,⟨(R u7 Z707 7),Z1504,(R u110 Z2475 110),Z3323⟩,⟨(R u65 Z854 65),Z1597,(R u84 Z2689 84),Z3563⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,Z2029,Z2887⟩,⟨⟨Z512,(R (R Z4137 u60 60) u124 124),Z512,Z512⟩,Z1288,(R u110 (R u101 Z2307 101) 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨(R u71 Z745 71),Z1520,Z2553,Z3373⟩,⟨Z897,Z1656,Z2754,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z904 84),Z1728,Z2764⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),Z2048,Z2908⟩,⟨⟨Z538,(R (R Z4150 u60 60) u124 124),Z538,Z538⟩,(R (R Z1314 u28 28) u58 58),(R u110 Z2356 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z754,Z1532,(R Z2565 u58 58),Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z952 84),(R Z1760 u97 97),Z2790⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R Z2086 u33 33),(R u121 Z2936 121)⟩,⟨Z609,(R u92 (R u84 Z1425 84) 92),(R u110 Z2376 110),Z3247⟩,⟨Z787,Z1554,Z2618,Z3449⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3739,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1051,(R Z1869 u108 108),Z2808⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,(R u84 Z1220 84),Z2183,(R u57 Z3015 57)⟩,⟨Z680,Z1490,Z2418,Z3305⟩,⟨Z811,Z1581,Z2659,Z3503⟩⟩,⟨⟨⟨Z289,Z3786,Z289,Z289⟩,Z1097,(R u110 (R u101 Z1933 101) 110),Z2847⟩,⟨⟨Z483,Z4049,Z483,Z483⟩,(R u57 Z1251 57),(R u44 Z2236 44),(R u57 Z3124 57)⟩,⟨(R u7 Z719 7),Z1509,(R u57 Z2497 57),Z3331⟩,⟨Z871,Z1606,(R u37 Z2716 37),Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,Z908,(R Z1734 u33 33),Z2768⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),Z2054,(R u57 Z2919 57)⟩,⟨⟨(R Z545 u67 67),Z4157,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1355,(R u110 Z2362 110),(R u110 Z3204 110)⟩,⟨Z764,Z1536,Z2586,Z3401⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R u84 Z1005 84) 92),Z1773,Z2794⟩,⟨⟨(R u65 Z418 65),Z3942,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1197,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨Z631,(R u92 (R u84 Z1437 84) 92),Z2382,Z3259⟩,⟨Z795,Z1558,Z2633,Z3456⟩⟩,⟨⟨⟨Z258,Z3755,Z258,Z258⟩,Z1058,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817⟩,⟨⟨Z457,(R (R Z4014 u60 60) u124 124),Z457,Z457⟩,Z1224,(R Z2218 u108 108),(R u121 Z3039 121)⟩,⟨(R u110 Z687 110),Z1497,(R Z2432 u103 103),(R Z3315 u124 124)⟩,⟨(R u1 Z823 1),Z1588,Z2676,Z3524⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3795,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,(R u101 Z1938 101),Z2859⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R u121 Z1271 121),Z2276,(R u121 Z3138 121)⟩,⟨(R u7 Z725 7),Z1513,(R u121 Z2523 121),Z3339⟩,⟨Z883,(R (R Z1628 u28 28) u64 64),(R u101 Z2734 101),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,Z932,Z1751,Z2773⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R Z2059 u103 103),(R u57 Z2923 57)⟩,⟨⟨(R u44 Z553 44),(R (R Z4166 u60 60) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1364 u28 28),(R u110 Z2368 110),(R Z3233 u64 64)⟩,⟨Z772,Z1543,(R Z2592 u122 122),Z3425⟩⟩,⟨⟨⟨Z159,Z3706,Z159,Z159⟩,(R u92 (R u84 Z1014 84) 92),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2798⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R Z1205 u20 20),Z2117,(R u121 Z2944 121)⟩,⟨(R Z647 u69 69),Z1469,(R Z2404 u39 39),Z3263⟩,⟨Z799,Z1563,Z2643,Z3471⟩⟩,⟨⟨⟨Z264,Z3762,Z264,Z264⟩,(R Z1070 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2831 u39 39)⟩,⟨⟨Z467,Z4019,Z467,Z467⟩,Z1228,Z2222,(R u57 Z3106 57)⟩,⟨(R u110 Z698 110),Z1501,(R u110 Z2463 110),Z3319⟩,⟨(R u65 Z847 65),Z1592,(R u84 Z2683 84),Z3545⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3816,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1123,Z2025,(R Z2881 u64 64)⟩,⟨⟨Z503,Z4106,Z503,Z503⟩,(R u121 Z1279 121),(R u37 Z2296 37),(R u121 Z3149 121)⟩,⟨(R u71 Z739 71),Z1517,(R Z2537 u97 97),Z3353⟩,⟨(R u84 Z892 84),(R u92 Z1638 92),(R u101 Z2745 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z944 84),Z1755,Z2783⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨(R Z594 u108 108),(R u92 Z1375 92),(R u110 Z2372 110),Z3237⟩,⟨Z777,Z1547,Z2607,Z3439⟩⟩,⟨⟨⟨Z182,Z3716,Z182,Z182⟩,Z1025,Z1850,Z2803⟩,⟨⟨Z446,Z3973,Z446,Z446⟩,(R u84 Z1213 84),(R u110 Z2161 110),(R u57 Z3011 57)⟩,⟨(R Z675 u46 46),Z1473,Z2409,Z3298⟩,⟨Z804,Z1568,Z2647,Z3489⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3778,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1079,(R u37 Z1912 37),Z2837⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,(R u57 Z1244 57),(R u44 Z2228 44),(R u57 Z3116 57)⟩,⟨(R u7 Z710 7),Z1505,(R u110 Z2476 110),Z3324⟩,⟨(R u65 Z856 65),Z1598,(R u84 Z2692 84),Z3564⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3827,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1127,Z2031,Z2888⟩,⟨⟨(R Z515 u3 3),Z4138,(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R Z1310 u28 28) u58 58),(R u110 (R u101 Z2310 101) 110),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z746 71),Z1528,Z2554,Z3380⟩,⟨Z899,Z1712,Z2755,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z905 84),Z1729,Z2765⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2049,Z2909⟩,⟨⟨(R Z540 u67 67),Z4152,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1339 u122 122),(R u110 Z2358 110),(R u110 Z3194 110)⟩,⟨Z758,Z1533,(R Z2566 u58 58),Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z969 u67 67),(R Z1761 u97 97),Z2791⟩,⟨⟨(R u1 Z402 1),Z3883,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1184,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R Z621 u5 5),(R u92 (R u84 Z1428 84) 92),(R u110 Z2377 110),Z3255⟩,⟨Z788,Z1555,Z2619,Z3451⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3752,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1053,(R Z1870 u108 108),Z2811⟩,⟨⟨Z454,Z4009,Z454,Z454⟩,(R u84 Z1221 84),Z2188,(R u121 Z3036 121)⟩,⟨Z681,Z1494,Z2420,Z3306⟩,⟨(R u1 Z814 1),Z1582,(R (R Z2672 u20 20) u60 60),Z3505⟩⟩,⟨⟨⟨Z290,Z3787,Z290,Z290⟩,Z1098,(R u101 Z1934 101),Z2850⟩,⟨⟨Z484,Z4050,Z484,Z484⟩,(R u57 Z1253 57),(R u44 Z2238 44),(R u121 Z3132 121)⟩,⟨(R u7 Z720 7),Z1510,(R u57 Z2499 57),Z3333⟩,⟨Z873,Z1608,Z2722,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,Z909,(R Z1735 u33 33),Z2769⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,(R u7 Z1145 7),Z2055,(R u57 Z2920 57)⟩,⟨⟨Z546,(R (R Z4159 u60 60) u124 124),Z546,Z546⟩,Z1358,(R u110 Z2365 110),(R Z3206 u122 122)⟩,⟨Z768,Z1540,(R Z2588 u122 122),Z3412⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,(R u92 (R u84 Z1007 84) 92),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2795⟩,⟨⟨(R u65 Z424 65),Z3945,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨Z635,(R (R u92 Z1443 92) u124 124),Z2385,Z3260⟩,⟨Z796,Z1559,Z2639,Z3458⟩⟩,⟨⟨⟨Z259,Z3756,Z259,Z259⟩,Z1060,(R u101 Z1891 101),Z2824⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,(R u84 Z1225 84),(R Z2219 u108 108),(R u121 Z3040 121)⟩,⟨(R u110 Z688 110),Z1498,Z2435,(R Z3316 u124 124)⟩,⟨(R u1 Z827 1),Z1589,(R u84 Z2677 84),Z3528⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3800,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1111,(R u110 (R u101 Z1939 101) 110),Z2866⟩,⟨⟨Z493,(R (R Z4076 u60 60) u124 124),Z493,Z493⟩,(R u121 Z1274 121),(R u37 Z2290 37),(R u121 Z3142 121)⟩,⟨Z728,Z1514,(R u121 Z2525 121),Z3341⟩,⟨Z884,(R (R Z1629 u28 28) u64 64),(R u101 Z2736 101),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,Z935,Z1752,Z2776⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R Z2061 u103 103),(R u57 Z2924 57)⟩,⟨(R u44 Z555 44),(R Z1365 u28 28),(R u110 Z2369 110),(R Z3234 u64 64)⟩,⟨Z774,Z1544,(R Z2593 u122 122),Z3427⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3708,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u92 (R u84 Z1016 84) 92),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2799⟩,⟨⟨Z441,Z3964,Z441,Z441⟩,(R u84 Z1209 84),(R u44 Z2119 44),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z650 u69 69),Z1470,(R Z2406 u39 39),Z3292⟩,⟨Z800,Z1564,Z2644,Z3477⟩⟩,⟨⟨⟨Z266,Z3763,Z266,Z266⟩,(R Z1072 u69 69),Z1905,Z2833⟩,⟨⟨Z470,Z4025,Z470,Z470⟩,Z1235,(R u44 Z2224 44),(R u57 Z3110 57)⟩,⟨Z699,Z1502,(R u110 Z2464 110),Z3321⟩,⟨(R u65 Z849 65),Z1594,Z2685,Z3547⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,Z2027,(R Z2883 u64 64)⟩,⟨⟨Z505,(R (R Z4111 u60 60) u124 124),Z505,Z505⟩,(R u121 Z1280 121),(R Z2299 u46 46),(R u121 Z3150 121)⟩,⟨(R u71 Z740 71),Z1518,Z2541,Z3359⟩,⟨(R u84 Z894 84),(R u92 Z1639 92),Z2748,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z947 84),Z1757,Z2784⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨Z599,Z1393,(R u110 Z2373 110),Z3241⟩,⟨Z778,Z1551,Z2613,Z3443⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3726,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1028,(R Z1865 u108 108),Z2804⟩,⟨⟨Z450,Z3976,Z450,Z450⟩,(R u84 Z1215 84),(R (R Z2167 u108 108) u122 122),(R u57 Z3012 57)⟩,⟨(R Z676 u46 46),Z1474,Z2411,Z3299⟩,⟨Z805,Z1569,Z2648,Z3491⟩⟩,⟨⟨⟨Z284,Z3780,Z284,Z284⟩,Z1080,(R u37 Z1915 37),Z2839⟩,⟨⟨Z477,Z4041,Z477,Z477⟩,(R u57 Z1245 57),(R u44 Z2230 44),(R u57 Z3117 57)⟩,⟨(R u7 Z713 7),Z1506,(R Z2486 u108 108),Z3325⟩,⟨Z859,Z1600,(R Z2694 u124 124),Z3566⟩⟩,⟨⟨⟨Z334,Z3829,Z334,Z334⟩,Z1128,(R Z2033 u39 39),Z2890⟩,⟨⟨Z523,Z4141,Z523,Z523⟩,(R (R Z1311 u28 28) u58 58),(R u110 (R u101 Z2311 101) 110),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨(R u71 Z748 71),Z1529,Z2560,Z3382⟩,⟨(R u84 Z901 84),Z1723,Z2757,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
