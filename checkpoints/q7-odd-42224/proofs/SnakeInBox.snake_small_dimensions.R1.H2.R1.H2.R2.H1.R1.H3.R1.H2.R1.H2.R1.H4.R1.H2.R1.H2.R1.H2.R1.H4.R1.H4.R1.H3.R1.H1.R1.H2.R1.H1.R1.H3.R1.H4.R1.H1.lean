import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 3020234789) (lf 1925325) (lf 1135039063399416012)) (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 7986798647)) (node (node (lf 47830836371475) (lf 12482895930) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607889) (lf 51132995575837) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 16644735060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309023) (lf 1603338648525766692) (lf 3490121))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 14027432133) (lf 1080995317913796814)) (node (node (lf 10805715081) (lf 138548935098396) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 122060287959190) (lf 208915598884972)) (node (node (lf 7896026205551422750854) (lf 123158187999296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691307031) (lf 9298154428528259072156) (lf 3293467)) (node (node (lf 10671579287) (lf 16913465468) (lf 10671579287) (lf 10671579287)) (lf 106115691421873) (lf 1071984270166769830) (lf 3424597))) (node (node (node (lf 1122439) (lf 1105992) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 53331750395977) (lf 132507192107185)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 136904298930391) (lf 141304224751809)) (node (node (lf 720660063086346376) (lf 16107724912) (lf 720660063086346376) (lf 720660063086346376)) (lf 11585104751532957909034) (lf 1843297) (lf 3457325)) (node (lf 106113677910173) (lf 1613893) (lf 136905372803241) (lf 3490145))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 1080978823360118928) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 105565330604086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 14832853147) (lf 3293443)) (node (node (lf 102815008776339) (lf 14362001487) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 9445746397716005191840) (lf 3359035)) (node (lf 1335331) (lf 44535120453701) (lf 8389501035) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 1925315) (lf 1957999)) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (lf 11068532857727317475340) (lf 1761367) (lf 16712016089)) (node (node (lf 84023517438318590189256710) (lf 123157785346106) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 139103322218715) (lf 3391763)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 61029942616135) (lf 3260747))) (node (node (node (lf 10000343173) (lf 10469212167) (lf 10000343173) (lf 10000343173)) (lf 96218610196643) (lf 13758931085) (lf 1974385)) (node (node (lf 14027071633) (lf 105564391079976) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 53332287348821) (lf 208915598770268)) (node (node (lf 2214797335) (lf 138551351017536) (lf 2214797335) (lf 2214797335)) (lf 12752183462) (lf 6510338139) (lf 3178785)) (node (lf 14966579351) (lf 141300197744801) (lf 7047274569) (lf 3359063))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (lf 89464347790445215167578120) (lf 53331750363153) (lf 132507057856721)) (node (node (lf 46730922074131) (lf 13087637548) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 123709622493337) (lf 141303956250849)) (node (node (lf 972865490711117960) (lf 16913031292) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015911211163) (lf 12986944728738600517712) (lf 3309873)) (node (lf 123708011454623) (lf 46734143692805) (lf 1925227) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 105563317338136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 6107619411) (lf 811091)) (node (node (lf 86321931657349) (lf 12214460470) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 53332555817045) (lf 3449251)) (node (node (lf 1286173) (lf 15435874383) (lf 1286173) (lf 1286173)) (lf 1135012671898730668) (lf 843875) (lf 3277119)) (node (lf 6644129827) (lf 57730333745221) (lf 7584194605) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 303109) (lf 5436448837) (lf 7584210991)) (node (node (lf 5435957261) (lf 10469572636) (lf 5435957261) (lf 5435957261)) (lf 103915460010125) (lf 103367511405016791359471638) (lf 8389615723)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 139103053766813) (lf 3326231)) (node (node (lf 6375596059) (lf 131956428636256) (lf 6375596059) (lf 6375596059)) (lf 105015911309471) (lf 108203214782563847118569510) (lf 3178833))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 647239) (lf 62129722499121)) (node (node (lf 1543675923) (lf 11274936360) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 53332287348761) (lf 7449862207)) (node (node (lf 84628054144109948558278664) (lf 14228676692) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 532535) (lf 6376087639) (lf 3260711)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 57731273269289) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 15436144742) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 1946361877) (lf 116559775957036) (lf 1946361877) (lf 1946361877)) (lf 26941055115281) (lf 1008925627905638552) (lf 1157563659344281824)) (node (node (lf 32437539397651) (lf 14362001480) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844155546) (lf 12986944727638820388896) (lf 3506485)) (node (lf 106113677893777) (lf 97926090784102505085681668) (lf 7181459499) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 10201194520) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 48933972369477) (lf 2072825)) (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (lf 97318390276241) (lf 68725718605853) (lf 3522821)) (node (node (lf 10478164982626875768844) (lf 2031695) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4362592315) (lf 6913024035) (lf 3227973)) (node (lf 11476983971) (lf 99135754527523827993837576) (lf 7315497005) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 94569074278532) (lf 7315497029) (lf 132507192090855)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 6936768500368374268044) (lf 119311441649815) (lf 1007707)) (node (node (lf 100615985488019) (lf 12885549120) (lf 100615985488019) (lf 100615985488019)) (lf 303125) (lf 139103322218653) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 16644882534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1581121) (lf 130857454854342) (lf 3277139))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 1695943) (lf 13577312605488242360368)) (node (node (lf 5570256915) (lf 123156577386536) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 53332287234073) (lf 1720442135247568958)) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (lf 532505) (lf 123710025195679) (lf 3522857)) (node (lf 53330676293661) (lf 680003) (lf 62129453998121) (lf 3342687))) (node (node (node (lf 92919001325701) (lf 2031751) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 132505178579089) (lf 9445818463007429755056)) (node (node (lf 5704458261) (lf 131952938975276) (lf 5704458261) (lf 5704458261)) (lf 62126769446953) (lf 6376087635) (lf 3195139)) (node (node (lf 87421711769747) (lf 2031688) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187741) (lf 123709890896033) (lf 3424567)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 16040943787) (lf 3506535))) (node (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 51132995510293) (lf 974951)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 68725987057741) (lf 3293449)) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (lf 4228341815) (lf 7315431461) (lf 3375433)) (node (lf 2751766563) (lf 12175328519692063703106) (lf 139104396091597) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 1794255) (lf 1135039063399415980)) (node (node (lf 1433745) (lf 92369446043676) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 12544200349672429617172) (lf 7986667575)) (node (node (lf 47832446984211) (lf 13893058618) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 68725718556701) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 138552693194836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96111964126363120197550110) (lf 1603340847549022244) (lf 3539273))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 14832771277) (lf 1080995317913600174)) (node (node (lf 11879456905) (lf 94569274638376) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 118761685827734) (lf 208915598884956)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 9298167940976408625308) (lf 3326235)) (node (lf 12819095707) (lf 106115691421857) (lf 130857387475110) (lf 3473749))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 57727649128487) (lf 62127843418185) (lf 141303419363561)) (node (node (lf 84672462880915) (lf 100067101294636) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 123709622509721) (lf 141304224686305)) (node (node (lf 972865490711134356) (lf 2031683) (lf 972865490711134356) (lf 972865490711134356)) (lf 11585104751532957909018) (lf 53332690051153) (lf 3522861)) (node (lf 123705863954589) (lf 46734412161093) (lf 136355549880550) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 5839167571) (lf 1007715)) (node (node (lf 86321931657363) (lf 12214362166) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 14967070875) (lf 3326211)) (node (node (lf 981871590655615122) (lf 14362992726) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 9445746397716005126304) (lf 3391803)) (node (lf 2617548835) (lf 44535120453641) (lf 7315742765) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (lf 3020201989) (lf 1925339) (lf 7584211051)) (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786243596) (lf 52232775721031) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 417827) (lf 123709890977949) (lf 3178773)) (node (node (lf 6375612447) (lf 16644751446) (lf 6375612447) (lf 6375612447)) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3293515))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 100616656707747) (lf 15906611405) (lf 62129856946257)) (node (node (lf 14027202705) (lf 11274838056) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 48934106603593) (lf 17249050861)) (node (node (lf 2214797333) (lf 589891) (lf 2214797333) (lf 2214797333)) (lf 12752183446) (lf 6510338135) (lf 3359011)) (node (lf 14966841503) (lf 869299194305052832) (lf 7047274537) (lf 3408215))) (node (node (node (lf 22541129293829) (lf 15033171975) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824421) (lf 62127843385361) (lf 132507057660081)) (node (node (lf 1946329107) (lf 11543314476) (lf 1946329107) (lf 1946329107)) (lf 62125695688749) (lf 136903762026649) (lf 141303956250817)) (node (node (lf 1269787) (lf 647240) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 12986944728738600517664) (lf 3375413)) (node (lf 88521223381137) (lf 4899512325) (lf 7449976939) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 58827831894059) (lf 5839151123) (lf 811059)) (node (node (lf 117108525703317) (lf 13893025846) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 68725987057755) (lf 3457285)) (node (node (lf 15944730714125) (lf 15436734566) (lf 15944730714125) (lf 15944730714125)) (lf 1135011022429847708) (lf 876643) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877828) (lf 68727060930605) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 6241787981) (lf 7449960551)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 130304812884133) (lf 103367511432038939215052822) (lf 8389615707)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 123709890928845) (lf 3408153)) (node (node (lf 4228112407) (lf 16644833376) (lf 4228112407) (lf 4228112407)) (lf 864796144299262110) (lf 108203214782563297027211302) (lf 3244369))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 778319) (lf 13577312605488510992464)) (node (node (lf 1812111379) (lf 13892911144) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 53332287332425) (lf 1720442135784570974)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 450601) (lf 6376054815) (lf 3309863)) (node (lf 53330676293663) (lf 1153027620096835744) (lf 7584161865) (lf 3539287))) (node (node (node (lf 79790579942186610048679940) (lf 16107044871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402121) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 1794139) (lf 1157563658807279808)) (node (node (lf 50031738724379) (lf 15033172040) (lf 50031738724379) (lf 50031738724379)) (lf 103366643761306) (lf 123710025212121) (lf 3522869)) (node (lf 123705863938193) (lf 112163408068740) (lf 109412288176133265261609002) (lf 3408231))) (node (node (node (lf 112711552966797) (lf 13892780056) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 48933972369429) (lf 2040021)) (node (node (lf 954846693886673028) (lf 126456051843126) (lf 954846693886673028) (lf 954846693886673028)) (lf 132503030833321) (lf 53332555767885) (lf 3547567)) (node (node (lf 103914386186389) (lf 2031823) (lf 103914386186389) (lf 103914386186389)) (lf 4362592311) (lf 7315726435) (lf 3211591)) (node (lf 93469629776035) (lf 99135754527527676485877768) (lf 139104396091627) (lf 3506545)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 5167947789) (lf 132507192090799)) (node (node (lf 9731940489) (lf 126454307012636) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488486564) (lf 122609976533143) (lf 1007675)) (node (node (lf 118209782145171) (lf 13893107776) (lf 118209782145171) (lf 118209782145171)) (lf 169328146415636) (lf 139103053652125) (lf 3195163)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 4362592305) (lf 130857454854310) (lf 3342675))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 1827023) (lf 13577312604388730732592)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 123709622509781) (lf 1720439936224313406)) (node (node (lf 119307817394327) (lf 15435874371) (lf 119307817394327) (lf 119307817394327)) (lf 335897) (lf 123710025162911) (lf 3244331)) (node (lf 53330676293649) (lf 811075) (lf 136905372803303) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 16912449543) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 132506252353681) (lf 1007735)) (node (node (lf 1946329093) (lf 16644407340) (lf 1946329093) (lf 1946329093)) (lf 62125695639569) (lf 6376087579) (lf 3227907)) (node (node (lf 102815008792731) (lf 16912449608) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 123709622460577) (lf 3473719)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 130857723322538) (lf 3539303))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 12544200349672429731908) (lf 974935)) (node (node (lf 47830433718291) (lf 105565599039546) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 53332555702301) (lf 3178765)) (node (node (lf 121508719730837) (lf 123159530176596) (lf 121508719730837) (lf 121508719730837)) (lf 4228341807) (lf 1603340847951921220) (lf 3408201)) (node (lf 2751766563) (lf 1695949) (lf 139104396091565) (lf 3424627))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 1925327) (lf 1135037413930401964)) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (lf 59926672416811) (lf 14564368533) (lf 17249018089)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497287824) (lf 68725718491165) (lf 3260687)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405495) (lf 1603340847951675428) (lf 3195211))) (node (node (node (lf 78582687194285503361908741) (lf 10200743943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88858040197222780681601030) (lf 15906513101) (lf 1080995317645164718)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 122060220711062) (lf 1711436586065690716)) (node (node (lf 13745439023113) (lf 131954281152576) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 1826911) (lf 3522845)) (node (lf 14966579355) (lf 141300197744829) (lf 1908841) (lf 3490133))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 3288670217) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 136903762043033) (lf 141304224686273)) (node (node (lf 972861642219094152) (lf 2031811) (lf 972861642219094152) (lf 972861642219094152)) (lf 11585104749883086422042) (lf 53332690051105) (lf 3178801)) (node (lf 106113677910169) (lf 5167980613) (lf 131957033582760) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 100065759117336) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 6107603027) (lf 1007699)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 122060556427418) (lf 3350935)) (node (node (lf 981886983952629915) (lf 15033172047) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472877) (lf 9445746397715736690848) (lf 3440955)) (node (lf 2885984291) (lf 57729796874309) (lf 8389533805) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 368677) (lf 1053962173398220994) (lf 7584211047)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 130304812884139) (lf 103367511432038939215151174) (lf 140754200363224)) (node (node (lf 87421443301523) (lf 131953878499386) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 139103053766869) (lf 3211543)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3342667))) (node (node (node (lf 13221568645) (lf 11274616839) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 14832738445) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 48934106603545) (lf 1153060608667254972)) (node (node (lf 1677893641) (lf 1597512) (lf 1677893641) (lf 1677893641)) (lf 12282282134) (lf 53332690001951) (lf 3211559)) (node (lf 1318945) (lf 1153027620231151792) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 15033491552) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 62128917192721) (lf 132506789224625)) (node (node (lf 5704425491) (lf 11543371820) (lf 5704425491) (lf 5704425491)) (lf 62125695688745) (lf 136904298930329) (lf 141303956119745)) (node (node (lf 17044376608787) (lf 1695816) (lf 17044376608787) (lf 17044376608787)) (lf 104466222637226) (lf 12986944728738600452128) (lf 3424565)) (node (lf 106113677893785) (lf 5704884293) (lf 7315742763) (lf 3506533))) (node (node (node (lf 95117487743109) (lf 13087473688) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 53332555816989) (lf 3482023)) (node (node (lf 51129237069845) (lf 16107044943) (lf 51129237069845) (lf 51129237069845)) (lf 1135012671898615964) (lf 811043) (lf 3522881)) (node (lf 11208532131) (lf 99135164195684672269221896) (lf 8389501005) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 7315529805) (lf 7449927727)) (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 122610110881991) (lf 8389615675)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 123709890928797) (lf 3473689)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 864796144030826654) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 127005338427555) (lf 909391) (lf 13577312605488510992432)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 53332287332377) (lf 1720442135784570942)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 450585) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 53328528777241) (lf 565315) (lf 7584161833) (lf 3359067))) (node (node (node (lf 84122371432581) (lf 16107233392) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289417) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 1677893637) (lf 123156845821996) (lf 1677893637) (lf 1677893637)) (lf 62126769446957) (lf 6376104027) (lf 1157561459784024256)) (node (node (lf 50031738740763) (lf 15435874376) (lf 50031738740763) (lf 50031738740763)) (lf 104466155389082) (lf 123710025212113) (lf 3359031)) (node (lf 123708011454621) (lf 1630279) (lf 16040960235) (lf 3424615))) (node (node (node (lf 918820095555379332) (lf 116558433779736) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 51132995624981) (lf 2072789)) (node (node (lf 954848892909928580) (lf 131953610063926) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751766673) (lf 68725987057749) (lf 3178761)) (node (node (lf 121506572230805) (lf 16912449615) (lf 121506572230805) (lf 121506572230805)) (lf 4362592303) (lf 7047241797) (lf 3227975)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 132507057873069) (lf 3539313)))) (node (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (lf 56627600613411) (lf 7315628109) (lf 132507192058031)) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 122060287959238) (lf 2072701)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 9298167940976811344076) (lf 3244315)) (node (node (lf 10805829783) (lf 16644964464) (lf 10805829783) (lf 10805829783)) (lf 4362592289) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 1958095) (lf 141303419363565)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 136903762043093) (lf 14093861976347205419070)) (node (node (lf 119307280507017) (lf 15436636262) (lf 119307280507017) (lf 119307280507017)) (lf 1405158271735889944) (lf 1008928926708908190) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 1614019) (lf 132506789404841) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 16912539772) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044928033423917192) (lf 1080987069898670284) (lf 974947)) (node (node (lf 5704491029) (lf 138550008840236) (lf 5704491029) (lf 5704491029)) (lf 62126769446929) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 102814874558611) (lf 14227767375) (lf 102814874558611) (lf 102814874558611)) (lf 103916399599773) (lf 9445746397716005191888) (lf 3506487)) (node (lf 123708011454609) (lf 963883583311200390) (lf 1941613) (lf 3359083))) (node (node (node (lf 647215) (lf 131951596797976) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 12544200349672429731860) (lf 974903)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 68725987057693) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 126458065109076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228341791) (lf 1603340847951921188) (lf 3424585)) (node (lf 3020202019) (lf 1679555) (lf 132507057627309) (lf 3506547))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 335909) (lf 1794243) (lf 1135039063399170220)) (node (node (lf 1433759) (lf 100066027552796) (lf 1433759) (lf 1433759)) (lf 11068532859376786292772) (lf 990910679573102740) (lf 17249018073)) (node (node (lf 84022336846697872777953286) (lf 117660227125306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450611) (lf 123709890978005) (lf 3326223)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 106115691405487) (lf 1892455) (lf 3244363))) (node (node (node (lf 9463472261) (lf 10201653272) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 11879587985) (lf 102265856147496) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 1677910037) (lf 16644571200) (lf 1677910037) (lf 1677910037)) (lf 104465886920854) (lf 53332690034775) (lf 3522847)) (node (lf 12819095703) (lf 141300197744817) (lf 7584161895) (lf 3539285))) (node (node (node (lf 1630343) (lf 14362001415) (lf 1630343) (lf 1630343)) (lf 7046832169) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 1677893651) (lf 105564659515436) (lf 1677893651) (lf 1677893651)) (lf 8781505959783715651750) (lf 136904298930389) (lf 141304224555201)) (node (node (lf 972865490711134344) (lf 16912449603) (lf 972865490711134344) (lf 972865490711134344)) (lf 94905178124557991190806554) (lf 53332689952801) (lf 3260721)) (node (lf 123705863954585) (lf 5704851525) (lf 136355549880488) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 102264782405656) (lf 42334217805837) (lf 42334217805837)) (lf 32438613270563) (lf 5704933395) (lf 1007667)) (node (node (lf 117108525670547) (lf 12214403126) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 1810525) (lf 3416479)) (node (node (lf 981886983952621714) (lf 15034081376) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472861) (lf 9445746396616225063072) (lf 3522875)) (node (lf 2886000675) (lf 44535120437257) (lf 7584194637) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 1679437) (lf 62129856897071)) (node (node (lf 1140957193) (lf 13087506460) (lf 1140957193) (lf 1140957193)) (lf 130304007577765) (lf 103367511432038939215151126) (lf 1024123)) (node (node (lf 100615582834835) (lf 16644522042) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 121510733455517) (lf 3277079)) (node (node (lf 4228112411) (lf 126458870415456) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3457357))) (node (node (node (lf 10000375941) (lf 11275395112) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 663631) (lf 62129856716849)) (node (node (lf 1204243) (lf 11274879016) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 53332287348809) (lf 8255299679)) (node (node (lf 2214797321) (lf 14227767363) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 6510338079) (lf 3227943)) (node (lf 18144022470681) (lf 1153027620231151776) (lf 62129454243881) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 15435874311) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 15944596496389) (lf 13892943916) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446959) (lf 1117015867454570708) (lf 141303419248833)) (node (node (lf 32437673631771) (lf 14227767368) (lf 32437673631771) (lf 32437673631771)) (lf 104466222637210) (lf 12986944728738332016672) (lf 3473717)) (node (lf 123705863938201) (lf 5704818693) (lf 7449960491) (lf 3539301))) (node (node (node (lf 95118293082253) (lf 10201137176) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 1744981) (lf 13651140118577370775602)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 68725718605909) (lf 3514795)) (node (node (lf 51129237069837) (lf 16107823216) (lf 51129237069837) (lf 51129237069837)) (lf 1564735) (lf 7181492323) (lf 3547567)) (node (lf 11476967587) (lf 99135754491495030974873608) (lf 8389500973) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 92370051022980) (lf 5436448781) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 117658213859356) (lf 5436088337) (lf 5436088337)) (lf 130304812884109) (lf 122610110881943) (lf 1007723)) (node (node (lf 118209782161559) (lf 12885491776) (lf 118209782161559) (lf 118209782161559)) (lf 417829) (lf 139103322218701) (lf 3490073)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 860289795624386718) (lf 131407143297191) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 12482723847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 1712335) (lf 13577312605488510795824)) (node (node (lf 3422740499) (lf 117659019165736) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 48933972287513) (lf 1720442135784439870)) (node (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (lf 532521) (lf 123710025195735) (lf 3457321)) (node (lf 53328528777233) (lf 581699) (lf 7047028777) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 2031623) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 123709085556881) (lf 9445818464106941382832)) (node (node (lf 46730922074117) (lf 126455380754476) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 6241869907) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 16107044936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 123709890961617) (lf 3408183)) (node (lf 106113677861009) (lf 56630687899719) (lf 15906726059) (lf 3457383))) (node (node (node (lf 918828891648401540) (lf 117657945423896) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 46734814781461) (lf 16913465556)) (node (node (lf 954848893111279748) (lf 16644489270) (lf 954848893111279748) (lf 954848893111279748)) (lf 132504104607917) (lf 53332555767837) (lf 3227913)) (node (node (lf 103914386137229) (lf 16913129596) (lf 103914386137229) (lf 103914386137229)) (lf 4362592287) (lf 7315677221) (lf 3342663)) (node (lf 24741763391523) (lf 876621) (lf 139104127639725) (lf 3359091)))) (node (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 100344827939109294114897932) (lf 131407411994799)) (node (node (lf 11879456909) (lf 16644276252) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488486540) (lf 999917878962077846) (lf 1711436586065690716)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228309031) (lf 9298167940976811344028) (lf 3277083)) (node (node (lf 12819112095) (lf 138554572243056) (lf 12819112095) (lf 12819112095)) (lf 1441187619047604256) (lf 127558852591782) (lf 3391829))) (node (node (node (lf 581639) (lf 589831) (lf 581639) (lf 581639)) (lf 1384489) (lf 1712209) (lf 132507192107217)) (node (node (lf 10403094675) (lf 16644374568) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 119311441764505) (lf 141304224751857)) (node (node (lf 119307817394313) (lf 16107044931) (lf 119307817394313) (lf 119307817394313)) (lf 1531963) (lf 1004422578034032798) (lf 3326251)) (node (lf 88521357631641) (lf 1630403) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 85772107743256) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 1008921229322190992) (lf 974931)) (node (node (lf 5704425477) (lf 102266795671606) (lf 5704425477) (lf 5704425477)) (lf 91880723694654925561987088) (lf 14967087323) (lf 3285391)) (node (node (lf 120409073885339) (lf 14228774996) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 8302034753247350751392) (lf 3277113)) (node (lf 8264866511433774596240) (lf 1035941177349128326) (lf 7584194667) (lf 3211631))) (node (node (node (lf 9961593105864873607174) (lf 16644243480) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 12544182333624451366932) (lf 7986798679)) (node (node (lf 47832447000599) (lf 12482838586) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 68725718556749) (lf 3162383)) (node (node (lf 8117288054694580748428) (lf 131955623329876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228309039) (lf 13134568226422138634276) (lf 3457353)) (node (lf 303139) (lf 1794253) (lf 139104127393965) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca25a6c08301020e5a5a5c43b086e15925a4c68f0d451c2e385807e8e0b1f8c3824b47921214ac4834b4580de05f25a1c08103ba2a641ab83b296830dbc5804b3f82d2148259ec5f50ca92cee0718b39821a050a59bc66908ee160259ac11109412cce08b84a09663118c23e4b1396260d0a2d0c43d08721682522c32b0652044c5224b2f822e050a596cb1f06512cae1178328965307340ed851e964f0dbc30486b4964b069c0454b2389be1272590c3af0766069c50e4b1f871a0e2c0454b1d81ba217a58dc2fb14392c6602d80ac935b10044d64b17887a10dc32b4b158cba15f2589c14b02f92c46351866508f52c3e2318490961b102c28e4523888e18ea28fc52307fe147a585c52509412c26109827305312c1e109822d04e607ca582c2310c3a166a581c3090635149e234852709192c0634786b68ee320043b84aff8f4a2b7a37bc8010ded2bf633989268f4b1e943e18813142b1a3c34f47ad942a1eb257dc2ef07592be626084a095ef1f4440446e9878e1ba257ac9d908f92bce2e086bf0d192bc634a84fd0d451e363c683f88a1b14342724a23865a0cac1608a2295df2b7c576c74d0d452bae02481f504ad2ba6333866b0d4e2b9e3e5857c95cb118c25583c708fe2b8e513857a95c315bc2b889ae95bf13d423e4add8cca11f2504c3c714112b6e29284a495b31a9c56bc74d08f92b563508ad393e218ea4fbc22b13ed0d2e0ad834a95a30f5c2c74acf85ea0b9404541d385be074c03f4acd8f9615ea565c1b50aa128c634f87cb94621f2a38cc5e50d411bce37987188e031c0403f4ac987ae2b1e2b4858a958b26d418d4ac385fa1cde1b783b0834b06940b346ed8dda1cda560c11101852afe1198328957b111c2a84abb82360cb23c3c78707f128262b4857a8fef15a4231867f08fe28243ce88190fed2ae608b84a2956f0f1c2d98584953b030454e4ab581ba2ace27b8aac95631604334847e955b12cc5564aaf878e284a556c3c709052aae1b7832895530d9436086ac954f045c1954aa581b211fa551c2fd0cb12a8609c82568f1308ac19446df87f21b7c3c44a9f8436163a54ec1a102cd1c5e3e1871693a7071c4e94a9b822e0cb2527c69506f219f452786a09533020c17a839707612a5e35b8a95949a1a8a549c57d0cc61a823d4c8190f512a461c2834e8ed3075c17d83b08e171c143f187688daf029c04540e18006038436b88050e152a3e30c8598951b044c0454a8b8d9e076c2b34a8994f6276e4ed8760902f205c40c874a950f0bac0454a8586020bb40454a838c1a14ac35c4a818ad215f253fc8070db129f6226863a94f71a3c3504a7986120c6c4e186a094ef175431182c5057e0d3235dc463091d02561f8809507d51ae635d865b0d7129d634d834094e7198433386b68dd313d43744a35839a073c49047a185860ae412f46e98dd20c6c333866d0d4612043a6c80f0ddf200c3d046e98e9a1d4437486ef101e1e9451a4a7185de296a537c79f011629b60ad8391069d1e7e138879e94d7075436783b094d30b0412f4a6788ca13bc2404a658c1a18ca531c15d018529863c283f88f3f0e3c1a646e78dce1e7c23f4a5f8ea60c6a52ec21303e5296e109825694b309cc1a9427984f20d32514c3871451295e29586b6947b066c1a78353033e28f252ac2e30115294e117838f064d29461c683aa949f1adc526c9eb1011292e12f81ed04c1292627a8550948f0e141954a45845e022a521c9d908fd2906175825e947f276418d4a3d857a022a51dc2f304c128e634785ef0d4128de34a86a2946b120433286a294671a3433886d28e830a2c3a086a094631fc44084a2f84560cb2516c1db099a051a515c9b50b0128a61c4808a944f1f2c3f887a2944308bc5104a25856e288e0cf808a94430e2c1934a1f85d208bc12f47258de61c923a0c8110fe21d0250ec2e90115286e31d858514331fac3e3c80d0f8d285e130825f03da086250ac6e90f7d284e231847e9423140c3534a0f8e1a1c6e403871a941b15444f9c9f30f3d282e50582ef05e62492505c8c705fa2362498c931002d2826231866e940f21144af808a8f93200c3e44a05915222f436588be94070bf412f47318fc61cc2500c6b313ff27ac3dd49fd8a56123a4fdc3790d6d27e603f83f90e02201c3c249f786520cb40d3811e8f831f0c3e049f58a96202e40589f3901a1ef24f8c9bd0fd527be4f587e88fab200c3ea49ed8f8a27ae40c881693d31f54401881c93cf183431a475990061d624f2c2330b3d278e24789e1903a277e40187ac8ea71bcc3a949dd8cde1a8c3fb89db903220224ecc9c10ea1275e28186a293ab07d413049d383b2022a4e8c7f70cdd273e17e81c5076127360ad834e9397139c34f477780de0a8a383c7770dcb01fc3728706939307c411e49c78392077404549c5898a25424e1c9ab101d270637787a4937f0a8c14f81ef050126f6406880a93771a042b48203043e15f42c689b98f8a1f4640c87d08eab20643aa49b7800601fc36c88070e011b7600186db8dba1b6a4dac74f13671fc43e5476d8de61db24d8c80d0f3d26be00183f90db620043c349ad881614824d5c6e90e9926a634a86a08e8b116c17f865683a71bfc40287448387074c0e1808a934f16f4119825e934b23fc48289a3878e11ea204c409002d183e111860f0b19) (q (ReplayFast.packedGroup 6 0x6dc2a84be7885e10d431c48078f1a1b8c189880697cb1114279854897c71b643964be187720ed423f41898312062c35b4bdf886a10cc3594bdd87720eec17c4bc18d3614bc5e04bdb83f615b459b82f897b31a6c1bd86110d692f5e4608671117d01860b8848300c20f0401b4bd191662f425eac81f0efe162a5e9c5e70f0d2f46005801500261e625e7c37117352f3634d82f897970d945dd47f38fe618e25e4c67913312f1e30686790d652f162ef856b0af92f0e23284e908f92f061be86b6977f19ec4c54305810e02041824bbd93de18d25ddc3b3075e0e345674bb986de2e6a582c00b16092ede1ea8bb58c1216625d9c37506ee1baa5d8c5690b5615f23cac6e30f292ebe3e3877a975b0f1c5d5c7a3136616025d4c7cf0b012e9e4d9857c974b1a6c1b88a569747080c2be4ba191d6005400580130f852e7e50c86348fe71f043f94b9d8d36295a5cdc69b17152e6606680df135d2e5e3598b9593c2123250dc2d30bd2111c50d4b93878e16025c8c4e909e61e325c7c7c70fd6279a5c6c449088215c252bc67b14ad2e2e33c860d0d692e263be87ec970f15a42c74b858c12166a5c1c5b7078e2ac25c0c77d10392dfe1b285fb0d5929e60058a788ae314a429789f885a3099c2b881ea80c70b44031828a96fb119c23e4b5989b6055a5a1c5e9156d1c5639587149677173c507c0030e7a09b2084c0b502ae283c0844b2193d61ad2582c01500261e6a560c4db0db529e600a80130fad26de13289b6937717a44dd470788621c1c1ed4a6f92b22986338895a92931754311494584ce29d24a0c081060524f60d080c1024124e61ae806f053124d61ae877692630bc41718b58925b09cc109822b03e52456072810f02c20504529805b011523961c2835707562b3c464c113065522b617783aa911f0d5c1a483a7053d21b60728ac090630c2c18686dc9057056c1c883509033015c056480d86ae0b9417a834a8de314a4295878d0dbe1bc437188078ada0be2402c5e511790586086816101850d2e514834b0115200e0a48141097e0482400c20711051ffe36e85ed0f0d1ff614f82990bea005400582168ff70d7453740898d2a29e2042c085011103fe34180fe802f215400b47f1909a1fc23f7c85d0fdd1f7641387dc8faf21643eb47c3906a1f0a3dbc83d0f6d1fe642289308f6b21243da47b190a21ec23cdc82b0f351e6641787988f2f20c43cb476b90821daa1dfc047077d14f61628b04881b011429e43dd88720f721efc43907bd0f6e21883da87b310c41ec43db876e0f6a1ecc3b707b1005600a840c8017002c20640138026103200bc941002d1fc649c80168fdf252400b47dd90da005a3ebc945002d1f0e47280168f6f245400b47b5926a005a3d8c93d002d1e6e44780168f3322b400b47979192005a3b5c92d002d101e2038016877f0efc00b43fd87fa005a371c76b0dc51c8e3b587228e231dac38843f98f6e0fe2001c7b700051c863db87208dfb1edc37e46f98f6e1be2236c80108d91cbe400872e8eeb20043ba476f900e298236cc8070db101fe402807e83331dbc0cc40258ede009239cc76f0e711d0e3b787428e13200c384477d90061df2381c80d0e0502ee40680ba8f1f1f0c3d847818f861e0220fc7f1083d1b863f886e08f171fc43f7477f8fe21f5a395c7f10efd174e40c85d289bb206426e41eb903207aa337c7fd0cdd1c9e3ff866e8e131fec33747038ff219ba2e9c7dd0ba513763da84dc88db1e5c23646ff8f3611b2378c79908d9107e3c7841e87f31e2c1fc41eb8e5607aa0ccc727033102ee38480ba80ff1bfc03f46eb8e0601fa012c6f100491b86375802480071b8400146e38dc6000a582c5d50c7a188a3a3c4af0e8d2b860218b209533020454c4a7785ea2d0a3c2c4350f0928f61dd8ae0939310f453b4089811228f24ddc5ab137503fe25680fe8c1f1a0430747b9837e2cea112c03d0449041e01d8106844f00f4113446d877211b2228c42f08a1185e21a861687a30ed41e840538072014a1edc03f07b50f6601f83d8889f10bc2274453885e114a085c03b0215042601d81088e7f16f4582405f8082017a02ec04100b9118621b846088bf10dc22f445d886e117208fc043023d048602181208a7b0aec4e4423b808a08ea11ec04504790f4e21d853c877b0ef41e94621887a1882311c43d0c45189621e86248a7f10ec29f43dd877e0f72313c43d0c4d0f7e1df83de8a6b10cc13685350f721cfa53fc60d0ad21632385cadd0d4503fe23180ff091d1c16382807e8707000c53f870c832f1ad431a82cd0d6618d40cb82db0e160e0a36cc6d900052dee02b82568ec71d8c406881a96f3016c5384b77902a2dd61a187678ede1d9a3b0c8190ec128960538a2496e719ac2be4b7182360caa4e8c2f101150be640c89d085cf0be4173808a96df09cc1a64b6d84ea07ca5b5c0df0db7055c00186db0e391e161fc86170f0a201c3ef4b6980b62c640a4842d005e01e25b3c52509392d9608e832a96c70ca411789c696c310ac216829e96bf00340218005008203d40a04b5d842a095a56bcad70d452d6e08b849e96b3022c5abc043008a0c9a13bc27706992d56103886096a7108c215865496a3058c1a74b4f8a6614c44fc47e3966e11ea3dcc76b0f711d1e2a483e109191ca63f18746837b01fc0de86ff100a) (ReplayFast.packedGroup 6 0x24342f28bad114e081c62487cd138226925d6c5bf11fe0496092890a965f169459747a58b4a19c448884f50f4a2434597c5c10b76229c48588ff188e081c2b48bac8f4b19c448884f50bca1e945974c73901e1aa2597c671122213d4231846f13490b6633889110ce61a1c48282d911f61b2c366890d1212179427a8ca5101e1bbc6398b2f08c6241a597c909165e2ab447f4b2f818a037406c888910ce07345974c738ce22444339890505b223ec366890909ea1b2c48685e5194a203c3778c8113490b666468671122219cc48282d9121a1b243438c8111fe242427a868f0d46203c3778839168e2ab406c8867022e31cc55c4c8b901e29ea16cc671122217941cc86850d0e29ec40487d106720cdc43388a705b20f54563890b0466322a652c671142a2442651c6110c1627e2650c46315df13d457749f593ea1a8a64fc4470b5a29922ebc5d7050132761628392993711044fc4c1b8bc229ea60bcc1b07e904b62f283c70b6630440968c1699331e041fa4c5798ae1ef264bc5e50b662b52524c5e5088e282452487c10f99325653d87cb141127a65c589e90b21324e2f28ac915ef2bdc53d4c918162041a5a3c90708c6242427a8b470d1e19ec3518809101e204c3d486ef191f1f043a3847a990f1a7c40585488f5b1eb42464c81991e24343648909190e0e646408867094e19cc48284a9120e045c55384a1065a0b040d58392991f19c44888c870732320443384a70d0a179453d88090fa20b641ea8ac71216322c1198c8d866e229a645c59b065a0ca4162811307252b1e2d386790c1a2b1a16cc5e514f620244f587d10d1e2ae4483867b19160dbc194821b05b2242c53fc5a714fd0b662f289e50b32229c30485b505b230ba645cb8b0d6a2ed44854ac98cf618345644c898a821b4a643c8fb0d9a242447f84b318f532066408c85867223ea640c6cd1901320e32e857a9903242425a8c7a98ff13f45a44c7d8d4a124a63dc673120931e640d89bd14f531de39382f90ea61e74404831b090215e43534c75959e0eb2639c32d18b708cc1ef475d888e153a3acc75d0eb21e3c40e8c5a93c70ca4196836f01f2278c35c46fb80fe1bec03449f393e611ea635c69718d531c6231848c98df0fac2c587d10ef12f4e2ef8bd2816f02dc0834c6d8c1a2e2c35c86970ae1305622385690bce0f1460a4c6b8d3227e2634c52b0ae21c1c1e283ea98cf206c410881f0f8e1e043c5858107ea18e40fa80490592095a632c6990d65318e3ea881d0d65318648585a507aa2b1a4eac9d50b01317e334858298bb1f142b487d10b152ec61038bb098b7123c3328a56973313a42798b98848316a42b4824098b3111c2dc863898af26c423e42418f561ebc3e3872b0efe16041f882410b1d31562c587d90faa1e3c40e848d18a719945ed4c158af603de3e487ed14c903c6078800701ed28766288c15163e070450e83ac98a3074417d83b2989f13dc626c46308fa1234625c9b10f5504962d4856908c612ac09283c709ce15ec2aeca2708f5049625583d70cfe118c2b483c715ca15ec3e287cd0f521e04248848d07d60fc4292843f024a1574266886698932adc47f4c4788c611bc47f84ab1349311624086690b011a963c787d88c6f1a944f8863698870d541a6835902c53106384880e987b12f424e4c35866e2f42619c3c70b6e2ab4513858484ff0aec13f434f82ba0d3a13fc1f104fd2a1e17f8a8690bb169442e8975128e216c0698c33186a267c19d88c10b7e256c4cd83df096e15a41e3862b131a183461d8525067224a461e89b10f8e11fc2418ab10af6135c0ff821117dd30f633c87d31036163410d8c3d187f0cd447c4c3d86520dbc1c286bd0d3624425b1cb63076130ee260849c8c570f1c2b484b70cfe0f5c57284ad0f3a1e8c3e8872b0b1618ac1f54c39973e15ea61bc21b155530ce619899f186b170461a4c33932a13dc0da84b501a630cc4ad4c3586762302619c447141a2ab23adc77f0eb52a3658f8329065608e45464c098bc63022296c46908d626ba080c9f90f0e14b436e81010d7530c61b183b293df1acc4f78632985f29ec616c9f10c6930ae61385ef185326cc40886a097b719ec29586b297871a844f88632976f19ec3d489eb091a2edc3594b378966120c5e183c313f11e3625984f50d46203c3e486ef10120f1c2db8aad184a307c23d85ed0bc219b432f8467166e1e345ed82090dc5309e2f78ba2984b0f1c2db8c238af619a423d4c21868602d4391c341068617340ab87230f19307e23284ef181a1a8a60ec5eb05a62b52500ca010a91284e46a8363113112b62568a12982312d427a8c110d3d306e39587a2983312b45984c1789ea111c34f83f50efa203a60acb1f075d304e25a8ade9823203c3778482981f0af41404c0d901e1bbc23d477785ea1dda605c46708fd30262b58ba28fbf1f7c30b4315862a119c3814c078d2a275a602c6130b15300e3c3856d0db9300611b859a97e32fc41d54bff86f21ad20c7c3450682063c0ab4bfd90a624fc4fc4bfb8c161ad25fcc18d06852fde21784330a912fd61dc83b508f52fce21784350c6507ee2b681fa97e31ddc58f4bef8bce177c2bc878d0dc6119c064847e97db25dc00a800b00261fba5f5c5fb0bfe25bc00a800b0026005a1c0c0f906550dfe1c0837f0e0107ee0fd857c97d3))) (q (q (ReplayFast.packedGroup 6 0x22e433984b31169336e11b832c99b3017c0a34c83999e334c08b88bf1906221266bc1430052051a641c4a70ce219cc19584a1118222d41e3836f0a4a12cc45c868f0d9222f440285b314f6202440789eb0f92320c35b4cd58b4e2c8634786790c1a29ec617880907362c825b9c7c916e60c6a669ccd111520ce44304cd1866e0cec4344ccf999622a419888a499970cdc19988e0910b22bc19b89168e271d444d589c1101e1c2a374c0070022085a080c5bf046616844f2859b065a0ca402382c5034e022c32281f50202045c1ee464584b2028c12e41018b7e08cc4f283290b360b142d08047065a069c0458cc70d1a19cc338888502020e1432282f1160e096412f802b077e046c1ee464581f20db466586230d92191412f80490dd2217c19c888a8dd3332466786e90e260ce425a891c8dd321d443786e91101333e43c8ccd86722482665c40b0bb20d4c0608162998f011c662c32d09320f72442c33f04660ca42df859b058a16844f28047065a069c04586730ce214f464e86cd0d960e941d3862304be176404d829f110a331c1848cc906361d444d589c1101e2bc44c18ab512b5221642f8895113a221445080d91989332606e80d110e9331e43c88d5132a26440688cc58bd202224e8c2b713a1330e27e89f48e2706d406881310e2626f419c8c7f12512c1611985bf0b35224e4498b0498ab27cc2a44b978d1e19ec2f285b3147a182c30886a1192e2024221844b13d62d3c35b46d787ae19ec257852b18aa198c3348b968337066c36b4cc192e617e42f98a78997f0af416081f295bb2b7434f4cbd88fe19a42bd4bef8af22fbc232847e997713b4294854a9973086c12b4cb7888e1522601c56b180532d617d82e9163e022c197c113065d32ce08b84bf09452b9e5738a38965f13c45974cb189da14a42a44caf8226051a656c23304be05240a2819d150d32ae0ff86dc9953081c2c2428185460a642fa8280991b07446464ca78c32166a64ac837121d32360e0808a98f70564624c18102fa10b403b4c47839a0eca41bc10111be0cd441b4c39949a1ad25dec2f30ca1229e2d388a6975b00ac02e4b898d9a07541d94a818d9a1a32535c7c918e51d6e3ad858e93ff1adc4ff854a947b2ef435a49e990361f1c2bd490d8bca30e2483c4ef13f1240e5c483f4914f2e2c3068bbc90cf069c1cb483791fe219c51e88a70ce2244441b8909099a240c2e0890d13d2241c2df868f18921a84535880893d320dc48484cd1206312408088df066223ec3668bad18f5240e08088df0d1a1b3464a48378a8220dc4f48906906f240c48585bf0ce2244465388371219240e08088df0d0219c448885a9191a2a042f2890d194e241c25783d70ce6241427a8c4712061e7419087a9161d2a06338891115022434653890718f616a427a8a09144e311a653c10111be131434686cb192b0cc447d4a818b5219c448884470ce6241427a8a80991b17044868671122220de41b8c7a991715ec5d7cbaf07d520de2d985e5078e13d42598837190b1aa43348acc989319c4624891099031704365868c98eb24f40c04c498b8217944864c118bca29ea5a3c4eb165f1a4c3514af78d461a8420e84eb0f0d2b4e3e989b108f52a7e1b781ad07552a06347869f13e2299251ec1010666237a4f4cc7b121212bc2448671168e24421e4c3c9078628f24d2c60d13d11eb63d68548920715a4623858f12031dfc3d148fd85a60492080c10118f520e657b858e8f4b17941038a8085b307440e08b1f18e9049656986a8820323fc3388911020224342f287a5094e0f1c09284c50982219c48480d9106e199460841258202243433889110bca1e9425382d91072241c1ee8463106e242426688670676229c09288c58b7e279241bc3c70b66179423784f5134a1e8c37789b3101e15ec0efc6630d3d04063d284a708de19c44888839106e23f448081df10ce131426688ff120e0f74484846309ea26943ce87a30f521f4439589b30202242c2dd89e5118a229a080c3c70b5215a433f83d71412160429380950b16163c2f685e1042207fc1588100918b0f1c41b88fd1202081c2db85810cc61e320efcc850f4a19c448881df118a17bc53d80d9165d077e54f80d902461e9416c86711222240c41c82f703be1a3c6408bbb06c6222428186a3165f203c3778c49165d320633889110d1e077405489090cb217746088c49878e23fa0efc2f7163e0cac1d88329075a06741b1808b03be0b0c2ad8656965f129c3388911095a120c48384f50982242254fc5c10676229a3d2c2d90d1a1e9454f85bf19192a7e16c868d0b4a242c2b48c490b822cbc45388ff120e081c1e3867f09560f5c2c08241161e1f1407c87d1153e0cb2624c90d0ce2244416c85e512161a342d28c9511fd1e9616c868d0ce224443d285bb0b7e243445385e5040e3124630c7c919151e963d2890705b21a342d286711222242c597890d0bca29ac3e28a0911fd2cbe16c868d0b82229c41c83df15720cec4334a6b93d61f4448586790ce22444347860d0d6631845b347a58f4a12ac47f47a591f60b6434686711222240c41c87a512122cbc2738503111207542b38c81121a193422d8b1f14d5320616c867112221a342f28bad114e081c62487c9101e3202652c0c5029132063388a7b12212cbe23182d90d1a11bc3388911165e) (ReplayFast.packedGroup 6 0x21e435184f51a0930fe224854e95a316a42b48ad095ef306c57b48398c2621ea22cc00b0c610c86190858e823b002c08e8630824f0f141e589ae823b116417985c10d1a129c00586730ce21d145768bad150e0474256821b024e21bc43b887b1102218c2d485690cf60f5c2f78838824f352467c8d611a2a0f1c2d485690cf20f5c093858e895b0cb40d38328824f1f4c3ec89b10f1e12b40938b0e975b3594413411d87be2a1c08e8b65174306ac2524aed99e621ca3a2c8c50466331a22cc5c10d1a002c68c84590c6223141198cc488b3170422c843f0e8918c666f863110d1116632c84590cad1d162e0868d0e8a130426384a700162bb430486510bba2eb4437887510ee2e8443d4bad99f235846a48d1517430f1c1eb85a90ad2322a576cba119f235846a48aed1a292e86437887510ee21ec576c3c70cf60f5c2d4856918dd1d162e0868d094e002c33986710e8a194432c8609087e2bb45b1ccfb1ac233346a48d15078e13d42d48b110ef61ef41fa812f0aa12bb64378875110221e443d88690d1e0f1c27a867916221ef440d8551073a1ad23a2c5c10d1a19cc33884a700161774576886f10ea220443c874510f52bb667d8d61199a352468a87458d1e0f1c27a85a91845139661f888088b3175431f862719da020c3d08bad04b1004e34786b280171704365868d0ce6116400584c10026347c3a28d1d0d1e139253bc9b11565139627a833501b2239c24bcaed1559004e2e086cb0d1a002c26084590ce219cc25382fd10de21d4440886510f219f4347830709ea004c24a86090d4619f4404880f13d61bbc35a8ab506de0de442f8d69075912563288657084a02a422f401389ea0f1c34783b106de1a8c588880f10361bbc35a8aad08f6182418c86690ca2177423b400b88b219c433985c105fa34643658b170d1a13441ee84950b32167c39f8619045a271c1d88497011628a40d581a3106e29dc22a855709ca2e840058013066a1f7253bc6cb076619c4339868d094e19642b185dd09ce10ac302836314ee21d4440887710be1a6c2318cc915b129de3398d1f19ee1a6c231874501b22b623a2c671187d125e0408a7708b6196430283ff085614fc2b1449585fa125412c825f00560174041874508b6189c2ea8658892b0bf4676855b08b60ec4160823d0012017452544598b820bf468c86cb162e1a3422c84c116c60f7458f88c5092e116c676832c88b319cc2e082fd1a321b2c58b868d09a2116424a8499092e047446283b1065233b411780a90115125e17e8d19162e0e2c58f832504be167c052865919d6195a24ac32d18b6129222cc6710b820bf468c86cb162e1a3424b849514420cac19688c5071a2c7c67683d3014a1164054840b04c20ecc3138651052618126bac33511cd35ce248866f8f1e19ba60bc3c7088e305c5564d718f1e1f323adc6810eb60c8a6b7c5e9041a2b14686480b8972111c4054c238d4e203c37787c9184535b64438363118535ae106831a9acf16cc1e386ef0f92359c65e4d6986b220da6b3c319156d29ae27a8a6b14112c464d889bd162135960068005001e33c26b1c043008a0cb2405c1b509fa154440586a89ac30ce448b4d5f8bca30a46874d5d84b200ac12f4d5b85e2015c6acc21504c1355e33889949aab19c44c14d5391e635462d3860d1831353e33888f89a9b08cc1964d4b81b21c4e3898ad699bb0cac54880c119b9352619c8922993b08cc2cd8329065a069c64e4d47870a0d641958329045e34c417d808b03422a426a2c6790c1a17942d388a70c6a0dbc3f483290fa2086c67049f18bca13d431a89f10d3d350e0f382249a8319e41ba86150d692bfe27a831915fd315e0dc84f718ad229e34785e5114d04a633d81289a530de45ce4c198bca30ba094c52b08c6306409581291a522b7a69fc39d13e9306625884f50a961eec3de87a913621aec0938c189a7b260c35f897e9a77247c16a88d298a7118c33f852b18a6183410d89e29a73179468787cd0f922b764e0880f15b934de2f28c611a1d34d62f280889a67140c67a4d3186b232341d54c538c1a19ec6708c530faa03e440e832b06de2a0a697c21b0efe3382696cd2d0d961b044cf4d2d924a1afc4944d2b8d921b3449247138cda1c4c18d4d2998961aea693c91f0d962622692c3ab058e3232691c91d0d82260a690c3791735347e19a88ec9a3b0cd44784d1b8e262c0a68cc041008a097a68bc7531605345619c891c9a271bbc4078b489a230e141d64d0f8bca34321bfc67d06fe1c0429786b688ef1a7c40787c90b0611dc4ee4d0d8ad2169c2be4c5798ae152a58ecb1d0635342e2ee86589a1319c4440463186622192316c68f0a5618c45ed862f0c5a321a318c81b104226f43e0869f0c62152267ac5e50d1e33d2683c67914fd341633988749a070ce44924d0192421b2c4c84cff923a1b2c4bf4cfd8ce233ee19c892899ab179466a4cf98672247a67bc33511dd33d634f8ce78cf2339a08ccb1f023133ce19c891a99bf0ce466f88e099e30ce43db41198232022a677c33511e933b632c8657058633ae2ea862699d326f451c4ce78c1a2024672c7d119c1314e295860d19c21f643ea878f103a314c2474ce3861e0de41914ce18ad2169c2c64cdf866a21a208cc119065533760d0811e84d71e1c13586ea9907320c45788bf0d9a)) (q (ReplayFast.packedGroup 6 0xfd41e38981036a227c4b988590672249c2a086291a8e243c1848579143a19d4368471181de1f5a2bcc4b910421f043ae81b5113e0ce449383630e22083446d412b8af225642d98447097225cc42c8339124e18a409588db05de0304487869b06122f1c4cc8233141a0dbc58f86b9173a18244c58abb0a8a1f5c1098a710b4607cc02483d504c62bae1f987790ec229d2506c6290182243c34d8bc713ef2afc4cc492b878e11fa060c2ef12e621641c2835707560674548834d0f3e0304139808b0fae356c19482330b8504ae4ac85b3088e0ce449380f7133208cc095890f0e2b0e14194412b8bd208342d9844709721a6c184892b0eba04ac38a831b06de1d3c35b89b3162924ae2f487bd0f7e26f46b38a391302211633a89a08e2b0c2419c8927035a06d4095889f01120c6c4d0874f06ce1e2c1d582c90c7515e619c8579124d1c4625c882310421d4c3e0831b02561d722bcca47121e1a6c196821b0466266433c860d18c633822a2c21516f50f7660889a081a7357412c82130fad013e495833b009e19cc069412d8bca1a7a085c68f0bca13e42758ca313dd034e45a812d16c5013e19c892b0ce6013c67e812d1239013e2728cc9009e12b419683291ac619c4339892b0a8218a4091838b01a616fc08085a10b3e323404582fb1aba0f7408085bf07160e1455d8cc50c461264200840b0d1a147454e83a501e60602069c0d312f9013e664892b09ca333464d86730b5a15e42c38339088e12e4027884518b6348c4c18cdf07be03dc0da88d119ba27c43dd836f070a27ac506404f807a0e742d6860d0cf2111c25c831d01b22bac5f08569182a0f1c5f78aad13ee11fc6378a650c72199423384310bbe0a9c3598b910ae214bc2a28711009e042c1fa871502612bae2d6860d088e12e43d1872b13661e2c31c82c90ad20f1c5754c9b925616b42238c9b19f92bae1fa8aeb0b012fbe3f587ed13621f1c3be8bef1acd33364958cc909ca0ce4666860d0cf2010c41e8327148e33841b7883719d31f5440e8b9a999b161c1ef85ad088e326c6748cfc999333b466484e5046624ac02283df043633a46664ced999213941198ceb8ce2266a674c5b3088e12e433c860d0af233843e987d90fa226c43e387810f821fa45328bef19ba06d43398cdf9306257c576889499bb1d742928c3d1aa92fbe2b485b301b20f1c5f08c6f07ea2ac401f843117dd33366648cfc97df01340ff8bee99931394119892b0ce604b462d4cc79ab62d9262dc44712fa16b464d4bad943e08bc1748c5b00560962069c96b10a2111c25c812d01a6266c576889a8af3111c25c81230cf218341ce89631092326c4c68aed0d82225c0688bad106e1a6c18480f711a627c41b786b51046207c4fb87530f160c6c2bc8a6481ef17a407b8afa975b0e145d64c9b8c1a1a3c2f28bc299171f1c6874c67808e0f7262dc08300ba287a5b2cb1f16ca022a5f1c22f071e0ca25d6c35b19b92e1e1b3851b0d5924ae4958afe96c719c44604b378d3620da57fc33b115d24ae272892b14c12bee10685e91a192bb63608367143927c61b28afa925724ac41f823f063a1a3c339894f096a036427a85e513e21a7c4aa8809101e16fc11989eb0dde3314194847d0c120dbc32f86b493e3183427a868f0b4e179467a8d3913e20a9c0f1821115fe08942338be289cb2a542728d74952b0cd447b44e589ca19cc68f44e5824619c409684e4941b2e6c41b49f78ad2207c6978c6693eb0eb41d782e91919268e19a833b114904b625c868f02590e762d6860d0dad034e0da84f7141a034c559411d845a166a005c00b023a18c2094cce9103504761ce811d0d921afc0058459199a33e467d8d61097204a43398d14904f16a45c346f5802227da2c4c7a9091911661ce800b0ce634541ce800b19fa17041ce811d0d92002c347845906de1e245768bad0656162408d8cf08b13333427a8d6109720dbc1948b65045e2a1c045805704c207d46a54459873a002c6b0839d023a1b240058ccd0d1e13d454a85c109ea11643048cc5086a0e743478673023a002c2c486790c2a184c35b86c90d7e0ce425b891310762e345b14589873a002c6a44459873a1a3c22c86b48a8f046c25244598d1e12dc32f80d915ad0e7608e86c90d7e002c2e0886f10d2220443c868f08b2316c404880f102627ac3be86ef0f921f044fa839d0a4a14ac43b8cc70ce621d42a389a30d69151e4378cc90a5621dc339887509ea322c29785250d1e21ac4128871047e1824662887b104e3504309854700fe27e459b86f50786037c02983ed0b120fd24d1ccc909ea268a413c68f10de21ac413882510e221ec1ef86791a8230f435a88750c2613d46458c9b0aa1331e4378873104e17041b7878906520cac5b28233045e046c543808b10f60f7c3ee8c3d00ae21d413081f5107316a42b48b92873b27d42e0886f023a1b2443c84591992316c40987c1101227ac35f88810d1e002c434886b104a21c46638cdf06de0ddc1ce83750a96153c27c8449065227e4119883899bf331c3048cde93eb1704437811d0d9221e422c8cc918b620244f586bf1102002c434868f09d614a4663860913ea0e7466fc6b70cf2331443d4cc989663412663c6b90d660dbc33c8abf10f5268e32f89a2998b08cc2cd4c8b889206ec2a84c5b823a1afc440868f0d92) (ReplayFast.packedGroup 6 0xcdc14783058d3a0c1469cc1f51a390c161b7827305320b2445342098b6a08241e7834a852b1d3c4d589b3101e2a4a147c235160e333c13bc35d04e620ac007830505ce08dc0f9828f052a07d458385f704ee201469c430584e60d7458385f7052a296403987fd160e0d74139823703e607d414f85dd060a34e645a88bd115e318455b4cd1846e0ca211ac35d046a0e145b749cb901e272a4a4c33311e908d6139835d001e2c1c406823512922e2445f494986ba0ccc5c488f68d0b23d429ec333117908d64a4800f04e60d74039880d14b217dc34e8b070ffa0a7c11a83b30da20eac29e86850b352c566bd88be947b0ccc473494986ba003c646838716dd0c1638a8cd115360ca4633838f1292168a13bc35d001e09cc03985f7053e203469c830504e607d414f8d7f0592084c13b82b90b46319c54d8cd284ef16d42f282770bb60dbc30486350d1e1fac51e87c7162935fe19b89249a0309cc039835d053e003c680430584e6003c039835d053e20341098d39060a34066808b6e8bef0d7452c827300e635fc2fb8d8916120a6446081ed1b021c546c5c33311f136061ae80731b122c2452c8d7f0bee36044604d8986ba003c52c827300e635fc2fb880d1b0223044e8815b06a5360e21581829aff35fc6c14d8786de2dba6c2c7d113d62b1c5e383d516cd360e1ae807304e60a8414f800f042623044068d81866e24a215cc2b90c4535fe139800f00e60d7414f880d1afe19c44934d7f86ba09cc03982a1042635f63388d65866e22fa648c0d910fd0e0e1c18c90852b0a545838d6514aa19cc19b8927070a35ee19988f69af319d433989a09acb0d745b7407386ba01cc5b74a558ce622fa4e8c00f16120bc452a429586ba2dbc039835d001e0a540d18d6513a22c226b2c6731aca081c45f4d77840e22f26b2cd390ce635926b4c99d0bca26826b2c67506de26844ce899919171a3c5c58c8b1035352e4f58394914f22f445388ba9a7309cc1ae834d06a6068c039800f14b20b9c69c87fc8ff7267c1cac68f14ad0a56139835d06a501ce139800f14b20d74039806f002a28a41a981a30ff60e5465f82c5052a176a69cc273001e0d74109893906a632fc0d1808a9a5f24844928917073a248a2fbc5ff0bee00523fec29f0bfa1ff2691c5e51311347646088bd1a6e22ea680c2b71a01343e68785ab0b6a265a687c8bd0b4e22ea680c80d072933ee2da85b712ad0d2e2f28584846b07b40f8823512720d2a67cc4c518cd2c362008b0c94b30d740af8a58859b0b6c166857099ef0e1c1a84cf38fda18d2303c3c70c0d33c632b84250ca1328e27a8ca299db0c246b54ce38bde080c3a04cdf8be61ab266ec6b705661aca666c19311dd3326266868c998f17bc1e38c22998b19cc47b4cad85fa229264dcc9b11f1328e2f7820d194128562f78a1499431a5458189c30d4d326e33888f6964b01041d983af056e028c5924c698bda13e43544c638a06118c2558ad698b712b419481f3057a0e4a0fcc20503f21b72621c68d0b822304621833311f2045c19d888098a719cc4c14c4389460f7c2dd868c983f086c5c24bed8bfa17d45f64c15899a174a50dc05b02811bc65ee86f0922b12a462946078406286a228c4b318290f660068914832713d434786a3101227ac5ed84a90f52118c33d852b091a203c377847b10261f043a38a5705661aec0c984350076152c2a480970dd61dd41ec841100fe1e4430684508c07180c20086068de310cc3784807876a201a0cbcbdf032d278e33d89e2949316b45244c178b7a32b250dc5b91435124633f8490824f0ed40934c158b66305a5c6c433171929ae2d48a6a85b30d8c16c4bfd886a328a5a7c433169d15c621985708233003408c47a589523282296c5af0f490ee61dc852c8c5716b43154bf192da2ff21a5c3590695288e6b18a228deb003c37a4ac98b4e2b22349c693183d0b4618982d08a8b0bc42a24a098b5228225f7c67d19c51dde1b187768e0f00fc3834085810202125f5cd2b1a012f8619d88be972317dc5f54b7f8d8a2dfa53cc97314f10586072816087bf011c1ef423b83e208ea5bdc27106992cb62b28af589be14fa575c56908c60f5c25583c70b1e2406480847e892312ac1eb84630ad216a41e385810f8a1f343d48781138212441f8847f01f201240628144941b037427b8af50635243e17c87c48feb0c642c047838b821a322e9c5c10aff1b2434645798102016c090814689cb0f2c108858084eb15a42d4857c825f0d540d08c428257129c25c84af10fe2ae44c540c186c62fc2027c4e5009e0cec45f897110ae250c19c89270246256422385b302561494295898b025e161c1198715121e09d446d82ef018109d62f4820d0a5e14a42d9844709720c242bc85d30c6618ec30882d718d215c43bd8275078a1f1c2b6857e8ba71fd43f587530f8e0c6c2be8585018e15b409345798d3617a4305856b178a09a42e987c484eb17a410685b30f061dec3a987c706362f142c280c7024d0306295898b0246111c2d98525025e08cc55d84b90c520cb4060890f061215e43eb8789042629c41b7838b03e6012413182750c46168c1ea8aea8af308cc4b988590a8a2cb2097c97310b218a44cc83df0b8603dc2a38bad11b60bbc069822b198e1f5a095c959025612e42d988210f02111c3e0875d025e)))) (q (q (q (ReplayFast.packedGroup 6 0x70c3a28a5883870cec33e86790246070c47988a50b7e100c5408630880719f433981c311da036432f865b11e212d43388aef11f1070e339833b0cf2197c32e81c3117625f420185d3132e19c44cd85e508b22a044aa85a5096e2a7a22cc6791a91100e33c833b038622ec33d89870246100c22c8996880719e40e1898f0ce625f406c865f0cb619c44cd84f50bca100c60941c38386286455285bf1502174c6814aa59432070c19d88bd0aff16ec2bf4a1986a2070c33d833b143219cc3388a59160a16fc119868d1ac60ca425682c5011619140fa8aa512fe267c4c886d301b213d425a87151a363252552c12308b1296619d86730ce2197c32d88b51172230406c84b515dd070e1a8867b06762864339865f0cb629643388aa5118a2c142df823302022a046b18329065a3274162849b04ee070c554855f09ce358467e8d15096e1012554c0a50156097a552c6290cbe197445a88af118212dc2d98805153f21cc1e38ae294b30d4431481230cf60cec50c86730ce2296458285bf046604043468d6314660ca455d84ad16362eb41d283a9163e097c6ae8623013603cc586818494b318a419d865f0cb622d445c88c101b213d460988050805286645b89e798ce23124e8c5bf115d25de1d4832a92df19744b749738b6a15f24b7c5e90b6a2e8a4b5c09f0309259e339894e92c726844ca84c11319257e621899e929b355c4c9491b8ce625fa475c67312f91b5635686710da9104e2a584130a9d233e3388c52916719d44c048938e8a1a32439c3c715491d664cc85c1132d0d461a889728dc714ac3ac45f794122864319435186a217da21ec72f176510ee2268be8887307344564437818e0354371435186a225ca1fdc46308090d4621c8967086e258c4a683fb06a219cc4af85e5159226e4504443986a20fec21c8963073a253221cc439087630f44af868f07f60d444a685e50c490fee1fd8439087a25ac2df859887f70fec45946bf87ae12321fdc3fb12e518860e683aa87f70fec19988ea87f70fec35f896e87f7258c2fb83fb066e246a1fdc3fb0d9a18844b346bf887210ec222c4c516b510161e385e508f6100e3a6869e87f70d44201840507f60cdc48d833b10e6111435f867312ce258c4af852b0952118c4a685b9088e181c1e388cf18aa139c27b84f5112625dc0e6836315520ecc2ee82c90c76359c3f6496f867621ca35fc43908761686262849c888b13342224437887210ec61d435192e617dc4b9896f087a10dc1a885a112361b2c32785bb12d615a432a82f7119e170445985a50d1e30aa329c0f909251686202840307f625bc4b985a10b8230d22d0c97306a225bc2018405086e0fec21e86530c9e1afc4bb8c3506620bcc47588cf0b4217bc1068a3912d6203c3e482751299168611985a0914f12fc24e482b8a56295c54f854a901b0e141d7435186a225ca222c1db16950d4620283fb06a219c43024351888a25bc21c8403087a2e445f6880d06a225aa406c5dd1b01189627a8a31141111164b78403116611145c88bed05e625cc2e08b170d92259c21c843b0c42258c343849c8c43064c339895e8bef19c44bb4445888a10141fd86048b4316f42d044458ce225ca1a8c5bb0b31002633880088573183415c88d505aa0a8215cc60d06a20a8415c88d286a30e6416a8d3b05730e7446542a18bd22bec2d38b9e84f30d646288a2913e900264bb801511ba00244cd800f15f615a42f485a70f8a1f243e889eb0fda0a844948d4711f2183c4f3835912ee005446e800f05920b5c5c48995057209e469842b9928e25d442d836f14ca111463642a195f61f243f685a70bd20b544f340098ce218a40048929045a0cc447c832d054233f444042a1845a16fc2cf811718cd0a3e19888f884ef12b45f1808a846b1304633415b8b7e28ca004c22d0b7e166c2d0800f001200441ac86710ce6056c1c48a29070e2c6c0e886231712292c586805b01360a820f7cab70b661f243f684470c65056e1ac822d0b7e166c1a681ef04fa01ce15c8258802b0a3c1ae800f04e601cc00a815b105609dc6c38234860b2e3c68642a181e6061213bc2e70bfa0a7a11ac35d00e609cc0ad882b13a2005420085f7001e1884150827706ba07d414c8207046909de34e8d1d066e09da150c385054109de4918c8b1249056e00a84010bee0d74007827300e6056c4068b09053e0a642ee85fd03ea1884150836f04ee363447a4277866609da150c27306ba01cc007880d053207b469242779a1e22ec45288bd0d1e19e42b4860d1a1a1f143e889eb0b1a0c7c35a415b802a17dc1ae800f04e601cc6658277060a2894667821313a20a840ad8d82860b09cc584829f0bfa0c1213bcccb002a17dc34e835d001e09cc039835102b6274445488a506e608d414f82990bfa34e211ac2c905ce229a00ac35d001e29641398073002a2dbc1a9815b046a0a7c2ed82e7056e189411a827306ba0d4c0ad82771a0108d61ae807304e6003c1a9815b13a22dbc1b785f71afe36246c788a9101a08d414c88bb03ea322a6c7c2071b1235fc1ae8b6f06de17dc6c7828f1916248a6c7cd8906ba2dbc1b785f7046a0e141998d8d991623ca6c4cd7f14b200542fa835d00e609cc1a9815b13a22dbc49288bd070a25226c0cc61176135fe52c80150bea0d74039827306a6056c4e88b6f0bee) (ReplayFast.packedGroup 6 0x19ec4238961126625e44a8878d116d2816338868d0b4a16fc2dd8a050cf62622502c67b1b26363a4bbc15512ee265661d8c3d193a34924bbc1550ba61b0436586cd073225dc4ca84c5097a21f45d78880932b32d46c78d99099619ec4bc8d951a4d25de2e981550d821b2c36683990cb6365c4bb887d133e2644429896d127e19f447a8d310ce6281467f878d12ad25de6cb81550d821b343398995175e25dc6cf867d11ce2b8c4764977974e1b0436586cd1a62045c6cd8a9b151a0cac4bb84a1106e08e404083a7074a050c0a383d3018a026c1ff840b0c0226fc1a88d34975f21e443a8ae310dd26560aa8881132a355433e88f91a622ae4460895b07aa081c2da844709660f1c5d78c429b3f19f44784d9d82aa271c4304d9b822e291a6cbc3991b2e19ec6934d978d9a366436086731b2d366633d89849b2f363c33d89791b2b2b8c4a84d93916e271e4e38d918bca31826c7c67b13192ef62de8bbc9b1b236c2fe85f514f13626262868c9b0f050c0a481151b07016c0454d81839605046bfc0e91ac3038c3eb4d4f8cb619841a1834102a2054c0a786dd04d52b9606285e915c9352654389a694b715141788a5b0fad351e05586509a7708dc2cf4ae389662b8a689cd13095212cc4a84d1392f212bc4a74c2d80aa0522566cc2d0d41174e2e98acd0cfa23da566c1550d92333c33986711a26305433e865d11da23e44738acd11e9344e33886730cfa23c447688f911ce13d46898d398cbe0f1c259847a9a4b19e433e88f29a0319f433d88ee8d9319f443245d382aa1b242e9887f0cf219ec4cc8d31131533f602c8cd7028a289401a82568ba734042e984cd1a4a33f2698c2331535174e68081550cba32d426086730ce2174c43a888110fa21bc566c5e51599340667e8d01098a349608b84a31a3b2a6c11983de9a1f16fc1ef4d0182aa30ec2df8d010d0e224a680c155187616fc0058a3299fb279c61e46c98d92322e6b28926988719742db8b928d93322c66984cd0d921a3462186790cf6248c5d1891e9887322c66984cd0d921a3426686790cf6320c6218ba39536165455c46c9991619c432d86c9174622a4695892919f6179461489c699070cdc45d4ba38ce2322c364867b188619cc4428337117a22d464188c1100a2e8c665cd67101d2b361e385b3159a2e8a65ac67b10ed322e6458cd3196a33f46658cfd0cf6310a67ec4c5022e2a6c34685950945332e33d891e996b30f464ec4c5191b045c1ef84a2991719c436986730c52196c6458c8d1232244c41d89211a5a24743c68916991b0cdc645c65f117222d445788c109ea12cc1e38c6d981a2d22621c337116d30f633c867b130d30ee33c887a982f2dc43eb4bed98ce168a388c0e70e212fa61b38a1c96b72d6c02287149797262c33f8998936b26d42c14bbb845e022a4e3c65d138d2eb61b3889e974f010c02384a29747196c38c4b0d86c6234216cc2d916192e7e5048a2710e52e463a785dd174d2e3e10d836f064d21ce25b887297132e2445785a911752e262db85ab12a90d461068207114509e61a8827884ef0d4413b401586a20052592c35116492c6e1a88b1a8ffb0d443fe40c186a203025b7c3511a61066e1a8819a96cb0d4465a49f586a227d2576c35115d92d6e1a88d4682330d4408c4b4b86a22d9250ec35114390b661a882d8963f0d4460b4b1786a23232586c35117752a361a88a8c950f0d445434af186a22f2a1ecc35107b12b3e1a88ace92630d4449848e586a22392577c351163d28961a88a2495c30d445704a4586a22912173c35105cd288e1a88a22950b0d4454249d386a2274a514c3511451022e1a8808a95c7197c32d84f508092a7e0d581a709412a260be818509c2059a4e3c2070bca15f20e1c8f90d0626320aac3510cba198433c867d0cf60cec0e188bf1332262c47b82331ac60ca425681550672249c38a8b1f163632544e389a10cee12ec54f8a8911b635ac51c85ef041a0314068880f113e1f2428a8583154b0f042434a898cf2266433e88f7046619ec4c58abb13420ca41b7866101a629742de82631ad22a2453a4a9f8cfa23dc33c899904660ca41b7867b13162aec32d86610e9626ac3b0880f068228e413188db14bb151452e87d6938f0d440e18339124e055433e88f71ac619e44cc833b117e08cc194838b138e256432f86610cea1b1c4c08bcb01b212dc43988db0f4e28661068a5e8e8b15143eb415586a219f40e188f71ac619e44cc833b117e08cc19489930672249c58f808d0e2a325454f89a106de19ec4c5895910ae250c4b8865d0cb619845528809102a203c3b087530f920d041a1874501aa0344063889f1432236c2f7820d04ce099413485830db21c040aa8126954b264c4d08af11472227c50c88da953f0d440e1833b117e19e44cc867d11ee256425c82330652358c32f86610cea260406c88730f4e1d4c19c8927163e013c4ce85bd0c8a07d418d4a598e2a325250cc35104662aec196836305de010c0698a1d0b7a1b423a2cb03009e07d44ce85bd05fa0962201c5bd1ad100b601683bc846b0d9c1d941c38cfa08d46a7867d046a070c33d88ef097a23b406c84c111e2129c2014459936615ea11ac1c3094e19ec33c8235130e12f4260897d131e036467584038cbe196c577423583860cec33d8403098208d446288b68807)) (q (ReplayFast.packedGroup 6 0x22a0b6c52b1b722c02083c1b90a560f5c34d8371174a0c244ff88231042207c27d84ed0eda1d9c3c787c10efe0e7c1a18493091a363c0a780b50cd2041c386870f0ede1c1430982a70b2505360dc852b073a0f5c24987b30f521eec65d8d8f0a96104c0a68377187d05363a9876d0d6e29cc35c839f0d2e18541fc89f90f0e1d240cc814d05c205b418d81fd04161b7261fc37513f231ac3098bda8377184c4fc81bb187d36e61b7832a9b6f016c0e581409b6b0dbc5534bbb96ae2eec1934da38cca368a5d0c10b0b622e8423784cf022e0f7c253832b06de227c56d8d7c9b671ad46a086130ae135f627b81b913fe19942ca4ba188de133c08b8ba101c603a4196822b0fad2e8623784cf07be2e8261dc90b0f62016434d8371028206b44ff4ba1822e358c195832d0dda0b040a0805b1742022a2aec569078e15742c045b18216129c61d89271232244c41d88a91242248c26284cb123e245c48e852b08c60f5c2d8848d0fc61eaa61dcd7d187509061e382409afb35f46d98337117e132c45a4db388de0cdc45f88c1098a2fe26d8c19312b536be0c9899a9b5b19c44594dab913e132c44a4da98cea133a6d3c98b099625e26d2c34d065208ee15d823a9b472b6c35b4da18ce226626cfccdd0a9615240c480970379367615d834c968b00340ae8b4501152a2654481a302f936665fc88c09b2f1ad435c868f0a5626326cac4f701ba2cc24b5c32d0dda358c13b813712d5364e1198aab14ad363e0db8c3e973314ac638403b807600fc587884697070f4c25247e3878e1f1c4d882070b021f8c5c1856b0ada2e623f1c3c70f8e26c43f18aac93e714ac23181931142256c0dc84f7078e27cc2a54d4d8a562e744f086ba9a971f2c2c249c78a562e9440d8821137a1e3c35d898314722342085c4a7138e2ed46a684bf1316319c4ac810b0c5b08cc2de859e8217264c295892710ae250c4b8899d088e16cc422868f192e179416e862d14f6042c40483771a95353e37787bf157935361198a9b176a26044c98bb51316118c2958233094e278e4f18d398c122fb25daccf91189271e4e38bb5191534d63478c629987225465ac1b915c532763388c8f931a260c62188a098af25444488c438a56281261dc33711712fe645b819311692ed65da8bc991720cdc490478599ba1e143594bb5899633e42538bc9123e247448b852b08c619c4494868f09ea2fe42dd8c21176a004a610c463103620844d8878f191d2fe648b891d080a24925e4c4cb066e22dc45a867103262302376c13b0dd92ebe07180e90fdd2d96338898c96ab038c07487b49627038c07487f895c71a3c6614a43930228162318594938f131464546ed8396288a364cbf91841198633d89788cb701240a045d387e20254029459780b2095a2cac0dd18ad147646e836311410a1621f83ea846b08cc19341558d9205545e4420586b232520fcc23316c904962f5812482ab1b2411a89a102aa21fc42c85d30cbe196c330867d0cf623dc4c581171b36147464a81f9094e12fc2618981132613d451b8ad7101203143b0814106560dbc577834300aa052c196823701861f5a0fcc6c9046a26842e9815510fe19f447b867b1316366c64a81170a3a081442c8857128625c432f865b0cc20cac0a38cd702860dbc57780a3014a016c06288bf12b20cb411b87d7015e039407189811572128444f85970b2a14942818657133a301c4048815101e1d844f587530dde0d0c35c8b030902054c30581f907861e1a11ac20502aa1b2443f88590ba6197c330867d0cf623dc4c581170a3a2bc446d820d050a129c25f898112b20f1c5028aef046a290c18d4285841a174c0aa86c910fe19f447b867b1316366c64a81170a3a216432e86610656051c0a1836f15de012402d80c5117e0cb418d895904361d2c3a785b70ec21bb44d9857d14ea0a14124451d90b2075c577832a846b031406e8141113e028c11a42058d9208145e4442784662d9412f43a9884e1472102c1550d9221fc42c8857128625c42e9865f0cc219f433d88f71316045c6cd8c950752130c0ed86c70656050c0a38cd713420dbc57780c5011a016c1968959117e08dc3eb80e501c6260444f8c070a06202440a880f0ec21d4c3778a75160612040f282050786353a1d4c5d302aa1b2443f867d11ee19ec4c58d9b192a045c42c865f0cb619844c989c7094e12fc4c083a9134213d45a48ad71012031406e8761113e07340a08a8d0656026c1b783a516250ea6364815510fe19ec4c589c712b212fc4c084a713261b242e986c5133a111c0aa887f0cfa23dc33d898b022e19741e385b3140a0ea457187cd0b02081c6a688be95c7197c3c089c107ea11fc02480c502812816364815510fe19f447b867b154e262a4e3c6c91326174c0aa887f0cfa23dc33d898b022e216432f866112b20cac57783a90286051c66b80c500b622fc19682370fae03940718981113e12cc27b847d0f4e1d4c4cac207063525de0eb81c501151b260aa8977132a05545028673138e130426288790d9221d44378671110213d45718d3910fa1e8c2dd89b3112621845aa8c42938f281434686710b4a16fc2dd8baf1746271c33e88f4938f19c461d868d0b4a19f44e388a4987719f447c4baf82aa21f46ce8880940b05546808cb50ce619c46c78a05099a33e46cc88c50cb6) (ReplayFast.packedGroup 6 0x512293c9591302149c64a46538b2a235a2d8cbc9191619cc2d841bb8f52194c0dd45b18d9216c4454891d122e24a4347883b122624643c647498326247a384c3df1a5e2ae448f46c9991619cc36446ed95a212bc1eb8c7c8dcf226c44e839d11211b262d886c900d616c408b832b09420dbc2928337116a230445784f516020f1c2598b1110351b2619b8d988b6319c4645459591a6232c1ce88d889db15a42d58c2687c327ac5858b0082e3045c0a281430142288a0b6ca43113d04de38487648217084c12b82e305e2022a035c5b102da01ac085898f124205c451784c5130a132c4bd8953026e03140fe83e1113104de0b684cb00d625ec2d8810b131e24840b884c5130a254c09b889901ba0f8669a8d56873f118c1e389011591056623181590fa60f1c3734171898a26144a983d7099625ec426884b126e129c07c8113027a2c3c3d789df0efe1e2c40e815902e20b2454389910b5a18342c586390cc615bc22584431a822d3c5e34171873e097a0acc5c11592264209bc06b109a16c46db8137065a08bc0ac41378b6228bc03587f100b213b2035c16d099613142d8810b094e01ac09b8a2f07c2248c48f8917123a14ac2e883d702e2222a1f0c4cb098a129c1f0897d130e118c2958595113603a407187b087c3132c26284a707c214ac2e886c9112a32d464e45d18a56031458980e901c61dac1eb8c4d0ce213d45d743e1818a132c26284a71b4e211c499895116aa225c64e80b589ee06e43478cb516922b5c404880f102619a43e889eb0dde1f046a084830aa22e341f283e1180901ae0b684cb098a16c408584a7016a03e40218113027a01ac491891f122e34bc48e852b07ae170454386bb04be1ebc10d814d8efe209a035c0b502da132c26285b10216129c03585d101f2132c262823f094e1bb4364894f12ba210c497814d11291cb62e0872d0a56118c62b8595073a2272376c13d0226043c02184c5094e369c4a88897037213dc37682b90f121ed4382826105922a1c4c485ad088e18343f98abc8ddb131444b81b90b821bb2035c16d09961314085806b12fa261c0d9c6711b5d01ae05a813d0226010c07c816d099616c4253806b0a5606cc4a7839d07ae25fc24985c1150e1ebc12f877f073f086c56841b38a5603e425386bb0f5e1dfc0d983290436064c5688a608367044c02184a701f214ac35d89df103a2e9464a8be3011602343d9876d08c604f41b7832514ae2a0c35c86970d321854344825f05922a1c3fd895706c20f5c4b5839f09ce06cc3d6844117e101ae09e8113021e010c26284a71b4e1a2415c878900d61ed2382c2150e9101ae00c8951108e258411f81230652291410d808d1ab601ac3a48261006e0b245438705078226245d985ad088e183437b863900a6240a3a4c8d312a207d42b485a9078e16043e4880f14722d92382c2c9150e26242d684470c1a18e43f487d113d616343318b8a8573010c192825f056e2a1c04582f105c102d60b684cb098a042c25380b51246247c48b891d07ae2e643d7877f03d30cb410d882682e3037462740b582da132c26285b10216129c05a832b06de07a40b8897d130e0ae444d417183d20cac1b7832d001a132c26284a70e0a041c0a081ad02e1041e117831d0246016c04586c90722253c4ae8843125e225408388368e0b13140f4832b06de003444b81b90e0a05040b8ca23144a02340b8470586560cb4117800d00b6022c0d180c282e3132c253817104c2170437687050e5b253c386c39d12fd1c1629589151afa2272376c4c5094e369c4a8889713121b5e27b8d4f156905c626584c5094e07d40b8852b0d9222545718c9c8d93064c64e4171894e369c423893312a2225c6be80dd09ee05c4241847d078619b4332831b102e36ca0b8c79d0f4e1bbc4f587530e4a1efc18d81710aa2199c20b8db283d30cb4117800d1b6e05660458159018502d62d8816d145e132c262810b094e02d42c9805903d217464be89871886226a2c9c7b50ff2310c3cd41e98b62050405a816d145e132c26284a7065a358c195836f144a07a43da87f90f360ae62958d7c83d307a4344826083d3132c26284a703ea085412781e905720a9e29581ad054e253c4bf88950b521b5c57186091a7a1252153c67113e507a62628da712a2225c2d483c7156a15a45d540b58b6205b451784cb098a042c25382a7106e1a6c1b88593109e24ec4b4897d130e1ec418484631a9a14ac5d280191876208c40d84f309d21d9c3818343068217440f480b5135d164e0b685b1054e20dc51784cb098a129c27680590f6a1fe43b58527974a0f5c410878f173113b6376814088270e7400b42e185722622153cdb714a60cac1c88d63011505b60b6899283fb03a40fe420b8db21cb411241bb93d606ea0fec0e30fe105b60b6892683771ea43e8848d0cca19a435b8b8f0b1d066602c80e91b6e05040df808a82db042c2538ba112e2250c42b8999130212fc4ac8da707ae14ac0b680f909261eac3d489df137a1eec40e8da913421a3c53d8b491602004c6a0841d09d60ddc0dd414d87ae14ac24989df103a05320b6c981097e369c295810b133225641eb8859128625c42d884a7116626843478cb5113e05b4411881b10421d9c4de878f14f62d242498527091a10743368199192a0dc4364419981d636dc529832b0722))) (q (q (ReplayFast.packedGroup 6 0xce437347058b7e224a373c87911021a3c27a8b49101227ac35a8b8b066e182443d8861160a18c236bc67106411a661e684828b2716fc11982588a4f2e2c35a887b0c122c12190c037067221fa175c6990a521ada170c5bf0b2500de01b800911e20cc4490425b842608b412d41b987ae16a42b487031ae61f4c190403783722bf401b41b9806e19cc0dc42a78dce225a0b6c8f511de0e744734037806e2474004815b866223b201bc2eb006e0a9c17089290326247c262816d0012238409189290326247c27a8b4910261f0440786ef101227ac3aa868f1076246448b84b3078e2ad436b888b1b3e0d7429284a1093a23ec07c8d0f07be0de45f78c1f0d69042e19888ee806f0b8401b84b3122d00de17582e112521d2417582e1125200dc63f880f0dde2ad448b403785c2245c170888b02da0bac153800911c2149c183892909ea1a3c4898919078e1b5c01b810b11f60de451b8b110d262024407881b0ec21bbc3e486b5178229d41a183e108f62ab42e781570cd20c6438f85830bda1b7a085c10b002a1eda01bc92900b203a410a8037020e06b4492815b1492248a36bc929118e08342f78a390d931c144074527925213143a442e185d60a9c00486d70662002417084b311cd0b8600486c911f200240b684f51692203c38488c30a4e14941704527906a2cd4250849d0a4e045468783df14661cfc6c181068e1313d410685ef0e0a0f1c47347058f921bbc62f847a8daf131419886c9999a23e2329c9270c4b0cc447b45d1819a302a2d8c43508661ae2150c60d0541164e116859e8a4f085410987c289ab14ac2578cb688b3251c3478bdc82c70d340b1835288072ff463586b487c303345be43a9937a31fa0b1c1a302c50e4e3328c54870719c445043618d3e203c37787c9184904b64de812c85ff12cc3f142eb8ce20a9a170c68f1a7e0ae63478a96854f06e449342358d3632520dcc3310371042e071810a8397087c56841b9801223da019c0330779065620e84d5180505b60048cce8217044453140b58f46198c22c403780e206140be803709c20ea2035c3c7119500262d8806b063a05b405a80091246244c41d8673123a042c02483df122e2ae40a2891e821702d4646891f123a248c3848917092207d41068107118d002603585b102da02d418e8009126e212c4c78c8d130a042c0248953028a0566339897a828b0f5c2d4812308c612ac1e3849107e207fc10887790ef61ea44d88b0f091a11fc0ca80b10705042e03585b102da02d4004867312f6254c05a8c8d130a263c255849103ea083446a810714660c640ac41078b8228ea05acd63046a279a004c16d0ce601ac0b685b102160f7c55c805b00b200246b18d13016a03e408781130b26022c3c48be303960dbc41b8a3303721cb46a6897c816b344c02d832d14460cac1178143011603141c88671106e323c34d80b50f4a041c4be410b82da01ac0858673191a344a085c16d0ce616c40b6806b001232346b1810b021e044c0a28a3305c206e644b897912a226240dc86d6828b2bcc2e086d5150e323c11582610b26051429589f3198505164c3870512f1042e2d8816d00d600246468145028e0cb4062821b057218a457985c10216323c12580b513e60a9c4be40b5912e211c499898712f202d44a842b994660ae4170c52b0e5a25f4502889a8573225c4c3897912a22624559860d19ca1e72085c5c104c20bfc511400982da16c403587650012012402c805b0ce6344c03585b10eca05b46b1810b01f2043c089808b17c620dc1b881cb146616943b6898712f225444c483c7088e2f3c5c083f483972f8c41b83710d3608bc57985c105d609640e58d4d138e084c3fc41cb930e25e44a887b5131a084c31285ef11a5042e517810b1446050a085c0e307c1002603585b10eca05b400486731a2500260b6867300d616c40b68d630eca100c08980f90d920b8404581cb029203a415c810b0f6225f4115878903261b541c98009132d042e29580c50ba2149c115878902161ecc4ef86d506de194c3a9881d041a0d82170c22f17c620dc1b886d505c21db62958ba51a9a20844be878f0a4d0b864c382e102160b8c5ae87b48dab17043fd45278d761fca15cc113130e2d54115878902160ae42e082e088071b240a28a2f01d20f865aa85d10f6105b64c9892702da16c4035885913421a3c1f08233046a262c6c9881b137a29ec63384030b3d0f864d0899907c2262c2958527113e1b5465a45278a4e1b5625789588a4f268429380f903262604075852b10b21b540a4805b12b229141eb836f092627841ca46d59342149c08980f90a5621640e5808b17c632545d288210f1e124c1eb89588a4f064c0ba898087c3045c3b28db5113e31fc1f0880882eb03ac0a18db7144505b649385b100d6149c6b1823502ea19d40b6436194e60c6a0bac06b0b62149c6b1823504662fb42568329058a022c1c9805b03960d846a481491392188c36a85d902ea0d4a11ac233022e2ae455d8235145e33f41df45278b6201ac33a8527191a05b2293c67513321d944c58981122a26742548d6312b2149c2488be306c21db23b2c17101c61d923fdca8704bd1fce24983d7129d1eb607687d682db262c2958981095205b23b6c1f5041a29b454388db011617ec49a4765822e05c455c8a2f01d20efa364c10f01c6) (ReplayFast.packedGroup 6 0x15602a80b704720ff40ca82d506621cb426685bf0afe101c2d98671051e1a3c2f2883503d229ec1cd84ab1012083408589eb11862c0435a85250c122be459a859b022a08c4116808b1ab61f0a1fec3990c6108e605b82390c490dd623184ab07f908e611c8195016e1cb460a840706ea0cc44794407866223d21bac0b719aa19c414742d58662239a11cc19510f621fc005887d0ce233544404195816e0e64667414d80b6052205bc407029a015405b81bb12b21cb40dd8d6304660b541968117021e044c4c58c6709560c644ce85b3032a08e4331869b192a2f8c13b89d300b6296c0a48ae511b50c662de8d491a760c2e02c87d685ab1cb40dd8d630466129c261898b18ce18b44ce85b3032a1ea411c869b192a0cb413b80f9021e04f435d8a5b0d5e236c16a85e91ace33ca0cac5b3078e118c4b88857128608cc3ce87c5155e11ec2e8831901be2adc2c0819513c508e64f58d390d6907a62f2841c837734c44f340b7880e053439680b712b23054338895712b633544aa40b7829a0f7c11c8999089607a455c898b09560f5c0dd84ab080e08fc221856907ae118c18e87d113d60be405b88271a820c2c3878731044906ee22186630fa20dd40dd444b8b5226620f4c72d029a130c4c584a703d2110e3ce87c50ad20f1c3fa8aae83d30f5c3d48b0f01f21f440f443699ac2227a18bc369030902de231831d0f5206ec17c8b0f0a6602da11cc3df080e053439684cd182a19c422183171336267c11c898c8887133455c43178e5a05342038c15062e265c4c385e5095610766658a7a862f1cb40a68407182a13343478cd5078e2624255849106320c5a203c14d00aa101c221872d1aca13342bf8671083a0cdc40288bd14f6202440789eb1ace2c042558525166622da203cc83080e110e1cc8884883b0cdc4604407829a0f7c6b2872d099a19c455c8337116e124446083190d1e0cdc45b83c70956124418bc3170fed0ff62818c0d13ad0e6e1e385e518520d2a1bbc21b04910dd6357858a86db203c3e48a088577118c25586be829b21fc02a8d090732334c005887d0d1e179463c852680ab0dcc02a814d193508e6255849106320e7a0a6c05506de07c40a68328828b0c9c0878d65192a24b40a282150fad05361b782391aca2a9c4c5872d043608cc4cc8959029a031413f414d846626641eb84ab16ae08bc4e9822b04361d243eb8059028203e4587814d0f5d09fe2d48aea84731cb419583290ce203e408b821b131a0cdc4608c150466267c4cd860d0b4e16444ad41f1910205ce338887e80ab0e6c1b9872d073201543188ccf11ee305447a81730472239c6a885b318322e14479417386e605cc0f842398b7e354a0f8cc1511ea133441a823903e2016c6a888f3046208b44e9808b16721f0a0f8cc1511ea133441a81f08473305447a84cd106a01640f8c14913a608c46a9417386e6305447a88e310661a3c1bb80c511ce179464b85b3078e29ec22584431832203c5fe86ef14cd04ce4cc895911b628e42f787cb04e90156352805506de3594553898b08c62d5c347837706ea1cb40998329045608cc11789d30e921f5c00c80590282052407c84a7148a02344a1885712e226644ac8bb307ae20c45878d730f5615bc4de8a7b0d4610744834145864e044c0878d65192a24b449885970fad01561b78b5707361cb41cc84cd00aa0cac19481f5022e043c0f68145006a00ac3b6814913a608e419b88b711761244442414588120ff42038c35182a1f8a099caa713160ca4062814501c604ca0a2cd6504561f5c07480c50267227c69a895880ab0dbc1b983710e5a0e6441b84cd06560ca4087814502661db419b80550f3208dc6d240558656045c266876d116e2d5c19481730292044c02a41739b3a274a099c371106e0dbc1958113021e045c1948b5707360cdc09987f30656043c1b68798826704cc062869d01d200bc1a682bb011607c460a817304fe0bc41518b1908ae18020f8c399116e07c4441436d99a236920b9c40b16a105161b8883706de0cac08b872d099a0e640a281730eda0cdc45188b706ba220c06e81f19a6a22120b9c36f0652086c1958113021e045c3968b570d1e1a741cd846f07320314099817306da03d4017833703e2305452282331262356c58c85a5087e1d943fd8759192e25523fdcaeb1a8a255a3b2cd230ec907c644188b718c622120a2c36f0656044c087811706521cb42668b570d3a0dcc1cc828306da073c0b9876d0292012419b882d115622dc02a8799046e22ec0a2888480ab22ac4168049099a0154442808b0472051445d417386e220dc1b7832b021e0ca41cd80e902e607c43f9cc150f121f8e11980171a8a1ec20f8c3370f3207c41aa46a587360dbc1cc8cd310fe002c43e83290466351443d459189560f5c58786a50b210c1610185e906091db65ab8a4500b607640a4476593122c844c34749821e0caa396c39908de0c82364c3c70d921a7a15fcb61085a2d4c15f89be8037006c37d470987760ed42c14321806e0c843848920855f0abc2c6470990d2013c6698d030daf002c4934321806e0c8468a88748da720c423682f886430c8436983390dad1b9e23382f88daf00dc43e800b19a51b4e19086d70dce0dbc1b983390c521b4c01b88791102219427a8cd30e0a0ca443d821b19e91b9e36b8321006e)) (q (ReplayFast.packedGroup 6 0x1db6339891c8d231a442f0869e8ecb1dc43c9470b936226f4385474d8a56124a3a4c5b515991d161c38b7a8e630df41a181910d6d1b262f786c884e30d7458b827119ed1b5e36b8cd28e5f1a3c2f28719052a2dcc407472d86f60d0415686b48def0c6c3e4866b12e51afe1ff840b0c091ae6513820e8d671f444f58d07186e2e2a34cc6b30d720aa463546458b6e309a317c05311b61b0446346258bde2a4a08fc19d023d16be2e28cc8891707644bb8036876b19141da825888f317bc229c20d04e9100e1088caa87fb13cc274847906150fbe4e6808a8193179425b83c70b661a4c2bd86630cd21c643a680c887b3083455b439b89e61a621c8c3070612237a168c27f12ad07de0fb821d05a10e3e10d827e864310cc1904373841e0dc662582ba8673250c42b897114f2103c4fc4321886231c44b0431797be1a3c4ba430b8a4e160216ec313128909de00680050fb9078e3358582832b05543398320828b169c1cd4133841a015203fc07f0f22114a085c10b117616e44aa410b8b5a16bc45740ef82aa0c8205bc0e701de1fc2032c033090d014e19c805280ab17bc573405380aa19d40328625021632541b88065091608fc4ac89a100a6267443f8155073200dc02a84c912e2215c4a1831d032a051405b898b113e16a4201410b80ca21fc0aa8399006e0154099848b041a236c31284c9125a05d45f18859021505d607287ac80a7015433a80650266083446d8207117e25642d9862910fe01544b88857128626846b481e314f62664404880f13d61df43e4833111ee06541fe898b192a0dc4029413380aa19d40328055073221fc2458133113e18940a2c155006e145426480eb090e073c0ba876d0292043c192805900b61f5c13b8c5b042600cc18b410b93a6042c185814882670194312806510fe01540aa8399006e1324245819513160c7416e823f12b2268442c897110ae250c0a2813314f628e46b488db016e0bcc2d48403192a0e441c7892d13a6022c1ec805b08b62c643eb802f029104ce032887f00aa05541cc803709160654633898b063a0b7411f895913421a3c4b888571286202440789eb0efa1f2435a8609026632541f78999016e08cc2ce899d0b4a014a099c06510fe01540aa8399006e13242458195134221641c8838f13a6022c1ec805b028e0c9452d8bed0265065668e8cb2828b0c7403282dd091608fc4ac89a10d1e21fc0aa8399006e0154264885912e2215c4a1837314f628e43518d6911b6139c05b81950ad216a41ef8cb31316100c64a81450c5e24b411787c513a616041ec83c10fae03b4243437380ca21fc245831d05ba08fc4ac89a10d1e05541cc803700aa132442b8943101227ac580852506e618bc64a89f707df16a41f7462f80ca21fc02a8155073200dc26489a105ba27ac580852506e61f442458959067e2afc4cc81330852086c0a243739666262a16ec36f09160dc464a806506e623dc43f8abf134205541cc803700aa132442c8133125a051411789d307b20b743eb448b80ca3592086c309192902de4cc85bd10b202dc0868233163e0cb402c8117021e319c69d87d680ab01944c0815500a90196339806488071a3c1f78b4909ce29ec2f68c1b061215a40aa8b2f0f0e1cbc20187c509ca122c0ff87ff077205445ba872689171f143a58b030b02031455244038ec21f444f58341085235046a143ef861215a40aa8809101e1d843e889eb05f21f241a084291a8211ac27281e704150b7602c80ed029106ee076801680a71a3c0aa8b010d6a2e5c29985310c2218bc16e84030dd60f1437b834b0422014c1f7848b07e9056e0768c2c80cb1afc0aa806502b60554032873103761cb2398c15500ca0e6401b8671130625f4398823f182a078c4bf473182aa0194396c33711691c3e26686ed82aa00da35fc15500ca34120f1c67903c51abe2d585690b021f2c351455d807e00f42c7424f8bda15ea079c98d022e2202067c15d069203cc01a89388193179425b840509fe0322026c24f009900960678024860b0b4c18240398b52157200dc03900351a962548d94887b12a421e44258846109435644038b62100a0dcc67f03710bfe2db82fe8c63055463b404d84660132012c3cb004918b62578c208bef16b464945918cf22692182c5ab060915fe32f8da2873f12ac1cf456f8b5a17da085c00d0215023e33f85908037023c00d45278776300a256c67f0dd9115e1ae8b448897001467e4443898a2e8a13bcd6304ed03de2d380f6833300140cc443d8cf62e620e5c683039509fe33f827e857719fc15d44298cfe2b4220ec1d71435101e3668cc8806710a401943fd925a2164119832d04ee043c3a243b585c6022a1cdcb8b0ad227a2167c4ff0bda1a7a064c4b7078e16cc65e857b0192035c601420f89562aba0f1c5a70c1a17943478a7b1a6e35445e1880905ba0b3c21787d113d629fc35a803d03c60dcc1074375878e0dd2113c1e7044d0c661da83bb0af50b560628170849711f4334858c841f10f4112406586720152026c22f0496195c32c85f30c4d0096032820f009a00945d4428f8f12305a11cc5b3073507a62f283c70d42203c37787c9197906566b2823310b20cb408b810f0226319c18c410d8986319c31640b78466216419684ad026a352202ac0b700aa1892085c9d30292050c02d810d0115) (ReplayFast.packedGroup 6 0x1894085898f03b621441d983af056e1bb446b87491636022c54280a30156265c0a485670aca17ac06284e70726122457a474983b60ebc1d984070102069c5168cd704aa017a376c1db075e0ecc1778acf05ea1a660d388168c4b0974085898f099a26622b9c35b11260ebc17d8a288a9f0f1c62244bd858a189a1aec10b131e1b341ae425d90f60cec4cc88bb0ce6002c4aa897d132e33ac2d984b701b21a3c0f4410b92aa1d244be8da1133609744cb84b30216139c2f28d6718e51116574829506350d361b288e50f3e25da0d9c44d05b618ea085c6251332042c47541a18a561ea44f5848f072a03e46dc410b933233ac0d988bb034223cc34c899909ea09744cb854f07be2554085844711fa235c1a6890b0c72204c3e085490a4a064c2228986869b1c541c2835704760d320d9c1a111e606cc34c87b1097906864cc81a1113603743d241a18d3209744cb854f03420d641b1890b11ae18e42f5880f1ace25520d0c699039a06cc4cc833311760c1c27a854f10a206040a581a106de068c3478b1b0d46202440a88130ece27ac3e083431056242c4c38387098a361a0d0c699039a06cc4cc8851034215cc0a146998a821bb231cc4f5146d153e4aa8999096623aa0d8c4471962135429584fb0a9e363c0d88bfd0d3218e209dc977027628820d0c1810756068458d47b190a2045c20e8a2f144225dc08c814100b21ec20d9c1b31331241e201878692072ff434c8634836706cc31245a187660ebc17a8a288727261c26288bb0d5220543a9868d0b4a081c574899483671d244be8955096609744cb844707be03140d98987098a19c424e899b078e149427a83930b4106ce3a481b312f91e9634785a189ea2554259825d132e111c38587bd0a9214941ef87a50b42261a47ec5eb11f9189643d825d009e265a12ec0531246189412e43ef86c628a43a283ee8e5f2764581425d933233ac339897d0e5e242c34a825d117625a449d884f0f1a255237ec3591202074458b8a290df924061d783b3060228a2397c05312461cbc1ad899b0d1e097445d89691276213c4aa878d0eb325f43a4c67313311cbe3a4805312462144542838904ba22ec1d7819d06561cba3a4c25d1176014c4918d110e5f0ccc479425d8e9218a44cc87590d1a1cbc6c489870ce20972426c367188d1d5e1ad8d108c430d641c286208da70554369474980a61894491474189961a3239dc69b13f51cbe00589988d731ae45a146fd85da0eb2343c4f71595189636589988af70ecc1d7838d163515ce26284bd8326261a24ac34313b61a821aec053124509c61ae827103050cfe4de87c704061892185c13f0f42125212ec99b0016132c0c9897c84031eac253815500760c8434484cd18ce1dec3e98953130a118c100898f085216a41eb803904360fc40fa804904b90806253846308f61bbc40787a313661e9c3a9879d099a21340aa86870d12206c3ab8bb50b32167c47886090586086c1838201132200dc4bb82fd07621a3c1b782f90d4e1af419185770ae617b429881030636037c185420188f61e8c4d9895304de198c20241df937a1f1c0aa85bf18ce167c022859905861a1c26686730402253c19f85e503be09ba19fc67312fe00dc3c98977158508064de89b10b7e319c2cf80450d0e1334253847b0906118c06e8201112d09be2f285b30af508060aa803704f228dc64a406992521a3c077883b1226080416985eb0d421d0440a880f0e861f2414385b50e5e1d245e281fb083612f460e801d0c220cfc048826f0e761cf436e86fd019601a20cac195124d23ee0778926834b138c0d248e382aa0c245e648df8222128a3fac7f509d9224e1d983ad03ae28a23e1c7c30d7a19a45ca48318d360d0c53a814f02a226da1d4c793123619cc1d4481799ae3362402cb570d961a34195813b02262a141d843a9916a0ea43fdc33311d90ea645a894f0ce216dc365879112f2260c1d488d1025225ec26687fa825304a41ca47fb8d961a342dd897d0a3f15a409943a993061b2c17b851f0752073461843a98d961e444bc8895075225ec26681db15160ec45af845b15dd147e17b86cb0f222ca41d983b106c60e2c1c6851f140e133422d8b2c8fef19143fac5ef14611f8e3e3870309ca093a1d4c3950752206a3c9c6710ce61e4a127c46b08d20ee4093824e8f270e6467f897f05fa170460a894f1a321a346c4879319f225e43f18cf10cae194422f85dd1552016c10d826103ea0a4c30287f3151e25f23f9c429137209d23f1c2fd0b82305468c879312f6362430486611306365c40d89bd18fe29ec44a85ef16191f0e5ea86bc8f270eb41d98977058a12522c4c20d0f5a0c6c1e283cb0e960ee42c4477183da2fb220dc5f10516106c2c2470f8d362ffa077c77101dd1b5e15e85da897b1db447d8695040e08e448b40ef924a12f42e0868d01de1c3c36b88688e1f249425e85c10e1e1a3236bc925097a170434681230ce61e4c26844bd8fc6248c4548925122e12f43e18207123e19cc48e833b092221a225ec9170d12129c3f189231152249466786d71992132c3c889210ce2247448f892908c6081c25e47e3915224942dd868d06761c3c43447c391520cec4348791199d12f627a803881df130425e80ee8f5b28ac18d4793899a1b5a3c8c4c50d1a16ec646477d836a2b8a3b8cd2b0329))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c18f8d0692ab129c2628b31130925160fa8d369277140c66349378c5224d60298bea9263080c5a1492d91ca248e0e280b48eaf12fc0b8419b86b61d5c1c28a91075e0ba40cd49138b76176a485c59d0d8a0bf42f985bb0ca1240616e883091fb016c0a348f38f6a051a475c2771965239644983ad07161ed246bc35b0fb923163fc88bb80b6049244dc1250761224e1d783b3060204921a3c30901be03740668a0f15820d1a43dc3a7065e1e5a42cc113008d14c647187c515f50f2625584630d360c240aa874b0ea21ea417c89c1057611ec1f0853107911f0e11b85c5164e0ca215ac5d101be149a064c84b12ca24dc6c880c8833b1a6c1bd86150f85029e1c28d11075e0ad40ce80a7008d21566968adf17d521462d087dd038a0952427c2fb1631058e0088273002a058a3bec52b0ef921264ce83a910f915ee3da8b19011622b2042c08b008e02141d54005800a15ea420c00517d115ce0028572869b00141a6413b800a04ea2d0c0050b410b6600282d887df00141f746fd800a1bf241ec005120109c600282708917001424547dd800a224a1dac00507691b5600286d483f300140fc47b5800a25da3ccc0051b0d109e002842684f3001413c4797800a2c6a060c00501811a260028b6e833700140cd4681800a27d2333c00515d918660028b4a8b0f001450e44bd800a2c5a204c0050c310b9e0028af084ab001456741e5800a10220c4c00511c904960028aee8217001452240bf800a0b9a05ac0051509022e0028a28808f001404540458bca25fa021c52f0312152a020cab9022e130c5c1400f8a060374007831b0ea226ac56e400f8cce19b456c400d89ea16cc1e385e5190a02d2002c00510b21a240204005801e001400682550ed6161c05f81250fe2011c021839d09790106007800d000a079412a80450082216412f82ef0f2e02fc33887ef0d1e17ac3b5800f000a003409287f104aa02fc2c3860d02161a040238043088e0e742d687b515b627ba2c3c25510b2011c022859b07bd12f625187b4824b2164007800d000a049426687dd066a042a092c4bd024a02fa25ec00f001a001442c80430082079451687dd06761e6205fc0bf10a9077e2c384bc8007077c00147718ee2000a08ec11d0005164e2c9800284b7096c00142e185c2000a153c587054d20d666d800283f307e4001482f8b0e2f2a3fccabf00051ec62c38b888f4b2ef4001479f8b0e34923acc5871879110e22180028e9334ec0014427884e000a39fcbed00051c164e880028477161c11d46ed8e0a000a324cb070005189e5828002820304040014625994e000a30fc8c5000518765db80028c332a3400145c59802000a2e1c73f000516fe4f28002846308c4001422d845a000a11bc237000516f630e80028b77186400145a38c3e000a119c2330005167e2c385c48b3b16f4001459b8b7e000a206c587081908f62c3823c8b33168c001443d8b3a000a202c59b00050f7e2cf800287271664001435d8b0e189a15cc5870b8509de2c383de84bb269c00142278b76000a092cba71092049411340b5878e12cc27a8405016a11ea113c00f001a00143fc88590082010c029883d145a2a0413b88410b7e000c06c862a817f003c002800d044e02fa12ac82f0666042a120c2410879089e42c85c1008a010450141e5801e003400280be824b19cc42c410b9ac620d205fc0530f6d00a605f81a4800736843ac89991336014c491825d0216263c20385a5005210fc092890b0d2a079400182c90c9a265c2f28ad483cb1a54376805312461a84603889b06c617bc46b400380a6248c085898f04ba076c1ae83b106de04944858695061210fc37684070b4a11bc312893b109e202440a87550ec21d4c1a1834104c6000c46b8363113603740a88b0303ea07941138a2d029202f407a8019005e0a742ee8649132e2f0c56a82ab1675089e376805312461894092890b10121d5440a87530d2a0c241b787610682000c46b8363113603744f5815510a202941ef8aef12aa23cc631873b16ce261a001c36f0612097402989230216263c0ed815512762144427826504ce33b406280df019a050c0a4800301f202943998aef11e60c8c1998226824b1bb412e810b131e014c491840706ba076c1ac83571136235c28180dd024a0ec434783850d4623cc40a83071431049621f85a50592193409289968053266c376825d0216263c0298923080e0d74237862503b6159c2b284e70a4a1d2401483591136037415c83b10726095405185af8352205a15cc15506de0ae2014c74906ba042c4c7825d00a6248c0ed86250ace159426f852509ce266c3768155121628dc404881513d61d4c0148143035216bc5a083b08b5f0974029892306ba042c4c7885116362a142d7402992160974029892306ba042c4c781db018a00a40bd8b0301ea26b4290836b03ea0044215842d0f3e0bbc10388ba8f3f0ec4607829c8e930d74085898f04ba014c49181db0c4a159c2b284df13361bb44288a2d029206a405e817b01ea148401a802f08561d241b58acf076202b414e82bd01151d26085898f04ba014c49181db0c4a0524062835d0aca28b40d4885107260ec40568a288727014c49186ed06ae235c1ae810b131e09740ed86250ace159426f84e710a22c6c54289970bd60e4c244853e8ddb0974029892306ba) (ReplayFast.packedGroup 6 0x220e3c1c7001107260e4800888b714dc00444558a16002221ac509001110ce283800883b7076c004443189760022217c4c30011101e2ac800887f7155c00443c98ab600221a4c45b00110cf62aa8008866f14ec00443318a720022190c45500110c7e2898008862f145c00442f18a2a00220e7c1cf00110b8e28c800885bf154c004426f8d9e0022100c4c9001107f6266800883ab1b0c00441958d9a00220acc4c1001104b62638008820f0754004407d8d8e002203dc6c3020d00de1ad86c505fa1f72001c971000622c401b833b10e100de100807b006e25b4113867312ba014c48c86cb080e1a340048193098a258201bc003116205542f285b5086610d4217868f13dd000e100807b0b3605540018871006e1a34253867312ba036417880090982252c4b083211896083a01bc26f001219cc4ae84b504de002434e84f517ee1eec4f58316800701ec339895d0b36055401b868d1b12252c25384cd078e0c8400487ab09ea000a01bc67312ba1a740aa826f001213d401b868f062e1b2c40d812d12d901ee0fe82e312e210c40aa807b11d20ccc458819512da2b1c3e987d50f8e207457d88cd086610d400989750b621b041b789f080f715a44b88433086a055403d88b10b5605643ea881d0026080203dc971063a0e64171812300fa01ec2188155047e065419e896d0ebe169c56387290fa61f443e387e915f60b7c5f34195982a00242e086cb1b121d044a58d13032a2572178c433086a10bc0aa84b509ea1a3c50042e390e225c40aa867312ba252c25b819484df25c436681fc840319c44ba41fd80a624620cac435086210bc2b485a9078e31ba0acc431086a162a083c053032903261ab8850816f081c69b4009816e22e4004828313260ccc19d833711e221e449080c9020e1b2c33988e50f22081c4bd895314260d5c4c280dd12121cbc1074107932605644a680b711720cec43c8337020e28d444c8991037f140c06e82070bca16d422241b9898a2ae2083c9930ce626444bd80b711720cdc490833311e2253419d8879001206244848695040e06e2064c0b711720ccc478833712420cec43c800904aa044c1c6832a816f02dc4c940c18c8e030205bc0b7019221e205bc10711320024141894d040206fc47883311326248451a8a1307660eac05b8935169a0d24347826f0fe207f417182c1008e068c3dc86730302129c262895312f6139c1fd898485c725340838899001208040df88f1066228d4141892114260ecc4c9868f126a0c7c339859b12f609640fa81b884df041c44c8009040206fc4788331146a0a0c4908a130766264c109826f04b20c7c2cd426f8012041c44c8201037e23c41988a350506248450983b313260c7c11641bf82aa00dc0838899001205540df826f04020a0c50981cd0c420eac1a481250fe208ac5bc426f821e038c6db804717760e2c01b41bf8402041c44c800902aa0a0c0df803714262942100c00902aa0bbc01b41078eca0554083803682330bc41718046820f08043b2800905de041c3da83751442084c10a810f0fe1041e4a6899302d2080408087650012259442581891212041c0fa8213042a1fc40878a21065a0cac08c824d06de34dc20e81470752031426285031606254c1e48984820f00244c982010eca09bc4c885c1100a22ec083426f932609bc0ac43758f6a08bc5508a2084bb231412e420193261d944a683750ce6166c4bd850301ba09bc49a868d1b12254c4aa83c713620802137c0dd129a140c35485e512a60f1c2d9848318461e8c33189b304dd0dd6478831f0eca254c4a6868f0d521ff44c885c10e8236244bd837513091ff64a685e51822203c3398d6712f50c7e4a6868f063d1d9643c89930193002c4a980c913211aa64c98159094e264c06e894d0a061aa43b2868d0cc619942e0895313220f1c2408a2704dd1aa64a689350bca1aa440786ef0f92254c3c9c3c7090219a41374765929a1a342cd85c112a626441e385690bca09bc3e58a108e8b0d5c3a244e184421b6a1e8c3090d2a06140be84e702962ddc51b4349800e03a40388a88861710441e88765089d05360eb814c8187075c204400993260c2c06188f111aa0d244c88935041a19cc4bd894d0bde1e444c289530956003c44c8463078e05544b2884b0d1e002437e89090612115c37688b90b6e32a466387c50f9e1f3427784ff11c61d4c4e082b519d9115e2b4890f04e90d2646a8953041a2534347823902b10c2e4c9830b12a6264443c80c9929a03240ac430b932621e419d800b1171033e09287f88187030c1a4899308ae033c314893506de1704346833112420bf44e7876907620c2c02343498692264a22bc33311710d261a488d4818723544c980c3069308344a689910ce625ec34781b98472254a061c993066622e419a88790662248431487930662248419a887913261b2c19988b90b8208346c4898508c61a34253895318ce0bf4183831d129a17bc0078899039a09e41d889090d2a06e417085c303fa0e5c0d381a30332030c3f842718d1a33e41ef40b79132022c0e88389070e0d6400a806f016e09c40be8457069213843f8893916c200ac10a80ad0ffa1172138c899002a0e1447881fd019f0cd443c40b79132022c037801503a20d640c2827103fa02dc06749698226205a18fc94d126a1c6440487d113d6)) (q (ReplayFast.packedGroup 6 0x123a168c25106ea1b040a380e503fa212a128c41906ea023c02d82511135039607284890d82106410d808f06ea00140fc859106560dbc09283a100b610740a38261018a13342e082d107510cae360832a8b23164420c46c1883208bc04786c08833023c1ba800508321e5c1d0832e8b23023c3398375045e08ac0ba859100b20504360c113064a1da4023459181ca0dd4047899d0fae043c17e841d113503960fc80e50ce60e7448a894e86eb1fc41ba4427909e0ec2072c42703f1023e0478591043608ac11787d903f20394137819500fa0f746bf89a1133a34cc44f40e5811e164410d822b045e1f643da8807103207e407286c50d822674213c39d12b103960478591043608ac11787d90f6a201c40c81f9073203944d08d2d122a314a072c1f9011e164410d822b045e1f643da8807103219fc347842701ca064c1ee40e5818a0e6436580e519fe12a4231885503421e72213c08f0b22086c115822f0fb21ed440388190a5607e4314839d178e207c3bf8426909f32bc3cb481983f20e644c58b550d82349c0ca8897131a13f467a4807822e23f427847d98f6a053442c81428b2321ec12b838180b6042e092810a84bb09bc4ce408f894e07e413b808f07020dbc0928385074e016c64a825704c208ac192868b1b02107444f80c502ea0f7434d84f7099a16444d0825d15ae1dc640d857e8b231b1415c4381811e07e4553877104360cac07c8113027a1e5c130868b12b2129c3cb82610d16262c1eb83810fb21e3c28543818f2e098434584291315023e0fc81fd085e09bc100807d12b2262c4ce898113420f5c34785ad0c1a16443b8821b0702023a3b8c87b064e04f412b459183f20dbc09283a70b22016c65c46779a0e2622213cd0712ad0f760ba898084bb140c38541f9846607e412e88c504ad0976462840903ae109c2cd81f504662a6c40c82130ee2182433b8675084e166c2d286b104ba00141b580eb0292080440383dd134220443c585e50c66111c4ac425d884e166c0fc825d0d62133c1008149018a213664a89a11ad2022233bc1f904ba19dc4ce89591302236c43c85e9109a07bc03e481984662a6c196810f0812075c04184270b3607d40fc825d0d62213c01a8031042a20640a488510c461004205845d153a08041fd817f133a21e64ac898b1302236c44f887181ba1ae2428c2330e7d213e0f286230e7d212e10089809063304446e83d91305201e0fc825d13391ffe0aa8d13113e256464a898113161a6c29584f7088e280220cc25706ea016c44d41c7883210541f541bb83b2071c02340e581ca06ea247c3ff0642130c0d5853e820711ac081848e8ffb0bb42ce823104b103fe07f84f511011fee17e83aa8fe30ba43da475d830200bc0c1454b8fe2152a0d8c1b1037a1d723f8c0970a911fa613781db07611f8e03e80050f7207243cb83ac8fc30bf43f0826f07591f8613787b88fab0ac42b846e384be098411881f50f6a329418d46cf82861e6408a823107691ac611987148c33065439644f1824a2cac30c43c984de0f2213ac6590caa167430483d718ba09d220dc23114810c2e3c589b30b0a0c2c31d401f93d61d8434785e904060b4c2da8c1d1856338c4b78c0903f6106c2c28c2f0cd619a40488bd9003e0bfc5fe86cf0dc61e1c27886b109b91eee3cb83b08f7304940ee80048f1b1d8437d478782a2054c36f476f98ce0e4a04ec2a30536027439dc19f0e7502fe05f86548e9b07240ee80468e631d3439888b50ff61d3431483a906de1dbc46480b48edf1d34365879112f218a41d4836f076206b40ed81cd1a2614ac44a8ae31aa91cc631483a906de1b2c17e85c10ed2273c1d8868d0e62011c09f87a119e2117c32b47658cae19642ea835c87930d241e4889a8ebf0d8c16c474d90ea002c19d88b48e770af4023473183fa1a340ca872f80a62472396c3570b420eb40ee808a8e53056463340a7814e291a391c7e10c2d1c3e04089688b1b1b742b3447d88c612ac23e416d8612055406e831b0e961d443e889eb13821a9423e89890cd218342c685071716086c555816c8e03014c49340038006241a37dc00312010ad600182b48363000c0d8424f8006093a375c00317a51b9600187e28dc7000c41843fd80060ff236fc003135d01fe001807e8037000c00d45278006149a0dec0030379074e00181d284d7000c13546d180062bda093c003024d0dfe001837e8d9f000c37d43b980060ee2366c0030e451b1e001878c8d87000c4fc46a98006201a1fcc00307f119f600186de8cf7000c3b7464780061b922d8c0030e01162600187868acf000c375456580061ffa2b1cc911301158619084ba8a6f01f429b455f8c12141a2adc1dd024915665ec8bc1088e0fac1fa80510e0d155e04389408aab24b44494553875e0ecc1c682548a83014c463453b8392011a29cc1db028514de18b86ac8a33000c2c4451797e6240a0f4c5b303d1067633f819c892b1a5424a45158d361cb217fc69b0e61082e00182fe807b00f410545138cf61b8a285c67b0e990f662f483d88a13075c42745078cfa1c3a268c67d0e75122e041848a80f71b1403d44cf8a821b42266c541099d13262a084d088bf150422f445d8a8211721e9c54107a500262b28008898f157c00444c38ac60022260c561001112ee2b3800883b3076400441dd83ba) (ReplayFast.packedGroup 6 0x2604184820d0ac62b141ec409b819e18a44ac82ef046621fc0418545065a0ca40ec8abb0fae296c1098b6d0142026c05281f30c46166424d849903da0a3459286ab0c02133c21584c683db18a43bb82a3113e0d941d289a11ad2202c00441d98d62325411983290d360dbc0418629177e1cfc30486230bb217540ec89a11ad230e44d441d985de19d41b2829f0fc601bc3ff419f8c5226846b4857d0f9626a20c3c8bf046626742ce818705e6034c55d8c670b7d061e46d88bf133a1674119817710fe215c4a18155030e014c49386b105fa32544ac825f04b235743fc8309009201741b7808d0d36071c0fa8abb033e1f5c25c81e10e9217141ea860903b20c6c06a80c70dba19d44d086d1149a1f0a0ecc69b0e961d443b089eb0f0229d435e826504d215c45c683c507d9071e37a8218833f10c42ce823305fa09bc3f08abb1aba1fe41d187d7065a13c43a48aa9093600220c3c155133a1674119887f10ae26042b18053124e1ac417e8c9512b2097c12c8d5d0ff20c2425b832d009207d402e836f01f20c6c046874b0ea21a6c3b089eb0e2e0d0c1a08131030e099413486470fce185c35a41798d4a037451f4177917e001438040ad8292029425d403d83b2016c0568149007a05e425d416d8cd6198c1a1413d80a604f4002816d000a04f408b8a2f02ee1edc02c8155028e2a9c225819f045e122c0234177800a04f455d823304ee2ae40b6c4c5124d04f60028053123d04ee22f8654825701646ac410b824a03ce1a484ba81cb0d2415c40bb912e064c450408f8d1e1c4a03cc38d065d01061848d6e807b2da425d401983b608040a44005800a00f41c08967007a006408b84c5144223ca00cc03d000a2544231808f03f215a402080190ed607b41098a2f0e2a232c03c88ff0a62255a00cc1f90ad2118c01e8005021e288452380190f6a23fc071814711c622440fe879d0d49010601e8005011e00d400c807912ae19c4020407982261b542e0832510090106002895b03f22514047403d800a256200cca210f6a0502002c08f03ea07e413b800511d6045c6cd8a21049628bc64a87b5028e050425384c5085e031401a894310ae26046bf87d7051e227c278854706de0e340aa830909ee0234020852506361a6c269874b0ea21d844f589c106861af4241814f0c2618541e186c2800b023c0fa81f9063a08fc03c80f9021e044c3cb8005094e04f4072894310ae262c41783d70ad216a40858981040200643eb81e10426292c46d82b90a56142c25687ab0f5e1f1c395877f0afa11e427281c70b16178c4d0861507721b144208037007a36ac64a830d0196054405d401981ca023c10a88db003200140fc81f500f203e4253882f1316042c4c0820107ae215c4a1813b02261e5c1ce850b133a1ecc3d587670f8e11e44d086c5108200dc1d88dab192a0dbc0928309011a1bea072c0790226001409d813d01e607e43ac81fd0996129c07c808f03ea0394386810b87ae2c3c6b8883881e71e5c36586d5064a0ec2072c00500f2044c3cb81fd011e07d40fc8da7078e15a42d485810f9a1f244e0880f156a225c3108667192a18e44c64005870200140eb810a800b01e4089808f03f2052401a8005024a011c0728a1f02560ae43c4816d049900160478149006a01e40898797021e07e4002812b01e61f5c15c8a4a81e70014095808f0292031403c81f503f2048c12680eb0cce05dc079852b13110936047803500f2043c33980f482ef0e7469b898c8257052464081f90eb2023c01a80c500f2044c3cb810f01f209dc0fa831d047e250c42b898b02561f5c1eb81e10426292c295850b11b616943d587af0ad212b43e3877f0afa13942c585cb0c2a1464186803c800b052403c81130f2e043c072832504be00143f0826f0b820d2452d84bb02f62da2002c08f006a031403c810f03ea07e409182b9032a19cc00280f50ce205ec260852501e703cc69b898906e625fa079c0f306e6260a072c08f02261e5c0fa81f9084e1fa403e8195133a34dc4d0407994421ed4125814714421ed41258141018a07e4072898b049a08044c08079071e0c9a03cc0e513160934100898114421ed41258141018a07e403c839f133901e609282fb011e28843da824b028200d43f0826f07922c64148817700f109360728a210f6a092c0a0848509990396253824b099603940fe424b811e093402d8125064d03960478a210f6a291c64a8a2f03ea07e40a080c5006a039436582fd0b821cc4338821904be1d7c10d827f112e263427b8d1a81cb07e4072870d12f103965238c95145e07e4047803502da0a9c27b8759018a1a6c07283d70a5631320b6cb5501c6104a072c4f7011e07d40fc89890b5a05b2047c1f906ea106410d822b0d8209440a38141018a0394047826104962d544c58da7112e07f433b8a770fa5092e360837504a2051c0728261011e050406284a7083208ac10d81f91b3613c4262842f154e325433c83dd133a36041b78b9b0c1a16b444f881b103e13dc4d8877f049509864e28958811f03941ba86c104a205040a384190456023c00281f905fa0ec41308125070a16942e080c507ba25646c08c95113e262c2178569078e0c2455987ad0dde083440788db18fe0d944d040e586ea1b041288141018a051c20c821b03f203940fe82d104fe256203cc079085a))) (q (q (ReplayFast.packedGroup 6 0x13d446d822700d611ec347852b0c3a1e72073c8d901aa234443180131146236c1a8886301ce0ccc46140e78f22234c34682270922232a06ac67311b501fe31788dc80bb017446d40138026236c03f85690b82236468785a500a6183446380d503b6065433988d100d619c446e85e50d1e24340a282c90e6d035646c860d0cf2232c2238595098a19c446e85e50d1e2d9c4f7407f91b619c446d807f0026237402988c701aa039633988d081ab13d406088d90d96232c0358d890966234c231852b06e211ea060c00d1195004e00988ca8137118c254852b0c39004e46d867311a2166c03f806111ba13d400688d900a6231c36580050d1a36246808cf911a60e4c29586090c5a004a03fc8db03fa1a3403dc1950a81018633888da80bb1b2c2a0401f9822202440a880f0e861f2400f4057840214e2026cb031929009645f81770136067c380805d004a21fc026898100fe21142b48981045e086c4ac827700ae018407d807a80af086c42b894304de1d341d8836f064a04941c2808d06923254060889f01a2035402b898a81ab0c242d4868f0ad2055421487db0fa61d4c3b3870316060d0c53a846908d607fc201814f04d60fdc37240c186c60bc446d84bb0bde083421887f31315025e137874d076101fe4c0822b045e086c3f08675134215a44c0895901f6236c030889f097a1c441d5836f024a0e1403783d1192901864ac84b904ee055406880d509fa06d45718c7f131614944048815102612943e886f30f8203e4413813107c61542026c8bf02ee026c0cf870100ba00944c0821b108a01344ce40578862128a026cce718210096117821b10fe00944d0804d133a015c3a680611a66227c1b188db040a03640204061875603043dc4057809e2672026c025134221fc06c868f009a09bc25a84f500fe00944d0804d04de13d443f84b501b208bc0c98b49011e262c40a880f03ea0a3c39286ef00ae227c25e8689075632541b18ca311b5015e27a84b501b211bc0b481b501e2018402b84f0809b00944d0887f01b211bc117804d096a13d404b83b1035a12f40c98b490e16023c44f80f11316205440787bd03ea0a3c39286ef0d0e018421f82530ec9025e27a868f00ff0dbc192827703262b5c38587711315013634780d90fc21d341d88125070a0d2464a8959061215a425b85a9078e0134069850300f7039446d404d92b20f1c2d48309012e342c6114025845e21fc073807b009a236c08f802500fd047e06c807b0336325402688db1082227c27b820d01fb2c0c3a889c1155a256204ec569078e034a012c07b03363254420889f10ae250c1b78125011a00944ac404d86ca27c42fd82e7024a0274054804c81cf21fc117899d01ce32541c2804f00fd039e43f80d9023d01fe03e807f0a760ec202ec701033e026c0bb887f117e01744c0856306520e1464a80e701fa047e4ce804111b60d9402787e281fb0e1464a830900f625642b485a9078e034c46d87ad05ce0d942fd81f50139039e1c28c95061226844ac84b70ad216a41e387ad03ea096407384e7012d03ee2d4813281cf25642d282b90ad20f1c06988db16fe268404b84f50a061f84072c363113d034e10687ac812f1a544ac85a510ae250c2b483c70c62308c3d6846508ce17842f6800280bb0174422407f83ba01f41d8402581a20c242b4820d0b520c6c012878d0e95017645f8701033e026c0bb887f10ae017446d832906de0e34092838b070a023464a811f012e077406087b906c6227c06984c301a212ec29284a70862262c29f895908160f5c03f835d01f603f407282590b4a06742b385a510ae250c15c8569080619545c88b0281cb0a4c05f85f71339034e0728aa881831a3c1c28c950d3a09bc4ce8bb9103626f46b486a0812f236c34e809709fa227c1b182d903a201bc267818501ce1c4406982130181025e64a83090d1e025c46d411f870a3254184868f11b604941b784e7023e025e51b88090ec227ac1a08b9d04c6025c4c5411f89ce1a3c1c28c95024a0dbc0aa831f086629e451b880913d62ee435a899d0c1209bc1a48b3c812f2aec52e407f81aa034434a830902aa0f5c24987b30f5e277c3a986f30e56207418d81f504b2095c2d28049033a0fcc1f88131012e10440d78bc700fd0356258877c818f195c32c85d503bd0176237815510fe215c4a185690bde017438a8c9506121a5408f87c50f9e1f243b082f90ea6203c67686a701a2035406384d70da61bfc38e843704ce063a08fc45312b1017602e832906de04a202ec20d03da12242f782830d3a055469b899d0fc201741c68125070a0e8c1a4836b12b20bc42d484c304ea1afc29f405d864e0ec408f81dd000e004410c805d04ad07b61378d37133907661d883ad020e0daa0cfc7010592026c45f82fd05de267415088da81430cc4261409b8e02061c31488bf02ee026c4ac819f0c0619d4050419f917e05dc0c380a10136236c43f820d0ff21ac464a8125011a0dbc2d985e902aa0c240cf81ed03b21d2a0f6c3090636013c0688bad0fc5076634d876113d60d041a1851505fe1ad435b826304d2052c304852509b614342ed8338833f325418481550c52215c4a189a1033e29ec426856d10120354063876113d61b7428a82ff0acd02860bb88bf030e026c46d86b101423252067c7510e9e27044d98cbc8143) (ReplayFast.packedGroup 6 0x1447a8169011e0b840ca408f802e0d6464a8367133e0d8c009887d000a23d4183816912ae023c17081fc811f1a540aa868d0bde16942cd820d078e15a422b80d308e611d4663401790fa07341cc82d1011e005c6968c510d02311c57081a305d20662047c1cd03fa0654628868115c2335c0d140178d1e0b44047887d000a23d418381cd02d213d41708c95002e064c3518989102a13143a98d6b018a021c0a6879701160eaa00bc2790732004c50580150872005c04580e902561a2c0a642e189ea1a3c1838155127e214c1bc86390326202440787550ec227ac377834304a60bfc175810917de079c1708aad12ad0b860668b6a834707341cc827918a2311c64a82ef0f2e282c0d181ab1892031416c8ca3032d0b660fe80090982108c23042d18ce60722047c007011e3144168887d188e073407182ef18f61e5a168c08f0b0e33ba047c3991a5a06540c98989023621f40478cef074e2dc208dc1cd01c613140888142811f13d45a4880f0dde20244f581931312036425a8c13011e33bc0fa859316e2046c13b836f0afd0a164928285133a0b44377880f18fe065a0cfc19f0aee2842007c5ef001d0a164ce80dd03fa065434685a5050a001416c87a70f4635dc3a989b30636255c3358b92850b267447a819503fa1a342d281db01ba0b842b4853d12ae0f1c1738989041e0dcc25583d70f461494395828500110b9e0ca81fd0d1a343c47a83070b4a076c46f84a3022a1eb43cb81f5041a0ecc1d8801306ae0e5c65f82c10b2e005a170c59b0a790b664ce80dd05a207f434689570b3e083c221898885a32ad44ab42b385de31fc30c419f8dde203c3ce81ff0422055434a830914220be42f085ed033d0ac64ce85ef032d07166748d06810f021c0e2879881e303c446b42af83fe084450742998532004a0a3c69717f502f60a380bd02910aae3da83b0855317fc1b286c505ee0afc5bf42a78cde1232150c12507590a4622d84c081a70c2406942338c760aac31941c98e6225fa0e1c05301dd04061b78379075a0d5c64a40ff92b607244cf84470912319c170852b095e04040e188f908de118c2d983c718aa139c27b88a101fe26c43e389bd041e031414882a1039a31d411942a181b22202148c363106108ce0e684af1b6e0504024805907ea1fbc3bc89eb1a5232540458359069d03fe27b88a1095e1eac3bd86bb01fe0fd407c81cd175e196a0e4c95b046614ac2448c670202070c47c86cb05fa1e0c2e1867307260c1c4c184c90c121ed41d983b106de0a4440d86bd0d3632540e4827900262284106817885230f1c231810111f20c1c25784890386216c4d8820f156a11ec0d485d101be2284279852704f22cdc38142338b3617041ce899e838f0e641484101800a040400581968203071c4508005110203440808673130618ac4ad41c78732071c119858705230654696839d12b508ce0b4851d038e2d6c41b800511020c2433f86730d3608342b4898308c6036452f8726838f0014244859b04660a441b182a10b2635740e342a187421fe2148c00511020e642c38195009e34b2147c27f1a090a3632b8cf108be2aa404180a5047b292c11e427f801621f413ac00d10dd09ae0fe881684a70c3c1bc8a7484a333742a585b0849f0b9c009424d89ea1a7a125c5e50a4508be17b801284570d5c0094225810207142d7421f8d1e12cc27a82030d9108161d783b3169a069c15b804683f3179434a8399047e15a42d381f90e32202440887d113d61e2c30686790d6a2f642ae837d00f503560ca80d483f3169c28f41f38c1a01ea0e5c1cb113d07b61b2801283970e0c0e585b31121072e2f289a9101e1f240e580130ce622541ec889083970e6417782830bca26a4408878b101e1f2440489eb0ec21a541848155111a20a411f82ff17b201ec304860d0c1604042cd8887023a0de426883350686136c42f8673025622543cd80af02ae1c7438f84030cfa0f341a541c986ae0d94488406b8e561dfc03541b589b2135c2a441af8a5231920d4c4e908f5068623d819f88ce119436f419d85660aba035c06b0ba61be4399419b8ad2157441387d50b15065e338899e830f061c47b418f8d360d0c16e878682ef351c22f414f846e1cfa0a2c2d714f904c65f0887e825b2a5443f4129804a23da08fc20d0b0903c63f8857281cf19a4127407b8c6a01ec31940e586221b9a06ac1070765030613783af075a072405a40998b8e1dba03fc1970c6a18cc154807b8132074a035c58b0b1e0ac41124061843e14b44dc8d0680bb06a41e940138026048c46d806111b2017400588a280c3232c03088dd00d6236c00680e480d7236c035867111b901ae465806b11b615040ca807b0d1a017445185e50b36004c33988d101b22e7c504862b0cca1f146c288d280f701ac00985e500ba228c03d88db02b2234c09688d108c6232c3948013173e187a035c8d900ba01ac451407b866a230a035c8db0026048c005405d8676004e46d801300f60354468801300fe017406088d88027236c33880d511a2218c00988a311ba039c2da85e500d6318465440e781aa234446e886311b6039c07888c303fa13d426288d308c6129c035847b0f3a05540d040f191b6218c07384c511a6237406a88d103fa13d425388d90026228c0788463119601ac56981ca81e3035446888d308c6)) (q (ReplayFast.packedGroup 6 0x1e9c3d484590ea600ec581819900162002063c8471266066444b40bb844e17042d2806b096e0084314805301de0f1c19d80d9115620b405d822f00be0e044418199192902ee06c8569078e08342f787ad0cda2e7a041c08b03ba20f2035c00f10de002c57f405f8c52014c077822f033e0352013c62900a603bc365822f06ea0432010c021001e19c400588c08043003c19d8d08801f003c2e08021063a18a402980ef0d961e0c17e87410392362425381fd004e017c155806b0ce203fc1d0406b8f6a0bf411e80c700b6117c20081df19e1017e00786cb0f0607f417e85c100420c7402f83b1027e106c3d0828c80bf003c365878303fa0bf42e08021063a0b04162828d04e1009e27a868f0d3a064c3518951101e1bbc55a80bb188e067c10686c8801f18a41d28021004e04ec338800f192a04bc035862900be08bc1d981cd010504be0078c950ce204ec01380210c5201ac02f819f01070de41d48639101e1bbc19988af156a220a035c3331181017e10686290d2a0de41d4833309ea22bc017c4b30d91003e338813b004e008431486fd019219cc00781c880570e9c3ee83010115003e1068333115e230444184b3001d009e31481c303fa008418e81db0d1a089c03587e9076619cc0138349169a002425d86fd06b6137c4d6852103be2d4a013c62903fa1a3403587e906de076c1d9810f044e09dc2d28021063a022c0238817057a020c09084890ce20e8424e81a508b6325434a8083061e205c3398629075215a419988af078e009c0a480c50f5a034c0fa819f01ea00bc0bf4027915e017c09a8027005604bc0bfc29d05ce0b845e8412f88f20bcc2f787c9139605fa041c00700be02f2010c629004224dc0fe813b03b61e0c34685a5044e01ac3f483b306de0ea4097802103fa24dc09d81db0f061a3403587e9021e089c0418349001212ec27384df0a7e1e4464d88e7114a0e5c34785690fee0322097c1250116239c4528c95072215a410383c710721eb43e287c901ba238c4078d6d193611d450a410f81021a62035c1db016a19341128008804318a40e18021044e1b2c120868d0ce2131467c8155072618240358005100a0dbc1c28c95021e1b2c0108241044e1a34262806b100a0e1464a80050ce218a445b81a10741043e34d852b1b62064c35e8b6310b6251c105881a80d7333464d4021824618a4097810f192a04ec365823b0f3e239c452869b0ad216a43c184a7099613140e488ef078e118c29583d7073e0aec1b982a700421ebc189806a84771b2c00285550ce61e4412088af116e2fe43d888c1073e08340f6413b8c52070a087c629038604bc36580c902760d6c08788e711f205e62b480fa821f0014087413b8aaa32b43ee412f8ce218a402980ef0d9609040bc8837019208fc1da810f870a1b2c0648715148e08ec089810f016a0aac04182c3025e0ffc19c813a876b239c10f88f8874f0ebc49187dc82f318a40bc83a58d96070a0bcc179074718a40e182418ce61cc20bcc62902f209040d08671074106860bc84b30612055427a869503420e8c3c888330d8d0e8e42386c684830f5c2598155048105e6184862911ce014c103879101de25442aa8db106ce05e444843a1931a13144af421d8ad216ac2ae83d70852162c10e85cb07710e7e41c87cd0f021f143d483c707ae12442558463057607f41f58543007108f611e825e873303740cc40c7818e0ec21c7c00b00490aa600b88bc83432f743ce8bf4811f19fc04740d7978a161455885810bce0ff42b681a0812b0f3c06b8ab08027025400942838552004a080c101002504ae095801283b30a0c0ec403d850600f215fc2bf002502fe05f80128703186400943758e5a004a1b8c6cf00250dae3af801286cb0a0c2ab40c98192004a0b1c1630025046608c801286c715ec009435f8aa6004a12dc25b00250d76324801286af0fbc009434d869a004a1a8c7a500250d3e2d0801286971d14009433985061afa197cb6d00250cb61da8012802b0054009432b93e2004a140c28100250ca6456801284ab0954009432796fe004a192c88f002506260c4801286232c24009430d9532004a181ca7100250bee1418a1680df01bc009406d80da004a172c2e500250a5e14b801285ef0a0c302407180e2004a139c27300250bbe177801280ef0a0c03b42f585060c0a14ec29d00250a7e14f801284330a0c10c429b8536004a151c2a300250bce141836a85cf17d400942e18bfa004a168c5fb00250a4e149801285670d7c0094215842a004a109c213002509e6179801283470bd4009419f86c6004a0cdc017117a087c4ab4197885e130200bc017133902561b18438802f005c0e1408f87ae12a423184f5078e16a423d879d0f461bbc3d487d10e5626cc40782bb012a0fac5048691082a066a00bc39905a2023c43e8017050a2272047c197192a0b440478957096e03641e38671133e140c24187a30dde26cc4078335056623d400984790d61065e168808f12ae12dc06c893f10a60f1c0cb81998d2a140c24187a70dde1d4c407819f1605023e16880d9113a023c0ca8cef04f232544ab82d10dda1d7c0098569078e16a4069408f85a203640478c9519de199c4ab899f09ea18e440786ef1559023e5ad8cee802f21f400288f5002e0d6464a808f06f22122047c01706b232541b3899f10fa) (ReplayFast.packedGroup 6 0xec02980731252029c0ca80c9192a0c2434d81fd0d1a16940ed894710b60554005800505de166c47c830d07660ec4080895b0ad2183416c851d078e14940d580dd0d7a011c3d6882310360a9410881ff0ece1f1c18a8253141217345074073814e07f403981950d1a032464a81a1032a032464a83090bca26a4404876102aa27ac17f8bd910221e2c40787c90dde07f434681db007601fc013836b033e0c34056c20504d501fe2d285e500a6037428181070f26081c382882d03e501ce01d80a70bca014c41d8c111012203c40887c90f1601cc470807f1152081c55b888480ff27ac2f2868f02aa00ec029810b027a15a42d3860d178e2e2c23188e30a6601fa039c05318220ccc454880f0f921bbc2f2868f0076245c11c81f500e6009c06e85030f2501ce0fe803b0f92014c48b8a090b36002c0e780ad01c603a43db811d045a0cbc03940ad8f92245c5048371123e12ac6b340a7815a00ec106868f047207f402980a7122d072e0e78026814f17a41068c11101e1f243848d370d1e08e40ca868d0b4a166c3828107107e066400f8027192a0d640538714815b00ec10681fd00a624a40ed81950d1a072c2cd895b11820f1c1ec87cd13820ccc64d8409088602b44c641cb80a624a40fe81950d1a076c01d820d02aa002c3068afb0f8a1f3c3e889eb0ea62b1c1ea895b0b3e1244002898d11f212741838525066e1e5c1d8836f06361af4062869b0f320e1c64a41c380b602f42bc417f8016064c4c440fb92b60e744c6403b8076233a060c2ef010b07b41d9403b80161a3c04284cb098a33e40fe894f12fe369c33084470a560e7402285b313de182401d88b50b360e4a01dc053010a132c48e81fd0016253c4bf84c5008a24bc421820700161a3c608806b018200ec64a408580a61db4339817f010a0654346808f116a166c4a781f90ad2325407d812e82ff02140ca868d0b4a076c047868f001608fc339817f008a081c19988ed08861c3c204806b052a19ac18d80c5029202940d2c4bb15ea00220bfc23f0d1a002c2cf408f8016246a042c673010a002c029897f123a1a340478c9502fe22d40d0c1f90b3505fe042808f192a002c4bf868f008a081c044806b0666031401d817111d9023e029891d0d1a002c4bf80c90bd629ec40787c902fe002c4bf8afb0b35021634e800b191219cc0478c950342014c67f800511da0c1c11f884300161a3c0228c111012205440788110fa227ac3a987c90f1606942cd894f088e16cc1258633059218241c9840518ce08c43da8799018a35ac115808500b61b8a0d2c60d0b4e15a45e38afb0c1e14bc03d41a18d3a002c644867300a633fc0478c9502ff22d4497884300160114608894f0183111c2da820702aa20244078811102627ac3e4878b0f822f1465480c104960f1411582c9059a2c041b783ab035a07340bf854c811f014c3398cff0d3a002c644808f03f2014c3398cff129e111c34e800b1912023c00288ed06121a3c2cd8045182216cc64b8a4f1786205416485250a5618243a98979072604743718b3500b20efa047c673116a014c3398cff0d1e17942da8207052a0ccc581806b11da03140b8808e833328f4457417f89fa009a075c0eb004d05660cf8026827f10d41484015802a009a09dc7b5017904361788026821704f42448c670c3d00a601484c2815b118c25586b908f6031427380ac81830b4c2f580c0820f140c06e84448187041c01340c18b72148a013c027113d020e13780830181009e1c1800b113a030c400868f004e225411c88908187030c005889d039622240858195112204bc09d859b0ce61a34338889503fa2284086885e8277002c44e81cb1112042c09788910ad219c407d88a0825f0bbc1c0410b8706002c44e8891001a19cc44a40c380a6222a047c00b00770eec32e86951a26023c31c88090f5200ec36380bb83262542047ccfb1a260eec32e866b0d2a25fc421894f12f2011460884470a5620244088ad5190e1d844f5878b05b613e427582ff0a2d01ae2f287190f9625ca02fc0c30311009e339889e804309bc218843308b613043a6849d04ee170a007c1570e3616c2005c00f0c52014c07786cb00421a74035868f0176002c33981c9011e05643c1868d10c2089c13b8569093a0cdc1038333016a20e443287c9101e009c2f787f71422139c42f86fd020e042c0ec402780d602ec007862900a603bc00586cb0ce6072404781590d1a089c3c18861040e20e43e78753004e017c58e408f8176003c314805301de19cc0e4886b104a0084347806b051e1b1c430400b801e02ec435806b004218a402980ef0d9621dc00583a308de1324346808f044d002e05d800f1a0a02ec007800b10c221dc03584ab08c6003c05d886b104a01ac010862900a603bc1e385b7040e04bc117805f0702217c1cc8c94825f01ac1e38021001e02ec412868f0c52014c07786cb0bde24ec663811f10be13fc27787c50f9e1f3437e87531382325458182b511c5002e007800a8177008405d806b0d1e18a402980ef0ce6072406c84f5092d02ee314805301de0904010806b017604362f783c701b2083406388730cda19a44da8d6a818f08342f787a70f461d4c4d981e31ad502ee03583c70c52014c07786cb01761a340ac84b700421a74007822f004e017c0aa838101b23254063820f0f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x33e2878026814b056c204406986820d0c136815300d10286005808384de1c0203bc45b032d005e00b80ad02e5013606787510e9e27044d9807f0b05012e2de8650802f02940ed801706ce020a00bc04d085e012c21a80a5001619d41938027131625644c0820d01ba083c3d38077002d020e052804b086a075435683b3016a192c050407781060292026c1d5009610d405281db001619d419383ff027e12ec26083490662138c05a8077004e262c4ac8981041a037410787a707661d4c1ad804c80ef0d9c0c1875d00ed02b60058131067602b2025c00b00961c0204ec1bb085e1e62025c1d50016012c2d28cc1013a0bf432c8959064229e42d4890a813b002c02588bf012b16dc4ac404b812a027402580268177186c36b40a783b60eca04ec1d505c60d9c66f404b83aa025433a800b13020374053804b004a22fc47b82fd12160c1c4ac84b702e6076c1d9809d03d9012e2f986750016260406e815510ae250c2e482070106325434d830916061d2c3a8874f0ec227044d980bb0cd215a42b6891304c60d041a2837b06fa054c0a880d5090214040b787870d86012c37040d5879a0f3c35440bb91c611c42c040a7814e3254041c35b0105029e33a800b130202ec053820701a3009409640a78612037400580a6817719d40ed81d5017607b411783b281770c24005898101ba0834053c07312b102560ea800b198229e418b8537170e0c9c1ad8027192a0834184809503b615844ac84a70402260406e8072812b002c0ea83170a6e0d6c64a8309064e08345c38027081e215c4a1817301a20c6c3a587510e9e1d844e089b3014e19d44c080bb012a063c1bc88f70676009205dc00b096e2562056c38f1529029e2b585e30af9024e04981bc814b002c38040a3917e026e00582a8810f02d43f4407f8cd215d423f4073878e0c6c3d687510cd22704495403b99ba1c8a017c4f5005d005e68b8c94802700ec009801700a62fac0058671133e1a3c429893f05521b1c4ab40178016004c01d8053124a0a140138671133e073400b8d7700e61a3403f808701360ecc1d88359169a167c221409b80a6002c4928285004e19c44cf80730d1a16940e681a3014602ac158819b029212ec06284e70889021e029800b0026249403f803b050a009c0e68017010e026c17a82b7154e1a1204dc03b0026002c0298925050a009c00b836b0d0901fe029800b0026249401d8285004e19c44cf81cd002e05fc03f809b0192067c1b580ac813700ec0098053001624941428027039a01fc043801706ca014c0058013124a00ec1428027039a19c44cf807302fe069403f82d908c20ffc29f408780a6002c49282a9076204944a4407f8076004c029800b124a0a140138671133e05fc4c48073039a02040d280a50156255c0a483b3078e03140cf80c7041d01ce262817f03f901a61fc873c802719c401d805302aa01cc03f868f0bca0934404880f10221f444f587c90f16004c2b485a70c1a2bec296855d178e2e2c53286350a5e067422681d2802701cc03f85e500761a3c12688130f82203c3e486ef101227ac00684f502aa11bc00980690b4a1c1418c883f12a2344c10481fb0a560f8402186d904a101a601d807300fe1a3c00685e5049a2024009809b12a1004e034807300fe179401d868f049a20543a9880913d600340aa800b09121314043813d0b361a3464482ef11ce04ac1838013004e037418d86e303ea016c12c8231045a1ed4023876b166a14940d58a4f065208ac64a40138b360bbc095801302360dbc3b586b50c120472043c07300fe00ec00684f5098a179445785b5040e111416a819880d301cc03f85e500761a3c126880f0f9200341068709014e021c05d805300d222a205dc83f033222bc6cd801f1929021e01d807300fe029c006819304c21794347824d101e1f241068709102a1d4c40489eb09ea0554005813d0b361a34644883f11ce0c1c6b580c501be033423b814d010e15b402386d9054a08c41bf840505ae11343048636814f003405d407f80e600ec03f80a71182181c4ad40a7814e08342f4859b12b612cc22383c70b660f640f787cd0c121e041f583d50725029e10685e90c1a07bc4ad407f80a624a44a3885b00e600ec0aa807f014e15a42d3860d02020354687895b01f612cc22383c70ade237c2ee85df0bce03d4024805907ea1fbc3bc877b03c227ac4d887c7035e1744083c4e50dbd03d6177800502aa11bc07a821504ae086c2068ce105361f4c28e89b1156903d617780050fde084c181840d04520a6c3da8799033e03d2080c4c501f50356029892905de04ac00288f90d1a071c4c680d504be08f410d834b192a0de40e240d584ee128c46f8139026a04543f78799042608a419640a780a624a400288f905de166c095895b01fe12cc22383c70b66263426280a70092016c1fa87790ef627ac4d88ab5004e046c1ab87ef192a157c08e40a785de04ac12d825f046204ec3f7407f9182362c039803b10b6251c460895b04161dec2da83c70966111c1f583d510361fac3de80531252055403f81b901f501fe22383f500a2014c091805f192a15645ec8bc10a5606c2039c03b00a6002c0fe80a700e624a40ed81950d1a032464a807f1182167c08080270a3a03541d7810f04a904064ad820701ba2c0c3a889c1041e26342218d8a80ff) (ReplayFast.packedGroup 6 0x5540bb816f0b0615ac2b6807f019a037c36e871d0152202416786a709de1622054c76101520d0c0c88b5880ff08341e385ef0b06047c2ce80a11942031c03f84e7041e129c4c584c102861e6424d810a81a70f1c10681550ad2025c2d4845708ea034a076c0a101860bf41d9812d018a05ec0748d6b0ea21d3c0bf89c1136611e4107859d045a262c312842f00ee158453c402f82360794347809b02520c1c02988fb0552028c17e8025041a055451c812d1012205440781bb0ec227ac3a987c91ad600bc4c0817f08f216740ab8c9503721fec1c4808b00b603b417d415786f2094c17f85070a2a0d0c17582690c2e02cc0ab87210fc900be347802f12b1046e04d805311f60aa405182fd004a1b140d8811b025907a60ac82ef023507964d0800b133d078e45a800511d9077e05984dc81db001c076880283bb35d44374039841a13dc0d4866d00710766009812883ab0a240b5834483a729a411e40e981d20da20e8c7070eea1bac11941cf80e21f5a01cc4b30071060e47b800b11e900a60e4810f0052060a0e1c1dd0402070a0e6c31f0ac1071e0df828502e5070608680c3040203ac0be84bb0032108401641bd82e221920d3c20d10e1066e04a854f02fd061e02980ef81de249a043c70f070a021a01ec2010079044e2aa808702d2044c523417182b205c2019c10d040203ac019416586be156c0b240d58376043c0a0802701aa2a720b8c35f038206f412a82a082cb0eb41d782e50e9901d649e802680630a7c14d803100e902b622080ac824326742d989588233004c4d0406580ca043a019c17d0066043a01ec7e902d2022c1a4803c810710cc53c4009810618fc32085d502ca04642158017001604b432980a70fd229e40e389590012142417b82968013002c42b8943002e268416281db0c7e18f40458047035600242538201192a26041e383988107020c13b800b02ca04b400b842b0242177427389a114f2256421981c7130203743478a11101e1bbc23e898b085e2c8a090c08305ce139c00b800b012f26844ac8a150f9611e201ac00700b2095c01a8149028210bc09040838016020c04b40e380b602f204bc09705ce04642ce8165002e002c0b8864b080e0d241fd811d0e020ecc1d8808b030e0794096821902d21ff40718b39008d061e6ae8231008e069c66b812c82e31674005865705fa1c0204bc119002e10ac17b82790b3a0594005818704b208c4116870104de0dd43a680970cae0e5c1d9833d07f6069c0ac812d02e2050c24f89a11286215c1ee8959192a262c1e384ab0731061e0b2811900160a4c09680a70e0105c62508c6682cb046411f800b0049056e137855503b6005c092838d0692002426f853f02e205ec59f820103b609bc092838d070a0d240ad8165001214fc55c8a9b10da09dc11b83be8233002c380800b117e046419981db0142002c00b89a10bba139c47b8187024a1a3c1a4819b00122564253820106c226020cdc017030e0e141c680a10aaa137c16f81970a7e05c40b4817a830f005c00589a109ce1fa411783010d1e1fd42044119801604c2025c2ed009502b62f884fb00ce0f1420f402b8cea00aa054c3790d361d844f5825305ba1af41348265010b1b643ef402b805602b408c83ff00161b1400b8629130222fc0c382fd060e01340cd81cd08be06a40548084809b0c1c17e80170016260425983c70d8a0b440d481b1009a046c2b1404d85a208342ee804d060e0c6a0d4c20d01ba28fc5594119815a00ac04a800b002e1b140d481cd130212cc103833b156a0f1c08c887e839b06c406a86ac8353073400586c5130206a42b141cd85a208342ee80170d8a002c4c0833b186621fc19984f711ee06c42aa411b83760eca015c62902fe1b1401585f3002e10042dd811b0b4a242c0058981117e0cec1e381cd0966081c43f81cf155a04663d189b30666160447b81190aa9073e362800b035303740d885551af5066e2ce8aa2815b18a40bf402b8c5205fc0058981001629e4362800b0bf200ac0cd82b3045e109432c859d019204c2015c0170d8a17e40d48ab50f4e1d4c06e820d16061b143148c9506b600ac0568172835306c40d486ac839b139c27b81b10d5905f6075810d090d03be07786730e5d017602e84a281df05f448b80ef0ce212dc06c89290d1e07a20bec01310d105a60b482f280eb05a403a416582d20592013c17d004d060e0c180268303060401341c985c6009a0e3c455004d07060e0802680df01bc013407180e2009a074c0e9004d05ee0bd8026837b074401341bb839a009a0dcc359004d06c61b3802681c7038c01341a98a36009a0afc15f004d05760ae8026834b197c10e41a3841a0aba0d0c401057d067e1778362833b11940d4419b88020a0a081c68302050666115834e832f002c6c6418d83921cba0c2c2ad167505fe4ac800b12ad05de42b800b10a505ce43f800b10f905be4a1800b127d0466334866b03da0d9c1068a0d004d02063da84bf02ea1e62036c081023201b410a82a2827f09e42ce812a827b108c22e4109831a042209dcc410d41029e17e826f014d003e28a800f068504e610b82990bae0a8a09ac2030ada099c18981fb03d6090c143411b82ee193a08ac27306a5043e0c28026821716f4160843c820308fc09840f5847e2f8204accfb0016025206ac511004d)) (q (ReplayFast.packedGroup 6 0x11e38280c703b900e600c802d0d1e083400d8d5f0bd2004c01c80470b66111c5e1804f0c1221943138860808f013c4374039803617a41068a7b101e1f24384831d0072077441285b3010900b600c86730036014c0778019005208342f48059005a065402389831182256c47c80050dda07c45cf80d9096e19b40394059841a006402980ef00360c1c0168a61008e260c46083d90f8a1f3c3e8875300c6166c02c80dd0635018e063833503e1016602980ef018600640ca820d02aa006c13b8ac912c6263424e8525066e1e5c3dd83b306de06e411a806280af004c0f8402d805a011c00d844701ee014c0778019005208342f489471306230407f83c707b207bc25987cd0f921844305878113821f043f683eb033a051403340478ce20062016ca61003100a62d98a608033215c4a180790036006400f8c9505a60c1411f86290242014c0778c191af604c43048d9b013100660438079117e04a4012801b00522564314812110ae250c02980ef0bd204b41068179060e076c100829514f635ac404880f018a1d844f587c90032015c0a6858500b20f041e283cb02fa121c0168433063e325453c808b01121e64023893d02c20d5413e87d681130ba4118827b0b460b1a043c0790252006c4ac86290242215c4a180858036111c34785e9041a04cc1838a7b052a325c334856b0ada20244078d6b05960b5c4f587c906fe16141e283cb0ae219ec36c84eb03bd01e66bc802880c7006c2f4860d1a1a27b435e4029803625644c080290d1e010610682388053256400d8981008224c43e787530406268402980ef067607c401480dd034e2c0c6bd898b1b363252014c9590036181c02980ef03b601f40d8833311ee20341d783b3024a02ac04f802880832684020805301de01f40128129117e26044ac801b041a0f6418387c50f9e1d843a9812d03b603c464a869b06f20c6c1a180c501ba052c0d881c9030101064c089590966006c223812900820f1c31481211286014c07785e9007208341ec830710fe07bc3e687c9035206ec30486110c161e044e087c10fda0fac1fa819d028a0f540248063099a1224033c3db0e0e1dcc2978be50cf5018e45f814901d208b42cc4041808225644c0801b0bd228243e287d10c1a26ec47b823f1592262c683821b153604c2020c9a1003626042f4895914121f143e88d070252088401288bf00a603bc3e487ed193e01f44f587610cf215a4306885712860c1c09680f1192a1a6c020837911c60d0c07280dd01be1af423281910db500f64d586f68073013c00d402f8a0a0f146a586a6805b0c3c1bc82530a0e173c0c7402383621b142aa401b803602a404d401b805e08fc098805311f6267400d8023005e00b434e8d7b04de1554089838502d100b62f7820d09fa00b404a8ae8805b00b463f88150ea60ccc0c1803913020cec43f880f0f921d0c40484fd0d1e17bc106815502ee05bc6b580c501b6032c01e80558eae262a01ec9eb0a562f6c66e803d048e07ec6048084807b27ac143828b0b9e019c0b5878508d2137201cc4fd0bde083406e8c3312b100b611f899d0d1e17bc0bb816f00a623ec3fa802d09fa140c64a898106760ccc43f818303b60804043402f804a04b401c801b00461a3c0948307005e260402988fb133a028c17e869d007a1a3c01789810bde08340aa817702de31fc27e8809102a203c408881313d61d4c3e487c11ad6031406d80cb02fe02b401d80550276160c1f283e9190e010c0da85510a5606b40db898b08da159c25f82a50f3100ee4f5856b0ada149c37886dd007606ba01cc01b004604a4051899d00a623ec068868f060e00bc4c082fd0d3a00e401ec26f007a029a01cc69d09fa025a017c5ef01ba28444e18d6a80470794338802311660792016c20d176200b468b87ce805b032c06d83090d3608345d887c50f9e1d840fb874303aa1b7403182650df60df42b3402383ca19c44ce80170036014c47d802b0072256200dc0a1011e0284017802d047e014c47d899d1302006c13781c10261006e11f8131147220543a983330306203c3e484ed101227ac3d48981133a1a3c2f7815502ee05bc02988fb024606ec075817f012a19146548669078a006c0fd866b079635ac07080af0162008c05281430fae045c3e18643029d008e25384bf13fa262a00dc5ef1472203c3e48ca90376048c40a87390e8620244f58761041a05542aa81b9192a0c240448bc1026a145401180e1016605b41b783b1059202d4145807900360dda069c3330305031e0ca81fd0d190286050802d01530cec0098172814300bc34785ef005a05dc02988fb133a0ccc0c180a1018609bc44981b9192a05fc04a83c719521f143e787c90ea6203c67682cf0d4e033406f847509de149c47140a1843e2562017c02f0ce20792017c02f0306014c47d81e5036200b411f899d0d8a1554098407f831a2602017c1e50ce200b418e8d7a805b014c47d809b0552009401780a1018601fc4c0810d025a080407581cd090e00b40a4407f80a623ec01780c30552028408d81e50d1e17bc04d8129060e028c17e802502ee05bc09683b3076206e41b78c9501da05fc069807f0f8a1f3c3e487610ea6203c53a82dd1ad60b3c3538269019a037c27786de80ff014c47d80c302fe0f1c05082fd076606e464a83b106de1a3c2f78307041a) (ReplayFast.packedGroup 6 0x12c54f8396806b0de418381550bca304424a8809102a1d844f5875304a614540a38016806732541bc80dd060e1a7442b894300a603bc00c826f180e35a44268809092a07fc108876113d6054412981850a0d00ae00c80150a06037402980ef0d1e076c0cc802b0e32203c37787c90f26256200ac019006204a418388bf0d1e1a740aa805301de076c0ac81e90652029c015836f1ad2005464a84951352293c404880f09b606443b089eb04a614540a389591ace08e425581ff0a6900560ed88bf02b20ca40128015070e022c074809d00de01d420e40318032014c07781db040e35ec0c48c95006205c406e8503037e2c0c3a8874f138226cc0cd403180a603bc103868f005608e44ac402d821e0604038815d02be058c3eb402185de0eca00dc19502c9003e0c380190042076c00781590065003e010801303b6080400780191af200b4015899d045e073400d800f004235e40ed802d01a500be2f6802e805b1a3c00c81550026215c4a182071a6e1794608806b1012203c335856d1af61d844f5803d0312036c0658c9508121b745ec82ff011a159a015c19504b90086007823f0ce604c200bcb0302a2068a007ca550042004c380800f0c52008400981210032076c00b8155005235a44a18857025225644d083070d1e3044404880f0ec227ac3e4802b192a0de41298bd9092a051c0a8815303462134017857d01b6149a015c01903b600a400989a10d1e0014115832906de0e1c0458b8b03860d74040402980fa0302010c01f0ce604b200fc6730049003e00780a280371fa4092815b01e5005e00c8159002d003e04d800f0e01005e0e58032801f00641548279001e026c137801b0402076c00280c9076207340b78177025205fc00f8017010600a200fc26f003207a40648c95061e09e40ed83b106de00140aa8201039a1a3c2b485a904ee007c4c583d700421f1440484e50052139c35385e10bda00ac214875b0fa603e4381814301ce07840ba402b861e088c1108069077204da014c201003213040d58397058200d41de848702ea084c65f402187ae16a42b4830f0d1e00643b087d105f229d4214858b08d611a42e78223044206140d1812701b61eb200fc26f0402076c0e6801904f20ec406480050042065c53c801f114e00640d5833d072e0b1405f401785ce005a00fc4c1035602ec1cb401b8136034200bc5bb06a1003e154809b002e2682001c05d0939000600080030146013c4304003801a0004001809b001e013c43a400f809e09fa006c00301360004338804f1101000e0688001803e004c000868f0032055402980ef10ae260409484f5060e000c4ac84b3001a0f1c154813f0b3a064c5a48b110d2631b44c58809101e1dec3de881b08ce1d843778043156a2ab40ac81bb018a0ca41b78b010d6a1494304811d0fae04440a0841d094a012404583d5192a0fb4224800e800704a418384f510ae250c34781550ad2256425983c714d62d244ee86930bc217b440784670f92000c41c400197ae00e4016805301de00641778a6f00360f1c000809b0052166c22386710256076407f898d098a00ac06e84f7156a114437780490f7e00dc2a887ef035a02f2015c4c500320bbc2cd812b0ce200140ac81bb075600c41ea83eb0ef227ac0158c9506ba022c07187ee8057141c26886090a4a047459a87ee800329bc1e3802d0036014c07789430252268401582a90242111c00084f7156a1e8c377872b0f161efc1f5843b09aa32c42a8854907b6062c0e84001888e014c077802b024200640f683c705de06ec1d5836f00823254000869b1316133452b803f1042012464c404183760d74045838701d201bc0cf813d021d000600c82ef03da06ec1d5836f088e00ac090885712860f1c0aa8c95008201241fa87790ef61d844f589b10f8e2f0426882eb028e2f642e88047000207fc06b40478ba21a6c00c834707362ac410886de808306ec0f6803701d2050406a8111039d00fe0dd814901d200de1168302805b00e453782770b5215a402980ef003605541e3802d0136111c306856f18de179c2ef803f076e19c40ec80fb098a237c01b84f7156a1e7437787d10f7e183c21d85710a9100de30684470ade177400c82ef02b206ec1d5836f006e3254045806f00da0c443f740378ad20f1c0aa85a90c1a111c63783b7007e15bc2ef85e70d3607142838221103626c43e38315033a041a018c4c511be006409587ef0426005465f8867094500b653783c70b5215a402980ef00320bbc00d8129134200b415482b9088e00c406e84f7156a11443d1804913662752018c1ed000a0bbc0dd83ab03a6012402d83f501161de464a89eb1a4100b600c805301de07b4177804d064e1b1401b81a103d20cac06081d70e7600c200fc013117d00762898322803729bc25980388033014c0778019008e00b400d80410d1e16d416982030bd204cc199866b077615b453d8ce3183a0cfc14a86730636203c408841701221cd400e87c9023e015c1ec83e7108623b4124801f0436296202bc83f0616113c0668794808f006c020868f005a16d400c804f183a111c009886e80830064016833b00ad00e66d68982805b006402980ef003600b434780390ce606541068d5f008e016402088b50dda23b202cc8af0dda239a023c20d1abe0c7419a8047008222d443a859b018d))) (q (q (ReplayFast.packedGroup 5 0xc8a016c0eb002606ec0ac802d0116033c0378197064a009a015c00b11da260c005800900fe0184000401d80460074015800f00320564004817103760014075805f0026133c11783ab071604941c6806f021e009c0678a9d02ce20d437482808057002c00ac01510e9007600e80238cea1a740058038803b008c0aa8009000200840078019001a002400081bb002603ac45f81e9099e00744c584bf0b861e6200ec01901d605640dd832906de004c4ac830700121a3c244852b095e0e546338823103620843b389bd0f1e040c015821b003a03e4082841d011632544d48b4718d21b32015c59d07bd00a642b80131049008e19980208037002c00d402191ee004c432401b90ea003e339887e801b0464440400b80160034004400b801e19c4007800b00262202006c46f00160cec006400f8012003c237800b01ea0032007c019001e037400484f708de002c006820710fe268402980ef00360d3407e8c9480370024237800b1af60032007c46f0012002c00688571286003c1058958801f0024237800b001a21fc02980ef134200646bd8023133a16d41a68c9502aa215c4a1877b0fd6206c5e0800f09d213cc4ac84b3078e111c1fa824500a22ff462c400f8016268443f801908de014c0778009001a35ec1a68c9502aa206c5e08023133a2f643de877b0b6a215c4ac84b3078e111c2a8809307e9002e007833b0012002c13a81728017004c005887f01ea003a005c00f00a6002c493400f88de0004004400b840e215c4a1800909ea1a3c0c986c70d46262c13088150ea60ccc47b8d9b022e325458180c501ba06ec0a14009801e00244c088cf0012003c00d8875003226040aa805301de06540c6800b1086011401088b5025e253c48285b3061226a440488110ec227ac3c5851505fe01ec30686ed1a3d0086007800900360cec43a401b801e002400ac0131301002602980ef003200240ca8015005207c419d80d901360084015803100361bb40f6885d12b61a343158962806307c419a8c9a80570cec46089a303da006a014c0150032002402980ef032a1a3c014809b0bca008406e85031422202440786ef0f921e4c437833511ce1acc02c4021832a056406181710042268c4304029802a0064004805301de065400583330676071c0de40158026002600480d10202002602980ef0032076c00489a100fa093c0148b148013215c4a1868f006204a445f8025060e005406e8503005632540198035055225641e38399094e12ac4c580090ad216a431887ad08ca119c0ff8211006e17842b2403786da2842004c01900a603bc0ed800905de00dc1d84009801201dc0cb40378b3a) (ReplayFast.packedGroup 4 0x19d445f8857060e00342b48155000a002c00489a10d1e31fc404880f10261d844f587c90f820cd443f895904ee16a42728003192a0de428a82530a0e13441a1861302a2068c01786f0800725640028009134213f4347818700320bbc115800f030e00641158009097e0d2c24e80030102138c08a400d998a05546bc8307000a002400c869d0d1e13f463f8809102a204c3aa876113d61d4c3e08333066a00a4339887f117e003464a83790a2a094c694850709a20d0c2e7898b0a4a054400b84bf0942036c07c818503ce0c8a006c18700320bbc004822b01920d742678959001a003e4c584af105500360c385c30101001e00588b2800b061c0028943001619cc4974005801a001401280090ce60002002c005000e331419a8004801b0cec00240078016347a002c0230036003400c8159001205c40dd80050312003c00980eb099e08bc1d5838b024a0e34037810f004e033c0b38007002204e2007c00d063a007400581e30016260c05b807e801b008c00e802b001e007401580eb002606ec00c815900160024006802100521a3c1838333117e25640f48329099e0dbc0168c950062139c0c08065029612fc6d383430ec634a2018c5a9060e002434786790ad228dc4ee8809101e1d543b089eb0f920d0c5e08d2905d6139408480b909c2)) (q (ReplayFast.packedGroup 3 0xe3398003000e2682001c00d0006007c1038155000a002434784fd18fe1abc404880f10261ea43e887c90f822ec42f6833b10fe256413b83cb1966262c29581a50e8d00363398d790032061c0018005001a21fc02f8c9506121a6c42b801f040e05540048c7f10122054408876113d61d4c3c5851517820c6c06d80cb001e16d403585e50ada06cc2c6400f8032061c0018005003e081c006887f00be3254184800918fe20543a9831b0196036c062880f0f9220244f5869b10ae05540058959012a00bc01d857d11c61784378878508d20152006c0030676007a001c00b000623b400483330001000e66286730666) (ReplayFast.packedGroup 0 0x2c000892f0ce6250a000c00b00060024000833b0029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h50 h60 h63 h64 h100 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z875 26),(R u101 Z1892 101),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R Z2142 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z506,Z4054,Z506,Z506⟩,Z1228,Z2347,Z3384⟩,⟨⟨Z701,(R Z4137 u60 60),Z701,Z701⟩,(R u63 Z1572 63),(R (R u50 Z2565 50) u58 58),Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u101 Z1932 101),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z365 71),Z3978,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,(R (R Z2219 u105 105) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z545,Z4072,Z545,Z545⟩,(R u28 Z1349 28),Z2380,Z3447⟩,⟨⟨(R u71 Z742 71),(R Z4165 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1634,(R Z2645 u123 123),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3916 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,Z2022,Z2889⟩,⟨⟨(R u65 Z424 65),Z3997,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),Z2255,Z3303⟩,⟨⟨(R Z593 u92 92),Z4096,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1469 u30 30),Z2435,Z3531⟩,⟨Z787,Z1712,Z2691,Z3762⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,(R Z1022 u92 92),(R Z2060 u100 100),(R u57 Z2922 57)⟩,⟨⟨Z462,Z4035,Z462,Z462⟩,Z1205,(R u101 Z2311 101),Z3325⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,Z1536,Z2484,Z3589⟩,⟨Z811,Z1819,(R u50 Z2758 50),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z880 50),(R u101 Z1899 101),Z2806⟩,⟨⟨(R u71 Z331 71),Z3964,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1101 u30 30),Z2170,(R u122 Z3092 122)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,(R u57 (R u26 Z1242 26) 57),Z2358,Z3403⟩,⟨⟨(R u7 Z713 7),Z4143,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,Z2600,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R u101 Z1938 101),Z2859⟩,⟨⟨(R u71 Z369 71),Z3984,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),Z2224,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u28 Z552 28),Z4077,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2385 63),Z3469⟩,⟨(R u71 Z749 71),Z1642,(R u50 Z2650 50),Z3716⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z993,Z2029,Z2897⟩,⟨⟨Z444,Z4004,Z444,Z444⟩,Z1182,Z2262,Z3307⟩,⟨⟨(R Z598 u92 92),Z4100,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1487,(R Z2456 u64 64),Z3550⟩,⟨Z794,Z1727,Z2700,Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3945,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,Z1213,Z2330,Z3333⟩,⟨⟨Z652,Z4122,Z652,Z652⟩,(R Z1548 u90 90),(R u57 (R u50 Z2490 50) 57),Z3610⟩,⟨(R u1 Z830 1),Z1832,(R u50 Z2766 50),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 (R u26 Z884 26) 50),(R u37 Z1906 37),(R u63 Z2815 63)⟩,⟨⟨(R u7 Z338 7),(R Z3968 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1119,Z2194,(R u57 Z3110 57)⟩,⟨⟨Z523,Z4063,Z523,Z523⟩,(R u57 Z1251 57),Z2365,Z3430⟩,⟨⟨(R u7 Z720 7),Z4149,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1591,Z2619,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z2875⟩,⟨⟨(R u1 Z389 1),Z3988,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),Z2230,(R u63 Z3231 63)⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,(R u28 (R u26 Z1395 26) 28),(R u63 Z2394 63),Z3503⟩,⟨Z762,(R Z1657 u92 92),Z2657,Z3722⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,Z1002,Z2034,Z2907⟩,⟨⟨(R u26 Z452 26),Z4008,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1194,(R Z2271 u100 100),(R Z3311 u127 127)⟩,⟨⟨Z605,(R Z4106 u100 100),Z605,Z605⟩,(R Z1497 u125 125),(R Z2461 u64 64),Z3569⟩,⟨Z798,Z1734,(R u37 Z2719 37),Z3784⟩⟩,⟨⟨⟨Z290,Z3949,Z290,Z290⟩,Z1051,Z2119,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z489 u90 90),Z4043,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1220,Z2339,Z3338⟩,⟨⟨(R Z678 u30 30),(R Z4126 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u63 Z1557 63),(R u57 Z2503 57),Z3635⟩,⟨(R u65 Z849 65),Z1842,(R u50 Z2772 50),Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,(R (R Z915 u90 90) u114 114),(R u37 Z1911 37),Z2833⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1123,Z2205,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,(R u28 (R u26 Z1302 26) 28),Z2371,Z3439⟩,⟨⟨Z728,(R Z4159 u60 60),Z728,Z728⟩,Z1606,(R (R Z2641 u113 113) u123 123),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u101 (R u71 Z1997 71) 101),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z405 1),Z3992,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1165 71),Z2241,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z577,Z4090,Z577,Z577⟩,(R u28 (R u26 Z1406 26) 28),Z2412,Z3515⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2666,Z3757⟩⟩,⟨⟨⟨Z181,(R Z3934 u60 60),Z181,Z181⟩,(R Z1018 u92 92),Z2053,Z2911⟩,⟨⟨(R u26 Z456 26),Z4013,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1200,(R u37 Z2287 37),Z3319⟩,⟨⟨Z626,(R (R Z4111 u60 60) u100 100),Z626,Z626⟩,Z1529,Z2476,Z3575⟩,⟨Z802,Z1788,(R u101 Z2742 101),Z3791⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,Z2135,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z493,Z4048,Z493,Z493⟩,Z1224,Z2343,Z3357⟩,⟨⟨Z696,Z4132,Z696,Z696⟩,(R u63 Z1566 63),(R u50 Z2560 50),Z3652⟩,⟨(R u26 Z866 26),(R u37 (R Z1888 u5 5) 37),Z2793,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z877 50),(R u101 Z1895 101),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z321 71),Z3960,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R Z2143 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,Z1231,Z2348,Z3385⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,Z1574,(R (R u50 Z2566 50) u58 58),Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u101 Z1933 101),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z366 71),Z3980,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,(R (R Z2220 u105 105) u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1367,Z2381,Z3449⟩,⟨(R u71 Z745 71),Z1635,(R (R Z2646 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z977,Z2023,Z2890⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4000,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1174 71),Z2256,Z3304⟩,⟨⟨(R Z595 u92 92),(R Z4097 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1470 u30 30),Z2437,Z3534⟩,⟨Z788,Z1723,(R (R Z2694 u100 100) u114 114),Z3763⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,Z1023,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨Z467,Z4036,Z467,Z467⟩,Z1209,(R u101 Z2317 101),Z3327⟩,⟨⟨(R Z647 u69 69),Z4117,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1540,Z2485,Z3591⟩,⟨(R u1 Z814 1),Z1825,(R u50 Z2760 50),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z881 26),(R u101 Z1901 101),(R u63 Z2808 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1102 u30 30),Z2175,Z3095⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,(R u57 (R u26 Z1244 26) 57),Z2359,Z3412⟩,⟨⟨(R u7 Z714 7),(R Z4144 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1584,Z2615,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R u101 Z1939 101),Z2862⟩,⟨⟨(R u71 Z370 71),Z3985,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),Z2225,(R u122 Z3195 122)⟩,⟨⟨(R u28 Z558 28),(R Z4079 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u63 Z2388 63),Z3477⟩,⟨(R u71 Z751 71),(R Z1653 u92 92),(R u50 Z2651 50),Z3718⟩⟩,⟨⟨⟨Z153,Z3925,Z153,Z153⟩,Z997,Z2030,Z2901⟩,⟨⟨(R u26 Z446 26),(R Z4005 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1186,Z2265,Z3308⟩,⟨⟨Z599,(R Z4103 u100 100),Z599,Z599⟩,(R Z1494 u89 89),(R Z2458 u64 64),Z3563⟩,⟨Z795,(R u50 Z1728 50),(R u37 Z2703 37),Z3780⟩⟩,⟨⟨⟨Z284,Z3946,Z284,Z284⟩,Z1038,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,Z1215,Z2332,Z3334⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,(R Z1551 u90 90),(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨Z833,Z1839,Z2768,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u37 Z1907 37),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1120,Z2195,(R u57 Z3111 57)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u57 Z1253 57),Z2366,Z3433⟩,⟨⟨(R u7 Z722 7),(R Z4150 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1603 u127 127),Z2620,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,Z952,(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z392 1),Z3989,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1149 7),Z2234,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z573,Z4087,Z573,Z573⟩,(R u28 (R u26 Z1396 26) 28),(R u63 Z2401 63),Z3505⟩,⟨Z768,(R Z1658 u92 92),(R u50 Z2659 50),Z3724⟩⟩,⟨⟨⟨Z162,Z3931,Z162,Z162⟩,Z1006,Z2035,Z2908⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,Z1195,Z2276,(R Z3314 u127 127)⟩,⟨⟨Z609,(R Z4107 u100 100),Z609,Z609⟩,(R (R Z1498 u89 89) u125 125),Z2462,Z3570⟩,⟨Z799,(R (R Z1761 u100 100) u114 114),Z2722,Z3786⟩⟩,⟨⟨⟨Z293,Z3950,Z293,Z293⟩,Z1054,Z2121,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z490 u90 90),Z4045,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1221,Z2340,Z3339⟩,⟨⟨Z684,(R Z4127 u60 60),Z684,Z684⟩,(R u63 Z1560 63),(R u50 Z2542 50),Z3644⟩,⟨(R (R Z859 u89 89) u113 113),Z1843,Z2781,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,(R u37 Z1912 37),Z2836⟩,⟨⟨(R u71 Z361 71),Z3975,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1124,Z2214,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z535,Z4069,Z535,Z535⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2375,Z3443⟩,⟨⟨(R u71 Z733 71),Z4160,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u28 Z1611 28),(R (R Z2642 u113 113) u123 123),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u101 (R u71 Z1999 71) 101),(R Z2885 u64 64)⟩,⟨⟨Z410,Z3994,Z410,Z410⟩,(R u71 Z1167 71),Z2250,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z579,Z4093,Z579,Z579⟩,(R u28 (R u26 Z1408 26) 28),Z2415,Z3521⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2678,Z3758⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,Z1019,Z2057,(R u57 Z2919 57)⟩,⟨⟨(R u26 Z457 26),(R Z4014 u60 60),(R u26 Z457 26),(R u26 Z457 26)⟩,Z1201,(R u37 Z2291 37),Z3321⟩,⟨⟨Z628,(R Z4112 u100 100),Z628,Z628⟩,Z1530,Z2479,Z3577⟩,⟨Z803,Z1791,(R (R Z2748 u113 113) u125 125),Z3792⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1064,(R Z2138 u58 58),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,Z1225,Z2344,Z3372⟩,⟨⟨Z697,Z4133,Z697,Z697⟩,(R u63 Z1568 63),(R (R u50 Z2562 50) u58 58),Z3653⟩,⟨(R u50 Z868 50),(R u101 Z1889 101),Z2794,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z878 26),(R u101 Z1896 101),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z327 71),Z3961,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1080,(R u122 Z2159 122),(R u122 Z3089 122)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1233,Z2349,Z3386⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,Z1580,(R (R u50 Z2567 50) u58 58),Z3663⟩⟩,⟨⟨⟨Z61,Z3895,Z61,Z61⟩,Z938,(R u101 Z1934 101),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z367 71),Z3982,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R (R Z2222 u105 105) u123 123),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,Z1384,Z2382,Z3458⟩,⟨(R u71 Z746 71),Z1636,Z2647,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z987 28),Z2025,Z2894⟩,⟨⟨Z440,Z4001,Z440,Z440⟩,(R u71 Z1175 71),Z2259,Z3305⟩,⟨⟨(R Z596 u92 92),(R Z4098 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1472 u30 30),Z2439,Z3545⟩,⟨Z790,(R u50 Z1724 50),(R (R Z2696 u100 100) u114 114),Z3775⟩⟩,⟨⟨⟨Z264,Z3943,Z264,Z264⟩,Z1025,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1210,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨(R Z649 u69 69),Z4118,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1541,Z2486,Z3593⟩,⟨(R u1 Z817 1),Z1830,(R u50 Z2764 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 (R u26 Z882 26) 50),(R u101 (R Z1904 u69 69) 101),(R u63 Z2811 63)⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z1111,Z2191,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z520,Z4061,Z520,Z520⟩,(R u57 (R u26 Z1245 26) 57),Z2361,Z3424⟩,⟨⟨(R u7 Z716 7),Z4145,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1585,Z2616,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u101 Z1940 101),Z2863⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,(R u7 Z1145 7),Z2227,(R Z3208 u125 125)⟩,⟨⟨(R u28 Z560 28),(R Z4080 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3500⟩,⟨Z758,(R Z1654 u92 92),Z2653,Z3719⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,Z999,Z2031,Z2904⟩,⟨⟨(R u26 Z450 26),Z4006,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1189,Z2268,Z3309⟩,⟨⟨Z600,(R Z4104 u100 100),Z600,Z600⟩,(R (R Z1495 u89 89) u125 125),(R Z2459 u64 64),Z3566⟩,⟨Z796,(R u50 Z1729 50),(R u37 Z2710 37),Z3782⟩⟩,⟨⟨⟨Z285,Z3947,Z285,Z285⟩,(R Z1046 u5 5),Z2086,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4041,Z481,Z481⟩,Z1217,Z2333,Z3335⟩,⟨⟨Z659,Z4124,Z659,Z659⟩,(R Z1552 u90 90),(R u57 (R u50 Z2497 50) 57),Z3619⟩,⟨(R u65 Z840 65),Z1840,(R u50 Z2770 50),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z341 7),Z3971,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,Z2201,(R u57 Z3112 57)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,(R u57 Z1254 57),Z2368,Z3436⟩,⟨⟨(R u7 Z723 7),Z4151,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1604 u127 127),Z2630,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3990,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2236,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,(R u28 (R u26 Z1397 26) 28),Z2404,Z3509⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u50 Z2660 50),Z3733⟩⟩,⟨⟨⟨Z178,Z3932,Z178,Z178⟩,Z1015,Z2051,Z2909⟩,⟨⟨(R u26 Z454 26),Z4010,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1197,(R u37 Z2278 37),(R Z3315 u127 127)⟩,⟨⟨Z615,(R Z4109 u100 100),Z615,Z615⟩,(R (R Z1499 u89 89) u125 125),Z2463,Z3572⟩,⟨Z800,Z1765,(R u101 Z2729 101),Z3787⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3951,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,Z2124,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z491 u90 90),Z4046,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1222,Z2341,Z3351⟩,⟨⟨Z685,Z4128,Z685,Z685⟩,(R u63 Z1562 63),(R u50 Z2544 50),Z3645⟩,⟨Z864,Z1844,Z2783,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,Z921,(R u37 Z1913 37),Z2839⟩,⟨⟨(R u71 Z362 71),Z3976,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,(R (R Z2217 u105 105) u123 123),Z3158⟩,⟨⟨Z538,Z4070,Z538,Z538⟩,Z1341,Z2376,Z3445⟩,⟨⟨(R u71 Z736 71),(R Z4162 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u28 Z1612 28),(R Z2643 u113 113),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 (R u71 Z2000 71) 101),Z2887⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),Z2252,(R u63 Z3237 63)⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,(R (R u28 Z1419 28) u60 60),(R Z2432 u127 127),Z3524⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2680,Z3759⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3936,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1020 u92 92),(R Z2058 u100 100),(R u57 Z2920 57)⟩,⟨⟨(R u26 Z459 26),Z4015,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1202,Z2299,Z3322⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,Z1534,Z2482,Z3578⟩,⟨Z804,(R Z1813 u100 100),Z2753,Z3801⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3956,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,(R Z2140 u58 58),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,Z1226,Z2345,Z3378⟩,⟨⟨Z699,Z4135,Z699,Z699⟩,(R u63 Z1569 63),(R (R u50 Z2563 50) u58 58),Z3654⟩,⟨(R u26 Z869 26),(R u101 Z1890 101),Z2795,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 (R u26 Z879 26) 50),(R u101 Z1898 101),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z330 71),Z3963,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1098 u30 30),(R Z2165 u105 105),(R u122 Z3090 122)⟩,⟨⟨Z514,Z4057,Z514,Z514⟩,(R u57 (R u26 Z1239 26) 57),Z2356,Z3390⟩,⟨⟨(R u7 Z707 7),Z4142,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1581,Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z940,(R u101 Z1936 101),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),Z2223,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u28 Z549 28),(R Z4076 u60 60),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1388 u89 89) u92 92),Z2383,Z3467⟩,⟨(R u71 Z748 71),Z1641,(R u50 Z2648 50),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z988 28),Z2028,Z2896⟩,⟨⟨(R u26 Z443 26),Z4002,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1177,Z2261,Z3306⟩,⟨⟨(R Z597 u92 92),Z4099,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1473,Z2444,Z3548⟩,⟨Z791,(R u50 Z1726 50),(R (R Z2699 u100 100) u114 114),Z3776⟩⟩,⟨⟨⟨Z267,Z3944,Z267,Z267⟩,Z1028,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z473,(R Z4038 u100 100),Z473,Z473⟩,Z1212,Z2329,Z3331⟩,⟨⟨(R Z651 u69 69),Z4119,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1542,Z2487,Z3596⟩,⟨(R u1 Z823 1),Z1831,(R u50 Z2765 50),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z883 50),Z1905,Z2813⟩,⟨⟨(R u7 Z335 7),Z3967,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1115,Z2193,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z522,(R Z4062 u60 60),Z522,Z522⟩,(R u57 Z1248 57),Z2362,Z3427⟩,⟨⟨(R u7 Z719 7),Z4148,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1590,Z2618,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z2869⟩,⟨⟨Z387,(R Z3987 u100 100),Z387,Z387⟩,(R u7 Z1146 7),Z2228,(R u63 Z3225 63)⟩,⟨⟨(R u28 Z563 28),Z4085,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1392 u92 92) u123 123),(R u63 Z2392 63),Z3501⟩,⟨Z759,(R Z1655 u92 92),Z2654,Z3721⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,Z1000,Z2033,Z2906⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,Z1191,(R Z2270 u100 100),Z3310⟩,⟨⟨Z602,(R Z4105 u100 100),Z602,Z602⟩,(R (R Z1496 u89 89) u125 125),(R Z2460 u64 64),Z3568⟩,⟨Z797,(R u50 Z1732 50),(R u37 Z2716 37),Z3783⟩⟩,⟨⟨⟨Z287,(R Z3948 u100 100),Z287,Z287⟩,(R Z1049 u5 5),Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,Z1219,Z2335,Z3337⟩,⟨⟨Z661,Z4125,Z661,Z661⟩,Z1553,(R u57 Z2499 57),Z3620⟩,⟨(R u65 Z843 65),Z1841,(R u50 Z2771 50),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z914 u90 90) u114 114),(R u37 Z1909 37),Z2829⟩,⟨⟨(R u7 Z343 7),Z3972,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1122,Z2203,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z529,(R Z4067 u100 100),Z529,Z529⟩,(R u28 (R u26 Z1290 26) 28),Z2369,Z3437⟩,⟨⟨(R u7 Z725 7),Z4158,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1605 u127 127),Z2639,Z3701⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,Z958,(R u101 (R u71 Z1988 71) 101),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z401 1),Z3991,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1163 71),Z2238,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z576,Z4089,Z576,Z576⟩,(R u28 (R u26 Z1405 26) 28),Z2409,Z3512⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R u50 Z2663 50),Z3756⟩⟩,⟨⟨⟨Z179,(R Z3933 u60 60),Z179,Z179⟩,(R Z1017 u92 92),Z2052,Z2910⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,Z1198,(R u37 Z2281 37),Z3317⟩,⟨⟨(R Z621 u5 5),(R Z4110 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1528,Z2472,Z3574⟩,⟨Z801,Z1773,(R u101 Z2736 101),Z3789⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,Z2126,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨(R Z492 u90 90),(R Z4047 u60 60),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1223,Z2342,Z3353⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,(R u63 Z1563 63),(R u50 Z2548 50),Z3651⟩,⟨Z865,(R u37 Z1876 37),Z2788,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,Z1931,Z2845⟩,⟨⟨(R u71 Z363 71),(R Z3977 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1126,(R Z2218 u105 105),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,(R u28 Z1346 28),Z2378,Z3446⟩,⟨⟨(R u71 Z739 71),Z4163,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1630 u30 30) u64 64),(R (R Z2644 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,Z2011,Z2888⟩,⟨⟨(R u65 Z418 65),(R Z3996 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2253,Z3301⟩,⟨⟨Z590,Z4095,Z590,Z590⟩,Z1447,(R Z2434 u127 127),Z3525⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2682,Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3939,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1021 u92 92),(R Z2059 u100 100),(R u57 Z2921 57)⟩,⟨⟨(R u26 Z460 26),Z4034,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1203,(R u101 Z2304 101),Z3324⟩,⟨⟨Z635,Z4115,Z635,Z635⟩,Z1535,Z2483,Z3585⟩,⟨Z806,(R Z1814 u100 100),(R u50 Z2754 50),Z3820⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3957 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R Z2141 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z503,(R Z4053 u100 100),Z503,Z503⟩,Z1227,Z2346,Z3382⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,(R u63 Z1571 63),(R u50 Z2564 50),Z3656⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1891 101),Z2799,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
