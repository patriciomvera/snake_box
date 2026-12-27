import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2483656 : Store4 := (node (node (node (node (node (lf 286725) (lf 12819226791) (lf 123710025195735) (lf 3244399)) (node (lf 10134659219) (lf 35738222026781) (lf 1080992019110461640) (lf 100067638165556)) (node (lf 720660063086346376) (lf 8412670172896167502018) (lf 7986798679) (lf 138553498501216)) (node (lf 12148056227) (lf 5704933395) (lf 3522841) (lf 12148056227))) (node (node (lf 10000375941) (lf 3691405331) (lf 123709555343520) (lf 3187075)) (node (lf 46732801122309) (lf 103916399665309) (lf 110016824881924623630434348) (lf 131953610063926)) (node (lf 720662262378037388) (lf 99135164195684672269221896) (lf 1711436585126035516) (lf 720662262378037388)) (node (lf 10847144907794593103878) (lf 1761367) (lf 3473719) (lf 10847144907794593103878))) (node (node (lf 10268778629) (lf 103366241058964) (lf 1892455) (lf 13422878792)) (node (lf 117110136283269) (lf 69823216705591) (lf 110621361578709332567638062) (lf 15435874368)) (node (lf 14966841503) (lf 1925339) (lf 1024097) (lf 14966841503)) (node (lf 1044931881714614408) (lf 48934106603545) (lf 3244363) (lf 1044931881714614408))) (node (node (lf 927837191354318982) (lf 35737953558553) (lf 57731273498697) (lf 138548666662936)) (node (lf 100615985488019) (lf 811075) (lf 8892402629997261095088) (lf 15302516836)) (node (lf 2617548835) (lf 1827023) (lf 3547567) (lf 2617548835)) (node (lf 103915728511117) (lf 119311441666201) (lf 3244383) (lf 103915728511117)))) (node (node (node (lf 1597573) (lf 35737416622125) (lf 123710025162911) (lf 3482023)) (node (lf 15944596496403) (lf 68723570860085) (lf 7449960491) (lf 109963242962996)) (node (lf 972865490711134344) (lf 8412670172895966150788) (lf 2089213) (lf 139653278580836)) (node (lf 11611185285) (lf 51132995625029) (lf 3309863) (lf 11611185285))) (node (node (lf 13221798021) (lf 31339638579237) (lf 1876069) (lf 3441021)) (node (lf 99516339626131) (lf 139100906021021) (lf 139104127639781) (lf 13087752250)) (node (lf 846764701413179532) (lf 114912455614661) (lf 17114718431) (lf 846764701413179532)) (node (lf 12282355879) (lf 103367511432038939215052822) (lf 3391803) (lf 12282355879))) (node (node (lf 1155085) (lf 93696104730989123407855654) (lf 108203214782563847118798918) (lf 16912449543)) (node (lf 1237015) (lf 140200551866551) (lf 132507192058031) (lf 13423370312)) (node (lf 35736342732825) (lf 14027432133) (lf 794689) (lf 35736342732825)) (node (lf 1400875) (lf 5973401625) (lf 3342673) (lf 1400875))) (node (node (lf 5436088337) (lf 4362543157) (lf 7047258185) (lf 102265050841116)) (node (lf 7895918115861830975622) (lf 55530505183301) (lf 974947) (lf 17046683727)) (node (lf 93469629776035) (lf 123709085556937) (lf 3293449) (lf 93469629776035)) (node (lf 8707709974640019669132) (lf 123709622395033) (lf 3391845) (lf 8707709974640019669132)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 9371950412022486253726) (lf 3252619)) (node (lf 46731190509587) (lf 35738221912093) (lf 59930565189677) (lf 131953475846196)) (node (lf 87421711769747) (lf 127008023060679) (lf 2089195) (lf 139654083887216)) (node (lf 15369281669) (lf 12544182333624451366932) (lf 3375413) (lf 15369281669))) (node (node (lf 319495) (lf 11363446580124630417428) (lf 13134568226422340206628) (lf 12080701492)) (node (lf 99516339658901) (lf 139100905906333) (lf 139104396091597) (lf 1597504)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 140203706269886) (lf 10805829787)) (node (lf 11879637157) (lf 122060287959238) (lf 3522881) (lf 11879637157))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 130857454854342) (lf 98966247473176)) (node (lf 47832447000599) (lf 1144019321196232862) (lf 1974385) (lf 16913031292)) (node (lf 123705863954589) (lf 15906480269) (lf 3227907) (lf 123705863954589)) (node (lf 1053944579064430763) (lf 48933972287513) (lf 3473749) (lf 1053944579064430763))) (node (node (lf 11879456905) (lf 94902964506261946789871642) (lf 15638257893) (lf 138548935098396)) (node (lf 18143619751945) (lf 117111747322053) (lf 811059) (lf 139652204838996)) (node (lf 55528894275619) (lf 132505178579089) (lf 3244303) (lf 55528894275619)) (node (lf 3154468903) (lf 68725718605909) (lf 3539301) (lf 3154468903)))) (node (node (node (lf 872488965) (lf 3691421747) (lf 1013431976446263456) (lf 3449251)) (node (lf 46730922074117) (lf 68723570810925) (lf 68726792429613) (lf 12214337590)) (node (lf 981886983952629915) (lf 1646665) (lf 1794235) (lf 981886983952629915)) (node (lf 56628003266595) (lf 14497259668) (lf 3506485) (lf 56628003266595))) (node (node (lf 1630343) (lf 12617949348) (lf 129757943210148) (lf 524295)) (node (lf 117110136316053) (lf 1564735) (lf 139104127393965) (lf 14227767360)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 1040481) (lf 10671579287)) (node (lf 15637815461) (lf 122060220711062) (lf 3457353) (lf 15637815461))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 130857387475110) (lf 117657945423896)) (node (lf 118207768879251) (lf 96716463925156082222497824) (lf 132507192074417) (lf 125357748158536)) (node (lf 123705863938193) (lf 778319) (lf 3416479) (lf 123705863938193)) (node (lf 90671650296583557193433100) (lf 123709622509781) (lf 3473751) (lf 90671650296583557193433100))) (node (node (lf 14027202705) (lf 855787295844155546) (lf 132506789388489) (lf 11543248940)) (node (lf 84628054252200188107194376) (lf 125907571875973) (lf 974951) (lf 138552827412566)) (node (lf 55528894275589) (lf 132506252353681) (lf 3375385) (lf 55528894275589)) (node (lf 12819243183) (lf 51132995575837) (lf 3506535) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 140202833862875) (lf 3285391)) (node (lf 10403111059) (lf 68723839311931) (lf 7449976939) (lf 102266661453876)) (node (lf 7969714099905612644488) (lf 7822338331541218279556) (lf 7986798647) (lf 139653010145376)) (node (lf 15369281699) (lf 6107619411) (lf 3178789) (lf 15369281699))) (node (node (lf 13221601413) (lf 3959840803) (lf 6913040483) (lf 3219847)) (node (lf 86321931657363) (lf 139100906021045) (lf 132507057873125) (lf 138550679928886)) (node (lf 846764701413228692) (lf 99135754527523827993837576) (lf 16980484285) (lf 846764701413228692)) (node (lf 11745419427) (lf 103367511432038939215151174) (lf 3506487) (lf 11745419427))) (node (node (lf 10268844169) (lf 1499191) (lf 57731273482311) (lf 1695879)) (node (lf 6641530511650192507012) (lf 96114251527134608856825886) (lf 132507192090855) (lf 16107044928)) (node (lf 1318945) (lf 1053962173398220994) (lf 1024065) (lf 1318945)) (node (lf 127554490237064) (lf 53332287348809) (lf 3293515) (lf 127554490237064))) (node (node (lf 1187857) (lf 4362543159) (lf 7584161895) (lf 139648178307096)) (node (lf 118209782145171) (lf 1614019) (lf 1085498367919390896) (lf 16107823216)) (node (lf 2886000675) (lf 1958095) (lf 3383707) (lf 2886000675)) (node (lf 130304812884133) (lf 123709622493385) (lf 3318163) (lf 130304812884133)))) (node (node (node (lf 1204359) (lf 11879702701) (lf 140202833862815) (lf 3359091)) (node (lf 29138736029715) (lf 35738221977645) (lf 16040960235) (lf 116560312827956)) (node (lf 972865490711117960) (lf 1630279) (lf 2072811) (lf 138553901154406)) (node (lf 15369347237) (lf 46734814781461) (lf 3326247) (lf 15369347237))) (node (node (lf 7231862348606289805445) (lf 31339638579221) (lf 57731139264581) (lf 3383707)) (node (lf 117108525670547) (lf 103915996946589) (lf 139104396091621) (lf 138550948364346)) (node (lf 4228112407) (lf 128106595147973) (lf 17114718399) (lf 4228112407)) (node (lf 15503581351) (lf 122610110881991) (lf 3277119) (lf 15503581351))) (node (node (lf 95118293082253) (lf 93696104730989123407855638) (lf 108203214782563847118798886) (lf 16912539772)) (node (lf 30238247673875) (lf 140200551866527) (lf 140203907735727) (lf 15302418532)) (node (lf 53328528777241) (lf 15906513101) (lf 3162371) (lf 53328528777241)) (node (lf 32438747504683) (lf 53332287332425) (lf 3375445) (lf 32438747504683))) (node (node (lf 10805715085) (lf 3825639449) (lf 7584161865) (lf 10469507100)) (node (lf 7896026205551489900678) (lf 55531042054213) (lf 974931) (lf 17047347326)) (node (lf 1351717) (lf 132505178579145) (lf 3326217) (lf 1351717)) (node (lf 8707709976289488437388) (lf 977398781112287384) (lf 3424613) (lf 8707709976289488437388)))) (node (node (node (lf 1597603) (lf 16174686381) (lf 1843297) (lf 3375481)) (node (lf 46732801122323) (lf 68723839311917) (lf 68726792478765) (lf 138550545711156)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 2089179) (lf 139654889193596)) (node (lf 125906229502117) (lf 12544200349672429617172) (lf 3391797) (lf 125906229502117))) (node (node (lf 581639) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 12214255623)) (node (lf 117108525703317) (lf 851282596235411612) (lf 139104396091565) (lf 13422362688)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 1040509) (lf 10805829783)) (node (lf 15637733541) (lf 999917878962077846) (lf 3547567) (lf 15637733541))) (node (node (lf 774704907479523460) (lf 12752183462) (lf 130857454854310) (lf 100065759117336)) (node (lf 47832447049751) (lf 4362592313) (lf 62129856946257) (lf 17046683715)) (node (lf 123705863954585) (lf 1062963875027648652) (lf 3252619) (lf 123705863954585)) (node (lf 1053944579064422562) (lf 5973385241) (lf 3490133) (lf 1053944579064422562))) (node (node (lf 14026940553) (lf 11584834534455804051498) (lf 132506789404873) (lf 139648446742556)) (node (lf 84628054252200188107210772) (lf 125907840344261) (lf 679987) (lf 123159664394326)) (node (lf 29140078338053) (lf 132506252353737) (lf 3260687) (lf 29140078338053)) (node (lf 4228243495) (lf 51133398294557) (lf 3359079) (lf 4228243495)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 123709958062240) (lf 3473785)) (node (lf 46732801155093) (lf 68723570810909) (lf 59930162339885) (lf 117659958689846)) (node (lf 981886983952621714) (lf 57729259987013) (lf 2072701) (lf 981886983952621714)) (node (lf 56628540137507) (lf 118761551593620) (lf 3522869) (lf 56628540137507))) (node (node (lf 1122313) (lf 12617949332) (lf 127558718357668) (lf 1105984)) (node (lf 99516339626117) (lf 35738356244535) (lf 8855504637150434525356) (lf 14362001472)) (node (lf 12819095707) (lf 1679555) (lf 1040449) (lf 12819095707)) (node (lf 15637717129) (lf 1777753) (lf 3490121) (lf 15637717129))) (node (node (lf 1302673) (lf 35737953558581) (lf 1908841) (lf 123155503644696)) (node (lf 100615985504407) (lf 565315) (lf 132507057660081) (lf 131954818023496)) (node (lf 123705863905425) (lf 909391) (lf 3449251) (lf 123705863905425)) (node (lf 90673421238059478307651620) (lf 119311441764505) (lf 3490135) (lf 90673421238059478307651620))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 16175145189) (lf 13087637548)) (node (lf 88520954929301) (lf 125908377247941) (lf 974935) (lf 139652339056726)) (node (lf 10773132750418740527108) (lf 8855378520966094717072) (lf 3408153) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 68725718556701) (lf 3244397) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 123710025195679) (lf 3309935)) (node (lf 84672462880915) (lf 33539064504365) (lf 7315742763) (lf 12080119860)) (node (lf 972865490711134356) (lf 8412634141899923931268) (lf 7986667575) (lf 131956697071716)) (node (lf 99517413499043) (lf 5839151123) (lf 3211559) (lf 99517413499043))) (node (node (lf 11074183301) (lf 3959840787) (lf 7181475939) (lf 3391869)) (node (lf 99516071190675) (lf 103916399599773) (lf 139104396091627) (lf 139650191573046)) (node (lf 846764701413228684) (lf 99135754527527676485877768) (lf 16980476092) (lf 846764701413228684)) (node (lf 12282290339) (lf 103367511432038939215151126) (lf 3522871) (lf 12282290339))) (node (node (lf 13490069641) (lf 31339772698647) (lf 57731273252903) (lf 15301927012)) (node (lf 7822122132367603810436) (lf 105015911309487) (lf 140203907735787) (lf 16912449600)) (node (lf 18144022470681) (lf 1679437) (lf 925793) (lf 18144022470681)) (node (lf 127555161342088) (lf 5973401673) (lf 3342667) (lf 127555161342088))) (node (node (lf 3288473609) (lf 3825655833) (lf 7047274569) (lf 94568469331996)) (node (lf 118209782210711) (lf 1630403) (lf 1085498367650955440) (lf 16912449615)) (node (lf 11208532131) (lf 1712209) (lf 3178761) (lf 11208532131)) (node (lf 6936768500368374268044) (lf 123709622493337) (lf 3514795) (lf 6936768500368374268044)))) (node (node (node (lf 1335431) (lf 132503030849709) (lf 140202699612375) (lf 3391859)) (node (lf 46730922074131) (lf 35738221977629) (lf 1941613) (lf 117659824472116)) (node (lf 1269787) (lf 56630687899719) (lf 2072795) (lf 139653412798566)) (node (lf 12148056197) (lf 12544200349672429731908) (lf 3457325) (lf 12148056197))) (node (node (lf 73735) (lf 11363464596172608782372) (lf 59930430971973) (lf 10470088732)) (node (lf 117110136283283) (lf 139100905971885) (lf 132507057823949) (lf 139650460008506)) (node (lf 6375596055) (lf 128107668906183) (lf 17114587327) (lf 6375596055)) (node (lf 15503646887) (lf 122610110881943) (lf 3350935) (lf 15503646887))) (node (node (lf 112711552868493) (lf 93696104703966975552176150) (lf 108203214755541699262988326) (lf 17046683655)) (node (lf 47830433718291) (lf 140200551833775) (lf 9372026984762365821102) (lf 16107724912)) (node (lf 53330676293657) (lf 15906480325) (lf 3187075) (lf 53330676293657)) (node (lf 102816082665643) (lf 6510288981) (lf 3391829) (lf 102816082665643))) (node (node (lf 14026940557) (lf 4362543129) (lf 132506789404901) (lf 13087506460)) (node (lf 7896026205551422750854) (lf 55530236715013) (lf 974899) (lf 117661971955796)) (node (lf 29140078338083) (lf 132506252353741) (lf 3162383) (lf 29140078338083)) (node (lf 3288719399) (lf 1794139) (lf 3457381) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 132503030833297) (lf 123710025179297) (lf 3408249)) (node (lf 29139004497941) (lf 68723839311901) (lf 62129722662957) (lf 139650057355316)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 2089147) (lf 102814874558611)) (node (lf 8412526040113556504708) (lf 119311307415701) (lf 3424565) (lf 8412526040113556504708))) (node (node (lf 1237127) (lf 11363464596172608667668) (lf 13134568226422339960868) (lf 12214919222)) (node (lf 99516071190661) (lf 1135011022429847708) (lf 132507057627309) (lf 647232)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 8523849825) (lf 12819112095)) (node (lf 11879637129) (lf 122060287959190) (lf 3342663) (lf 11879637129))) (node (node (lf 918828891648401540) (lf 12752183446) (lf 1071984270166769830) (lf 10201071640)) (node (lf 84023517438318590189256710) (lf 4362575929) (lf 7584194641) (lf 17047249022)) (node (lf 88521223381137) (lf 663631) (lf 3326211) (lf 88521223381137)) (node (lf 1417261) (lf 6510288921) (lf 3359063) (lf 1417261))) (node (node (lf 11879587985) (lf 11584825526706189451290) (lf 16175145191) (lf 98967589650476)) (node (lf 84628054252196339615170568) (lf 125908377215173) (lf 1666396739890462770) (lf 126458199326806)) (node (lf 55528894341157) (lf 123709085524113) (lf 3293455) (lf 55528894341157)) (node (lf 7449468967) (lf 53332555767837) (lf 3408231) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 123709957996704) (lf 3506553)) (node (lf 46731190509573) (lf 68723570745373) (lf 68726792233005) (lf 123157516910646)) (node (lf 1286173) (lf 40136939708425) (lf 8389501021) (lf 1286173)) (node (lf 56628540203047) (lf 14295793812) (lf 3359031) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 12148048020) (lf 129757741613220) (lf 1597575)) (node (lf 117108525670533) (lf 35738356211743) (lf 9298226494919463764140) (lf 15033172032)) (node (lf 14966579355) (lf 1794253) (lf 8523751521) (lf 14966579355)) (node (lf 96768164659336) (lf 48934106603593) (lf 3162443) (lf 96768164659336))) (node (node (lf 1433745) (lf 31339772813337) (lf 62129454243941) (lf 126454038577176)) (node (lf 118208171548823) (lf 581699) (lf 1085498367919587536) (lf 138551887888456)) (node (lf 725166411895472272) (lf 1712335) (lf 3482023) (lf 725166411895472272)) (node (lf 90673421238059478307602444) (lf 123709622509769) (lf 3539287) (lf 90673421238059478307602444))) (node (node (lf 1204243) (lf 35738222026805) (lf 15638241481) (lf 138550008840236)) (node (lf 84122774184073) (lf 117111747289221) (lf 974903) (lf 126458870415456)) (node (lf 10773348923200854310916) (lf 5839167571) (lf 3424537) (lf 10773348923200854310916)) (node (lf 11745452199) (lf 1826911) (lf 3309933) (lf 11745452199))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 140202833862871) (lf 3342703)) (node (lf 1220629) (lf 33539064504349) (lf 7449960547) (lf 13087703092)) (node (lf 972861642219094152) (lf 8412670170696942895236) (lf 1693418338057388088) (lf 138553766936676)) (node (lf 12148121765) (lf 1744981) (lf 3227943) (lf 12148121765))) (node (node (lf 13221666949) (lf 1482805) (lf 6778806307) (lf 3416479)) (node (lf 117108257235091) (lf 139100906021037) (lf 132507057873069) (lf 12482773050)) (node (lf 846763051944411276) (lf 99135754527527676485861384) (lf 2089087) (lf 846763051944411276)) (node (lf 15503515811) (lf 103367511405016791359471638) (lf 3359035) (lf 15503515811))) (node (node (lf 13490135177) (lf 93694038668630720082395158) (lf 56631493189671) (lf 16107233392)) (node (lf 7822230220957683957892) (lf 105015911309471) (lf 140203907735783) (lf 17046683712)) (node (lf 18143888220177) (lf 7315529805) (lf 925761) (lf 18143888220177)) (node (lf 127555161325704) (lf 48934106505241) (lf 3178833) (lf 127555161325704))) (node (node (lf 5435957257) (lf 35737953542169) (lf 7584161893) (lf 98966515908636)) (node (lf 6715326495144419672198) (lf 1613893) (lf 1085497268139327664) (lf 16913129596)) (node (lf 11476983971) (lf 101553901350691461298487312) (lf 3211529) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 119311307448473) (lf 3375461) (lf 8707655931444491223180)))) (node (node (node (lf 1335443) (lf 16174686383) (lf 9371954918371161129118) (lf 3539315)) (node (lf 29139004465171) (lf 68723839311925) (lf 68726792478821) (lf 125356405981236)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 2072763) (lf 138554572243056)) (node (lf 15369412773) (lf 12544200349672429731860) (lf 3522861) (lf 15369412773))) (node (node (lf 188423) (lf 11363464596172608782356) (lf 13134568226422340206660) (lf 11543830572)) (node (lf 86321931657349) (lf 139100905971869) (lf 132507057823917) (lf 548928)) (node (lf 6375858207) (lf 8560262142083443769540) (lf 140203773386943) (lf 6375858207)) (node (lf 8486322024707295297670) (lf 119311441649815) (lf 3440961) (lf 8486322024707295297670))) (node (node (lf 95118293049477) (lf 93696104730989123407757334) (lf 131407277777063) (lf 17046757502)) (node (lf 47830836387863) (lf 140200551833759) (lf 9372022478413690945710) (lf 16912449603)) (node (lf 88521357631641) (lf 13758931085) (lf 3195139) (lf 88521357631641)) (node (lf 102815948431523) (lf 5973385289) (lf 3424597) (lf 102815948431523))) (node (node (lf 10805715081) (lf 1531963) (lf 128108608659657) (lf 131951865233436)) (node (lf 1253401) (lf 55531042021381) (lf 811091) (lf 138552693194836)) (node (lf 55528357404707) (lf 123709085556881) (lf 3211535) (lf 55528357404707)) (node (lf 7449485359) (lf 14967070875) (lf 3506533) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 16174686353) (lf 123709958062288) (lf 3424633)) (node (lf 46731190542357) (lf 33538661785629) (lf 68726792429645) (lf 102266795671606)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 1925307) (lf 120409073885339)) (node (lf 1368103) (lf 14497259716) (lf 3473717) (lf 1368103))) (node (node (lf 1368199) (lf 103915996881045) (lf 129757943210180) (lf 12483354682)) (node (lf 117108257235077) (lf 1135011022027194524) (lf 139104127590605) (lf 1695808)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 1040497) (lf 14966595743)) (node (lf 15637815463) (lf 118761685827734) (lf 3408201) (lf 15637815463))) (node (node (lf 918828892453707908) (lf 12282282134) (lf 127558852591782) (lf 109961363914776)) (node (lf 100615582834835) (lf 4362543153) (lf 132507192107185) (lf 116561655005256)) (node (lf 123705863938201) (lf 647239) (lf 3350935) (lf 123705863938201)) (node (lf 59926403964965) (lf 5973286937) (lf 3408215) (lf 59926403964965))) (node (node (lf 14027071633) (lf 12819341499) (lf 15638257865) (lf 102266124582956)) (node (lf 84628054252200188107210760) (lf 117111478853765) (lf 1040503) (lf 131955757547606)) (node (lf 55528357404677) (lf 132505178546321) (lf 3211543) (lf 55528357404677)) (node (lf 11879702699) (lf 68725718556749) (lf 3457383) (lf 11879702699)))) (node (node (node (lf 10000343173) (lf 3959873587) (lf 1013431976446263456) (lf 3539321)) (node (lf 46732801187861) (lf 103916399665325) (lf 110016382146554406048989228) (lf 126456051843126)) (node (lf 103914654638229) (lf 99135754527527676485877828) (lf 68726792364093) (lf 103914654638229)) (node (lf 10846928735012479320070) (lf 118761551593620) (lf 3408183) (lf 10846928735012479320070))) (node (node (lf 9739988966106397196292) (lf 103366241058964) (lf 1062977070777794724) (lf 13422362631)) (node (lf 117110136348821) (lf 34638576148527) (lf 1957999) (lf 15301640256)) (node (lf 12819095703) (lf 1925325) (lf 1024113) (lf 12819095703)) (node (lf 127555161342116) (lf 5973401685) (lf 3195211) (lf 127555161342116))) (node (node (lf 1433759) (lf 3825655861) (lf 7047274597) (lf 131951596797976)) (node (lf 118209782161559) (lf 680003) (lf 1085498367919587504) (lf 139651399532616)) (node (lf 1335331) (lf 1695943) (lf 3514795) (lf 1335331)) (node (lf 103915728511141) (lf 123709622509721) (lf 3211615) (lf 103915728511141))) (node (node (lf 1543675923) (lf 35738222026797) (lf 16175145161) (lf 139649520484396)) (node (lf 119307280507029) (lf 125908377182341) (lf 8523800631) (lf 131956428636256)) (node (lf 11611185315) (lf 6107603027) (lf 3490073) (lf 11611185315)) (node (lf 12819226795) (lf 105785658228184424664121374) (lf 3162479) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p2483656 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x542e9c0e304ad0cbe1e7850904ea143c35681e9065e133638482eb099a05d42cec67f05621492266c7910fd50cbe284842b0df609d436a86eb0f82143c3568439086e05ac17383490fd616642af85d30722151c04d87110cc61374264880e83d3143c28486ad04361b5437587c1091a12dc25c881b0e1219fc17581750e7210ba0a5c5090d2a09d428786ad04361b5437587c10ce60a1c04f822f0b2616642ac855f0c2a174c0f4870d02961b7c1e7832f0a0e13ac1c882e705d61c2425b8471086d0cbe28486d50dd61f04287845b08d21c2425b86030872062c159414b8a1e14243568287013e086c21586fb04ea08bc2c885630b3a052c33183e10f42206406480df0d4a092c15d86c68297143c28486ad050e027c10d842b0df609d411785990abe174c2c985590af611dc1e983110a121b5437587c10a16115c2288203099a12c41b584e70efe0cbc19883dd00761c0c0a580f88eff1bac32782e70efe1c0c1ee87c31012105a0f4c5090d2a143c3568673050e027c10d8275045e164c2ac86150daa1bac3e084f910621b7c419866307a6141c22d846308be1c4438484b103d120ce284869508561bec13a850f0d5a19cc143809f043608bc2c985590c2a20c436f85990abe174c36a86eb0f820f84023882d0e0615143bf871105ce0dac23f8336906313e41e7882f88ca141a416c6eb0c9e0da440e86c702a6151c38884b108fe1fea40fc0df04a909d6284881e83d30bcc21b410d80a2049c0f4810d039209d2215c3bf09f60e8428785090d5a086c36a86eb0f82206c215809f013619cc33186c710521494158867f105a208c13486eb0c9e1b5441585930ab21854283845b0a921c0c40e836d0dbe0c4c273846908ca1c2438684390362115a416c1570a921c0a415c22d02d605d4384847b087120a628488278daa1bac3e088258962208e2a387108857142436a86eb0f8210ac25887111043151c363442b8a12143c356821b0daa1bac3e0881b0856207e13486c6903b0fa43e1442b86fa0efc27d822f0b22164c2cc85630ab2157c30586150ba613d428387850856116c17384370e11206e13d82850cfe12e429247ef8a121b5437587ef0f81206627c84fd0e1a1a9406f87a0902f069412941d380a207aa0b3c1fd02ce074a40ac1390235204e2f2857e8e7b095c12980c9057203cc16c873d0af9204638d81c3037e07e40388060901f1bac32785490e061d5c1ef8420901b098c136880c8eaf054c3ab480d8d4a198c405c0df04ad180e25b85248bab1c9c11645ab8c5617522b9c5730c0616aa404c13700ea0182403c2fb072d20161cb850b0a1a0bec1a1480383220bfc21d480181ba0ed23ffc4c308a11ff620083b08ff7056c27387f9841e01823fbc311035a115a3fac4c7035a114a3f9c2e70f091fb63f686730a7619aa3f8c47f09cd1fbe17883968fdb19ac2a185090ce116f603a81fb00c115362a685bd06710e2627a8389085d1fae10d827d04591fa621184308f7f0c5c23b8312890f149425284b10f7d120e2418487085d1f9e1be83a480cf0c8c033831e8fcb026c1e8822f09e60e4239cc73904591f8e265820f09c9186631485cf8c32173a3f0c4ff0582092a3d1c2630f4516fe2df83388fbf0c4422b47c5855e1f123eec27f0d551f6e2a487008fb314dc36147d785821b1a3eac0b307311f4e28785150e251f4616382548f9f152434e47cd8a7619ca3e5c20b00c11f2616482548f8f02a411d47c5847608e4054871a8f870da421047c18a161efe28683428f7b0a2c13e86768f7707140b281c68f7306a403047b785160a3c33e47b58426062c0e347b3896614923d8c4ab08711ebe10984b309cd1eb620b8421026e05723d5c1870426071a3d4c2cf04a91e9e15682388f0312cc10987808f4b151c36d47a385760b623d0c311076d1e7e30d87370f291bfe2a485470dfd1d0e3a1844c8f3b1b043ca86be8f370bd421d4799834a095a3cbc5390d8d1e56211845f08651e4e00a82e305ca0cca3c8c73908651e3e2f686090ba11e360fc878b826a01822c6c6090b191ca639485e88f13189c2f44779879a1de43bf4787830208e23c2c3bf0f070df41c8478186e6139a3bfc3f5079a0e4a3bec34d09cd1dee052823a8ef31db428347778eda0e4a3bac67904261b0a3b9c5590ee31854283476f87221db639886148ed7151c34846a986e610822f5c6190bd518de354863700291da612580f30ecf167431585788ecb094c12b813f01d116962b085a48ec711c422947618be6184a3afc5610b351d762c986270af51d6e3a685988eb3029c1cc475782b601823aac60b09e91d4e0ba822c835f059c0d747518b36141c2b0861e832712bc0c984388e9f0df427a474d8abe174a3a5c21b045d189631386248e93063c11e474786f2107239fc2570e7e06f23a2c7410c251d0e2f385f38c5617ca3a0c62b0b391cfe06b871a8e7b18642d7473b8006154c2a847398b2e1cde30485ec8e6b086411745b18ac216c2399c0c904951cc631385cc8e5f000c19c85510c2217022cac55b0b29155e1bc821709c9155600185570aa91cb636e872b8a861aca394c6270c291c9e30a87258c4e164a391c21309bd1c860c382388e3f05640a880608e3b14bc271471b8302063400a471988ea06b40e2471785ea0e5a38ac2390476029405a81810029) (q (ReplayFast.packedGroup 6 0x1c0c1b683e50656105c1cc80fb02a61fec2088475062a0eda1b5c50902961bc41f387ee86d3175428340f18a121b5437587c102961bc40a180f10cc60cac0a6c73f0e0503c6284814b0de21b1c0a4867301e21a5415780bf047503c6284814b0de21b5437587c10286143c0a6870303460f8c36f832f0d8e0524339826d07b21bec27d83bb0d5a086c40d85070c2a186c26685590aba1c342c985b9061a08bc04380f1073a0b9c191432f8a12052c37886d50dd61f04234832f05f61c220a6c14d0d8d043610d85930b5208bc116809502d605d408643458ea208ba197c5090daa1bac3e0845b08d611a43888709096210da195c3e5034710841a48396827b04f408d414b8a121b5437587c102960d1436f832f0e12193c287850d06d60eec1e683d3077e1c0c33186fb06d2011c38a82af0a460ab440e81530eae056c08c8603047a029405a80fb002a014c1db81a306a60cac0e146038e2a1c6c11b80d901090cbe25b818f065d156e0cb81a7034a1c34352850308be180a1b5c55b06d5180e10f82bb049216be3a285068afb07dc0e8455b8a121b1c1a286df0296193c36a850f04c609b435286630fd6011c11e80a5016a00540d2825704a606f406d81f905a10dae28486c7068a1b7c0a586d50dd61f0428786ad0c06116c22f84670e1a1c44258836b0c9a19fc13f86170f461c0c29284e7055e081c10b86730da60b642d7855b0afa20b433187ad012e0f7407986fb01a21a940d6873c8f47142439fc5490d8d180e28486d50dd61f0430587110962180c292461785720aec39f46038a120d1436f847f0c06141c30b855b0b5e1b1c28786ad0c9a19fc13f86d50dd61f041b584b10296142c157867309ba139c0fd8207099e152438186d305b21e8c15c873f8d4a1ba60d682528c0713ec30186fa8da7050c0a4881d0cc5193628483450dbe11fc36a86eb0f820dac3d7460b8a1220822b1c4fb06fa141c3b6838e8aa3063c11c43458a121b5437587c1068a1c2425b814b0d8e063c21c847b10450d16234834487131f0c2ac86150a0e13a427584330f1e0e421a2c3cf05d6052c28486d50dd61f041a2864f0da6193437487f7071205ac38d85630c2a15642f48551086a19cc24682af0a49158e1e78507106213f427d870d0d4a1bec0d685d287131fdc1e7873f05d6052c28486d50dd61f041a2864f0da6193437487c5047a1e9c33980870cfe0e24283883109fa13ec38686a50df606b412b825301c6039440843898c2618542b185590c1617342f483890aa11fde1e782eb0296142436a86eb0f820d1432786d30c9a1ba43e28673101a184c30a85630ab2182c2e685e90aa205ac11e87a7010e19fc1c4c391072605dc0b784eb09de13cc1bf83810fee0e22406c509079e0c64363814b0a12193c36a826d04c6198c35287150fd608f440780b5014a13e427d80150e1a1bec0d3880c8fd7142432786d50e2a1f14287850d046e1c6c06b8255010a04ec08c473f85d60c640a585090c9e1b541e787eb10321b1c41285590c2a20a40dd81b90366205413682630cc61cfc352482985d60f3c18c87eb047a052a40ac83110292096284814b055e19cc22d86d50dd61f041a286d30c9a1ba42a8816b0479154e27e86a48aa317a42e687c30866027404884ef084a109c001838d0aa20fcc2a985c18b820ce240cc7eb0476052a3f5c50908b6052c32786d5010e1fac0b582370e3606cc3e187150102156433182570c2a1a9413284fd0a0d1fae0a587eb0ab2185411c845b0a121b1c40784f9102b1c3423a8822901f14240a586c7055a148c1578429070e1b5437587c10c9e143c283826d04c6151c2a486630d4a1c4438180b5014a0db4183801506a60694029825300b6017416847eb810e116c0a585090daa1bac3e083450da6193437485cd0bd218343e18391072613ac27784f306fe0e041c487eb055a19fc0bb816f0fef124439747eb8bd2116c30680870b9a0e4427784eb09e60e4c1c4848d0a491f0e2e685e907951d3e211842e8b7b108c1be850107221d3c2e5862b0c15167606f83b6821b19fc086867287eb020c40a4275813e0fd413a43cb886613bc1c84275879609d2215c2eb0f0509d6175839283d3032412a414b8a121b1c0f485090daa1bac0a587c104ea0eec1e683d30e06198c1b48157084109d628486d50dd61f0441281e90a121b54375814b0d2a10ac37d82750f8216742c985590c2a16f422d84770a0e1dfe27c870c8b7b1bac32785470a921c44381836b07ba1f0c26e84e702a216f2301c4f909fa1c343fb86a48b3b143c28486ad04ea1fac2ce816b02ea1c24197c47d087107a628486d50dd6052c34a82750a1e1ab410d87c10dbe0cbc386883108ca184c30a85630ab2169c2c981e90d8e09f43f5822f02d6021c086867f1056208a0f4c5090daa1bac3e084b703d2108c384432f8a121b7c1e7814b0d2a10ac37d832f0d8e142436a86eb04ea1f0432784cd0a0e151c2a4845b0e221c0c258836d09ba139c26482170e3e0184204841c899b143c28486ad04fa1b54375821b0f82184c30a85630ab2169c2c987eb045e05ac0438829021a19fc0ba870908e210e2086c2b102190cbe28486df04ea143c35684e909d613f435286c7065e116c0f4847109990cbe284842b0df61b5437587c10c9e0cbc2348709096e10e40d681830322) (ReplayFast.packedGroup 6 0x88c2138570844b08941c0857090130dcc3b24805884a10ba3fdc4ef089917f62e084270e75127e14182890d090ce624f83390bf91fde1bf838c8fdf0f5c36b47e985be0b6c1c647e1807a03e23dfc4c70e151ed63738013001200442fb45db8daa176a371c63d09621b0a370c36d08391b5625584b70da31b8c0098009002200522edc7050dc212c400980090bb51b3610d86308d9713f434046c9815202ec31b46b1855e19aa343c0030b090bbe1c882ef0005185e179861688df0bcc23784368c7b1adc31e467b864610cc336c7890b6d191e2e88737086519162d585788c870bac2194641884611322edc0110bb518f60098011001217b2318c09b045d18be02481dc8c5b168c2e183a68c4f10ec21c834d060513fe27f82488c4704e404180ec8c430de427346118a2e004a2cfc2190c1208bc392859e8c1f0d341ce460d821604041ed80ec8c13086412545ff843209220bec54b0e76160c2e0849702f9133e28284ce802b191c00a45f78c9618222f6c63b0bfd179631885f68bc718b42f645db8c8a17922d6c64f0bc50dee31785da86bf19042d6435786be0dea1a1c64306850b9601c82e4835f00dc0d7431786be0c5a189c35f06250c561af8314861f0d5c16e830e868718f41a1401380260d0a004c009068500460088342802b1b3400a46098da200522ffc6b1002917de34380148bdb19b400a45e58d9600522f1c6d50029176e33d80148b5b1b2400a42e585ca005219dc33b00290b8e17180148b1716b42c5456b8b5a15aa19cc5e3067101662f180588ad3178c2b445878c22161a2dfc6230b7d000e31180028adb18842b645b38c4217fa2c7c5b30b1d15c631385708b53189c2d445c38bca176a2ddc5e50b7516e630485f68aeb18242dc44f58c1e13d22b8c60d09e90ce62e1833880b315d402c456d8ada01622b1c57100b1153e1df8562890f0b8c24344cf8782153a260c47f0bd90ffe22f87e886f70b943df4367843e1f821b0c47b0f69067e018819e834300c40d0435986b6130201fc35907fd00b6016803e861f00cc187435586aa0d9a06ac02f01a90d761b0880886070b8c18141fd86ba0dea074c03501d103b601a80ec81cf00d407340eb806a03aa0d7c1fd035d103e1b0840e86030b8c180430585c60c12183c2e3060d10461b08410862f0b9418b431385ca0c4a1b1c363099d0c5617283148fd7108c22547cb880e106a315c31108a1153e1be80d10749000e2a780028c37186c39b84348b4f18ac2d3478d80ea1e323e2c2110f951f0e07182548f83101c3dcc37307ba105a3aac62b0ea91eb610a820d00c11e8e10880608f1f010408445cd81ca09522cdc507068b187c30a85b30c4e166c2e68345045d1e2e26584e28eff037c1d9477388d2141a2b9c4af031610fa161c2c30ae601622a9c4f70aa51a6e27d84fd0d351db625a84e286130b8c184476588e6131c2724757880e0f741da473385721cca1c5c4ef071610ca3a8c0d907691d3e29986c68e97095412980db0f711cfe01280c68e7b13dc3bf471b808e042a38ac2cd059e0182388c0df02111c262d586128de314fc36146eb808601ea369c47b0d4b128c21c464d8a821af230cc37d074d185e23c84368c171a9c28a86c68c0705fc0e781e48bdb085c02281c48097012c0aa81288a9718842a580028bd3097c34c45d581920e9a2e2c76d0719164e26384508b0308bc3ad838e8aff0a3c363456f8b8a0ce2245c48b09c9157e10d827d045d157610c824c8ab70254143822e8ab3095c12a82010f1513a61be83bd05d60e443c7842e89ab0a243a544b9832e095a227c2eb0e9d0d16279838e865f148430c838e86570344282824a846f0c3422641a3834a1d92086c449097e138a078c5090dd61b540a586f10f82143c356832b0cc61e8c38180f10e1212dc17d8805086e10f4292839d07760f6422d816b04f608dc37d869504d613ec10d836881e314243d187030656198c37586d502961bc43e0850f0d5a03c434a881b089e068c1cc83bb07c60f6436f86fb04d60cbc27d87730219068e284864f02961bc404383450fde1bac36a832b089e14943e087a30e06068c08f80f1072e0bf406180810a1a0d2420b813708220edc18a830b05ce1b7c34a850f0d5a206c10d866304d60f5c197822f0b26165c2ac855d0b6e18542f6831f0a0e13a4217843309aa05d4388867f08ea1eba1a2c50901e21a5428786ad0daa1bac3e0881b04361e8c381832b0cc6052c37883bb07c60f6436f86fb04d60cbc27d8344889f142428786ad0daa1bac3e080f10d2a206c10d87a30e060cac331814b0de212c425c834d0e2219fc1cb817507760f6437d846704d613ec1b440f18a121e8c381832b0dd6142c36a814b0de21f04327850f0c161c44258836d0a4a0abc15680f1072e0e640d187ad05fa02b411b805d00ea00540e884e709c605a422784ce81e314240a586f10f461c0c36a86eb0f82182c38884b10656198c363826d06da03c428786ad0c9e0eec1f183d90dbe1bec189832f09f6141c30a861d0ab2157c2f4857f0ab60e74173823d02d61e54386847508ae06c4273455b84da193c36a8087015a0304079801501920344352855b04ad15862b08580899b15bc02c432b8a120cac363436b88461122195c509104e0dac28486eb0daa052c37887c10c9e14342a385490e22))) (q (q (ReplayFast.packedGroup 6 0x1a8a0a6c7d309d613b40d688a9116613ec0a684590d721aec36286310b3222843a686b307a21afc45e876288b306b422c875a88a7150c229475b917222843b185430eb51fbe1e987ee88b3150c26384538a8e1c3a1abc45906ae114a0a6c8b311521f4c0a686c5114622f626386f0914706b422984750de1053645c88a30a86053420383d9076a032427686dd07ae22f41178599102603cc0a1841a917b0f6445dc087073122e627d85430df122de23a88b5898e1152459c8a909ee1b1c2a187129163151c35d48a989ee03c23e9c4f70fa6224e449857e893f089c454849f051e1a9a454c8a90d891f4e27b88930fa50a1e14388af851a09f433447d38a361b1c13e87d30d5922b623a887e915715243604893844e142428a88930d8a127c35348a984fa1aaa453c549114b150436242878d4e0a1c33546ff8a8a1b0a37ac4f909f61bd20a6c14d0dfe1932451c1ad11430c4423b8456829b053437f87cf8a121b1237fc4f90dfe1f3c2a486fc8f9f13f43e7814d0feb11d43fa489f8a121be244ec1a900c1053627b814c85ff0f7420f42fb85fe0bec1a1c3431137004400982e291330204061489788e6164a44ac2f7073d224e147827d0fa61aaa371c6c3094a1b8a01cc03500720eda3adc4eb09da1c1c377875b0db900de01a803704a121fe263845287a30f4443f445d8a221ed2092c45d02490ba622e82e8890f117424347f988ba1fe2004c45d0011004622e801080271174009478d88ba1e3238ac45d0e291d2e22e874a8f5b11743d6455988ba1562030c45d00c11c7e22e871e91231edc36282990cf1223e42f8671051e19aa2bfc57f0e251d6e1e886310eb621fa43ac397004e0e623e2c30b06451e8e132832a805300a41824743831a1d0a2cfc0d10b3d1d7618683a28e8702d412046e7831e1ec235bc0d704ad117635b845d09fe1b9a39cc18704810b0610f82c08c3708d413d85248c230f3c175861b0a0d180e211830d0e86113a03fc07f049913fe29d80f0897721d42cb445d8a861ada13cc18302fe12ea12dc45d02ea1ce2127c21904b608b2123c24f09da091a0fcc75d01e5073e1be80d1074d04960e78519054a0494308827900a2044c00687c50c05049600684ff111e1e340fc812502761e8a092c2a5024913fe28c84fe911f1464152860309ff014430842c1858213fa26fc5410d450d2e272834b09bd223618a83b890eb1cdc1ff485d88d2215e17583cf10ad181602c860490b3126443a41ff827e094c0b481ff05a1214625684a30f691d9e3b3824a906712d425387b486e309941b8459f84ba167a2adc26b0ab50ba623a885085b70b6c17443718a0a0dc2413c501104d16be16f85ae8ab321c42ac41a3801a068a36ac25f10b1074e25a81d28ab7086c2ad444f88c2113a30bc4ad0c2d130e23984c2895312a436a45a58a2e21721abc03906ad0c5e01c8316862b00e418a44f58656169427a439188460df418683bd05d61134419839091171d542f34889816a221e0c6823c81db214c076488589220d62441c2ed02f210ca433c7c70f0e219c2d641fd869207f2413c5ab0be6209c1d34881835a21ea43fc09b05d60e42196c3b9065a0ed243ec47d086d21ee2388456862700e418942c583520b14129445d82ea125422e464188c219020d1c00f034521e607183b88c871184211864290ef0a9408a8126846f1184211823685d30ba4176872e827f095c09f825290eb0bac2e7487386fa0fec04b832e8bd7170c2f745cf8a4218a42e785eb102121c601a803704ad21be0d482cd04a521b60c481c68ff71fec1d3486b835a095a074c16d0e75020e04180e890d306440e3486781760634120445d88461174218486585560902431c3c10d75218602381c6827301140e340e9827203a2038c1bf00e2070a42fc29b051a1b1242ec50f0a321ed242dc1ff040205a242cc21909fa0da2354c3e30d51215e1c884ef085d13c627684f110ae141a0f7c1ef0d4d212e27e825f04320a5c42545fd81fe095a212c4250bf9215e394843090ab036c0844853821604cc0834851835a0714085810702661fe20f7c5430a761aac28486ac83db07bc0f6844a909f08b42788432909b05c439d484b82ea0da23c2c2eb0f09130e261862a9093130c22941d38426074a236c46d0b25211e23f84e4908b0ffc421c7290a0d21060228330907f184c418483d8c4a148241dc56101ed177618683a88b430b9c1cb45038a0603441e3830d0bba0e9c27984ef049a168422645dd8a0617742ec85a50b720934278844c907313cc1d34099811a0264001483781660e7a336c42f0cda0c7a41ac731071920ce2dc85d0905b007c01281c28f4f061c3d3482b86fa0e8a414c0b10475209e2778448904b17cc22441fb89ce13740fd83628b3f026c2cf482382ea08d2410c137082119161d2864501e5121e2558487086d20760c681810c6d1ec623d87b090370a3c1418682830b0a0c0c248198eb608ba407c32b101e133a3fcc2170ff120560c3829f04711f9639287310fc9039e09980e68b4316e42d0476d872e0e6401383048b5f0e0c1c2872e86e303441e485af049d085610a83710ed91b2620383b0830b09ec1478293052a1a0c33b866904720614364823a902310bc277838c901f170c2d1437b8cca1f1c1bd478387821e0a404c8090d8120361c083908447) (ReplayFast.packedGroup 6 0x141c30a87310c2617cc1bc806306fa0e8436786e50c920e1c07780990b0a13340cf80cf06360e9443b83eb083d026604c82ee8403116c22f87bf0aad075e229864b10de1be43e987db0c96205201ac5430ce20a84155867d0d461aac22987db043e13f41e9867103d200d437c837d01a20cac2d187410b86184c29783a6806b1a8c355821f09fa192c01a84070a26144429587b510321b8442887b90e3e1c1c36e82010a2e075a2c9c5430ce21f1c0c682388a5f141c27a845b0616110c2c9870a874b0ff429783a50b56184c283845b0aad21de23f855683af141c30a81d7115a1c2a01ac513006a117240cc6e106da1e342714815880e1c7c3a347eb8522205433f47e7819222e2394c4690a0e1ca442b41e983d214ec3d5c5430eaf052c38942d389e20da20f4c2d303d1145e22d845f08d2145c385451f85761a8a0f4c8190a3e151c0f4457b8346063c193823c863712fc26387eb0e1507a62a1870f10ee13ec1e085130a221ed43ab8671012e07a443285790af6204c2d587310c3a18643c1850706160c6c36e86170e0e225c22f870a8eaf150c43b83c105721f6c294c5110a261ed438784fb0c961d5c1fe85290816095406487e70b56184c283845b0f5507a615c81e890ef150c351854305761f7228fc3d31032147a40dc37f071d206629d814a8a3f150c37c85470a86144c28887b505721c3c3ed8407006a14c433884c70a3e1c2c06484f910ca204c30e88310a0e1b7422f86170e0d1f7628487b38a2a1aaa3d5c7f9069507e606881f8806b101c2988757098e00d428f475786da14c420e84cb0e3d147e20387571119049e28f839280a3049c02885a4827321dc0288138852b0a5446a477b8f660a4c3ee4669814205cc11a45c785e6171a308c47f0f55178e3bd87870bc6184405888188bc719a42f1881a91ab0a3434947f787e21fda3d5c0470f55234e412861291a30bd423e818f08750d0e43a839705e20d0a455c50b0a1a22aa467c21f0655171e256843e8adb15b42e38354919b12b421b483981a21d042d588390655231e2f98197046d1e6e23e879a8f7711fc3fc87ba912b02dc44a48ab85f60e5a438c8a902412076232845f0db106360c688c6806700cc018844c8b17162c3034767892e10ba130c2610ece219240cc81d0481184615488288c0711a43084425852610922eac5010c05075e23081d689eb141427a432190e20c82212c2950ba90b86170842489db0014276460388c2180a1b4c14d06d1087610e8818829f00140a747bd801a1ef22cfc5050b3d0e4628083909067140445542378a0208da304c14d0c1117fe0a685fe8cbb02c432e44b3896620ca428c4ab10a122a61a788a88127024c465c21d045d232601a80e500c121960a4809701e5175614185530f662194334442b86fa10ac2e584b9861a16ac2ea84b88c57086431845178c561b72193c67101520c9a09cc5170021044623f87f9027206a40df40e181c20444042413988fe1fe409c80608b5306940df41d785d6108c2d4878904e6113c0eb84328c83098c35144b98be612e4320465d81461972463c1810bed21960c3886491570df41de875c872311841c845e3831a178a193c3270ce10dee1368660830b09ec14982951156061411c8025102a1e1c1bd45c9895e139a071c0e307690c9e05d85f6864304fc3fc81bc861f0c841938465061d1386255847b09c115ae2b585c8918b09ac32a48c387021d523b1c1ad0ec5219605888649033024c40c880c9183029411e48b188d2120a455c27b04750dae22f836a8e871e1c3bd87430bd92036049880c8f8b070c22b803b0f89045e154811690f7029c43d47b38cfa0a0c33b42b185621eca1d9c0dd076522a6011830488b302bc22c4117822e048a3cfc83105d61e7a450c0b90731227605280d7020d21ee05b85ec90370a8c11c480181be041c082806f0ab11ef60bf81bd04160844030453d850209f433340158a7a00523dbc0050082053c1058189035206f2381c5390a761af237ec0030b0a067a37ac181031a17b20a7c041015e053a0aac04302aa04020a7c101029e22a201bc037113a0942379c28d0cc91a8605280b50bd91a7634e86c70a721af234fc6b3062611a443d86be8d3b152429d87028cbb02bc2f2465b8f6e1a4c14986748c6b1ef4341827f0ce9154e40d849f0d25137e0d6847508ad0d5e05180af0bed05360a684f909fa0d5c37a873d0cba1a7c26f88a10df9137e1ab84f911550d5e27e814d0aa6137c1ab869b0ca618d434e865b0d411a761ef8407098e11d445685570a62080440080608cb713f41ab85470d310d5e0d683571016154c0d688ad029a197c0a685470ca90d5e2a984fb06ae196c37b4357835a131c1ab465b89f622c226fc4fd0cb61a7437984de917f0c8c033802c8de714242a9465b829a196c27d88bf0d761524379465b8cb6152432a47db8a861f6a2a9c4f709f61bec0a686630aa622fe06f886a917b010408548b9835a0942391c4750e4506ae0d580608fab0f6c3ea48b385e610ea454c15500c1228e12a852d07691c663fc87189143037c1ef840707691f4e03087150b991e3e43887150e951d6e15c84bf07fa14c2276c0410f1e041c3c680250379116605185ec829b09ac0a684f90d821164275c5430e1511660a685090e7905360a6855309fa1a6428483d18a86)) (q (ReplayFast.packedGroup 6 0x65413d846d0d0a0094043816b0072003c0c1817f0d7e05940f184a90caa030c08f845b029a09ac11a87250c2a077c28382b707921b1c13086ba856f165c39b87d9088a11d436041e388da00e40bf81950d7a12a432a846d0d0a09ac32a816508b611b4342819504f60534043816b046a1c9430a83d50a0d059623686850072060c35f817f02ca065413d814d010e05ac15b841307fe08d4392861503c602cc32a853907aa1b1c28385450a521b0a1ffc68504d61954059869d0a2a0aca15bc46d0d0a00e40c1817f02ca065413d8025010e05ac1ff85f10ebe08d4119826b0436195435380b30a1e0ada1ffc6bd001e0ffc254c0b303c7078c15b43ff8d0a1afc13d814d010e1954061826b023e08d43928615065a1acc1ff83c90d76145c17387df0f390ffe28384670d521b0a196c3d70ee5077e1dd83e30a0e11a4359403988da1a1401285ed014e1954135819508da00942f680ab0072077c0f1c50f0565077e01c846d0d0a021c0ca827b02d608d439286150b2e1cdc0538655010205340c581e3054e1afc353821b07a21acc0ef86bd0a720f54363850708be119c36086c3098e1c8a0efc6bf07c60e5c173879d08ee1e8435d83c90a0e119c3c086c2807311b43428087032a09ec0b582350e4a185405580a70caa053436282b70a82062c0ef86bd0d7e14fc36180390e9d065625486c7032a11b434285530d7e14b4361814d004a021c0b586390d6a231405380b30bda19ac12f815f02ca05fc34c86790f1e1fd428a82970f32130436086a70192037c359821b0d7608cc1e2830d0b22165c2d58737074e0ffc3ce83850706124416d419588da1a142a986bf0a5a1b0c012808702d612a4363832d0cf206540b280f1112208d42cb87370aad14a622d845f10fe1b02196c4a90d8e15e432a846d0d0a154c35f852d0d860534043816b042614a411a87250c2a00e435e85410a5500e601c86bb0792141c22f8809065912a629684a88af311b434285530d7e14b43618025010e05ac05380b30bda19ac0b2817f0cf20a5c11a85970e6e155c36384a9895214ba2abc5270aae22b4360455787fe126429545538a5a11b43428025010e05ac2a9818b030619e42f680a7015619543358297118a08d439286150d8605342bc86bd09521b143a780390d760f24283832d0aae1c5a2bcc6c30a82121c362455787c619322a9c52d08f61b0a297c5330d8914b629f85370a5703c4362452988da1a14012817f0bda02ac447850f050d145e1ec839686830cf41a084bc8953149428686e288db02b437a44458b421e52218c3c50a0d107e29f86c487a311a41d2c26b07ae0da21d1c1a50f790d6e23d85c8865b1acc189846508d21b0423686be81db03b4083431b82b61a7216ec4fb061a11942264099878a13e404c823683570d6c3028358830b0b7416f83a680730f6420383b50072061413087c1082e04cc18a8379035622b216cc4ad09cd09861ec87ca849f0bec4664225835a22da0fcc183037d074e0ba824e830b0f64364414b83f21cd2067c179109900d629d81d3006a033c34a814b0afd033e29d81d3006a033c35682830ead033e0e9853b019e19cc3f58034819f14ec0e980cf03a614ec01a81850e25088e3d3867684131e9c33241ed83da1bcc33a41ed85220a2c33341d38a76052c01a85150a2614442a9877b0a861aac3da8035050219c413d818703a6114a0f4c5070e8a1e8a0ddc5430c9503e60a683d308d20bac28387e50c2900d629d80350f55033e157886681331d84283403584da00d2032c3770fe100d601a853b02961f6a01ac5470a76052c01a854304c21c3c32585130a221f743da831b0df2019438580990a5a082204cc4c709f60df41e98097029214c41fe87e70c8901962a186f906da1b3c3728649070e03bc03287070c2e1b741f588310c2616ac0dd841680cb13ec1be83d3012e05240f4842308be141c309861f0c2a17cc2d885610e62088c11282d910ca03e404c806503da033c266431b8a86144c28887b50c96101c10485430e16101c1e987c10dba0c54418861f0ac2219406483b885ff0ee4196831484c3151c01a853b04c2052c2a1869b07a607a437c84530d460344432857910261d040e5861d048e0c2c283819708b6111445a870a84c314ec0a5826085df05d41b4426184c2150c3874261806a14541e884070a220f4c0f484fd0a86192c355821f04c2032428983b9076a1ed41ee831504130db42638475069614c43c6841c806b09b401a42018432086c34b41d78952176c25287048397141441c40358a76052c01a85430ce21f6c34981d708a6026c0a682010c6216442cc87250b561d3430a83d30a0e116c32582090dba0dcc3f1871f03961be41be878305ce10741fe840b074601841858840841320c4234870b0e0e131c3b1420184361f720ebc693029a07a4351862b0b3e164439286f90e8218542ff819707a6141c229845b0c9622b438588310dba0dcc0e587e30e3d072e1b9840705fd06ee1fe8832809304b401f403588a6164c01a8543048603bc33883d305421aac155867d03ae0e840d18327047a063403e816b0af61c1c27d886f0c9613443ed871f0a520b3c38a87f906f20804283861f0c2a163c18d82ef0412072c0ed81d9091a012431081bb00f50c6e3c48379084e10c43a3848d0e390bbe27d83d30402) (ReplayFast.packedGroup 6 0x3c4040833b09fe06cc00a86b90bb6142c28680f1010211bc35983cf0a1e1a9c061816b0316063c23886790d0a10dc142821b069208041b4846b0d86139c24385390c4206c4159857b02a20bca100c25f04021a620d9c4ff002a1ae428786a70a16143407880810676176c061816b0a12062c0c782310cf21a14359828504360f3c23286d5074a1a6432a80d704ae09540d881b3024e10dc29b834909c21b0a2a8c05d062a138a19cc6750671153633a8630825719d409545238cea1cba266c6750ad90b8633a82e0899319d42d742c38cea0b0a25bc6750a9912ae33a85be887b19d42b7440d8cea133202cc67500b10dbe33a856282fb19d40be42fb80b60dbc20e842107be1042179c409083909e61b6842084630bcc43e42018b2606b42e98312818703c429d87b10fb1020629d863c802b142c28682fb010210dc21d8803096e12ac13c818f00220e7400a80c28103142c28682fb08f6020421e84b70a4600440098009073a00542a880c381860474206408188f611c40c881830366063c04080ef0cbd020628484c90a16143417d80f111560e741dd80810a6e1a42040c16b010e116c287840d0cde047413580c30a0e020430f82570ebe0804118466f8a16143417d85db087a06440c1865f88f603c400a85370cbd0056285850d05f603c4455839d07ca029c00a45db81e2143428584290d2d1036206850b0a1a0bec1ce84290bb610f421b802508f6060c33786d101560cea34bc5370bb5135e26b8696888f16ac3a084fd07a60df40688755074e111c12646a988f6064a34fc6130b811a76073823c86bb0d7420b4697881614c222ac18f118106d627281b508a91a360c786a48d0f0db420b4077883601dc20b44b986e6139a215c1a70d0d0cce19a8333069200221e3c50109710976280842a832b0f1c0ca414b84ba052a33bc5010ced192e01886fc849f0cf412745c38a021d722b9c5010b8502662308098884b0f8432541d38516074a20cc51b08490d0e1f18342882711ec2b943e787ce2252207c413081d00e620c8038883b107401c441b883600e220bc41700711086210803882b7056c01c415182a200e20a9c153007110062008038882b105401c43d987b200e21efc3df00710f761ee803887d30fa401c436f86de00e21bcc37900710dd61ba803886e70dcc01c4409881200e2205c40b0071101620280388807100c01c4407880e00e21b6c36d0071055e0ab803882b3056401c43e587ca00e21f1c3e300710d0e285850d06851a1e188845085eb0f9c17a46778b4a1c242e146758d6a150c29d80f10dc919ce14b87528ce30f5c41745a5878a1d722a9c0bd0b4a0bf41ce43398aa60ce2332c26b04d21952108c21b06d1082e108820b00c1193e23f88608c4b059c0f345218c4a0a741fd8520873711ec31341c3834e070a112c2250aae011c18940398c9e00e217ac2f5008e1e6c0c181910c2e029c1cd41bb853212640dd464f8d7a146c3ed464d87f62162325c31101b116863b7850686cf11d422a42c185a610d41dd85a081970b041b381a101961a1a01cc0390e01186e30f875f0c35191e14b88228c8b06b40e1463b81b60182318c80d01420b82315c0b9098117ae18685010c3217ac22742f78b5617cc3fd4005800a0bda314c0050f75044600281108aaf00142ab42e9800a0ba2310c0050ff10b8e00282e28c2f00143c9433b800a0cea302c0050f1917fe00287148bbb00143a545c9800a1eb21aec00506b9018600280608b870f1441745c187a6141a28bc2850a2d16562a185f70a7614242d644598a8617da1bbc47f06ee2102220c29b0e6908ce1fd809f05360cbc11985950c521482197c4f3065d049e22081268387070c22c42ff88820bfa112c22508b116c63ff84588b4722e422c459f8dd211622c9c88108b115fe3e2845889bf137c22c457b8d3e11622bcc72308b1155e38c84588993110439e44c790d611620fdc44103f50ba617484588987130c22c44bb90921162237c46f08b112063b28458834f069c22c43118622116223bc4c908b106b60d6845888eb11d422c447188e21162239c47708b1115e2398458835f11040d7445588aa1162228c45708b10fc6228845886c7131c22c431788820c5a18ac44106c5081622084808017110418a4005800a002a0ddc21904be1d4c0ba84ba800b1424002400d87e2206a005c1bb0c750016327800d000a002c29d85ec824f08141b140f987a6026c0a6832d01f20bac30a8731024e1ca22a9c0cf0b8114a61f087108513086c144822c89e309ac23484f107a1145e10d817507a113ae020886883f306940fc44c187b60e6222cc6c109d61424386853b0d81103629b80f08707128c2568008832b099427c8465061a0652045c08b1195048e24f8891024a116415281250252048c02781150bd9070e023847703850d3e1d887fd081a1a7209ec3ef02790c26011834f06110b6e0a6821b0ea9036606c83b682570e141c185af05b61d9a06ac24d049204ac06a44a9815a0e62073c0fb0102039a236c4bf10490bde17b82f111351116222826904c61a02222c5e90d090ffe0a684fb0d190eae1458822856f09ec11682350436025435382a90cd509861fe85dc83c70eac18941df8c8e1e120cac0d10b56072c413875b075105fe3c8823282cb086c0ba8285045900e638180f0801f)))) (q (q (q (ReplayFast.packedGroup 6 0x118c2b741098a7619fa083c373082d03fe239842a81c3150c33e40db82ae1b02067c47d038d02de2478497067101ee43a8899073101c61e0849910e5018e099841c80b711fc070404d8a9201c40ad804300b60134031853b0d2a00b4345837d0d1e0e842a38691044a18841bc83170a02108c03d830906ee1a241de8461061a1b8405b810101920e9c2f585d9091a16e408640b7805a021c07f802107221e642f281970d6d018e02685490b7e018c07d807101b602dc06783e50841033e1ba8204816f01c406785bf016e029c2f281a5038a085c3b540db819e018c06d85570ed5018e067854907ca018c2ac8108819f010c038c78f052501362a380710322010400384290a921a4438080cf009a036c0a98101004e0a4c21f82cf09ad01c629d807081c3011c1f4836e80e3152434a8071034a179406b87a90f1e010c0ad8155023a151c34883790c420d84070805700f5038621486910e02188416c40718d2a10a435b85e500e2151c3804071830601c43c740cf89d607e42f2404d8c42074427585e4805b00b4026852701be0f7c40581a9035a018c2ac80610dfa0504005877e80c7010c0ad8108809b207c293402d8a9200ae29380df098e207c29380e107be150436280370a4e03841ef802b010e07b406f8799009a17b405b86b902321a140a680cf03ee150436282b907761acc057866b004a008402086af0c7203bc17582750ef2172c2e885a70e6e113c3ca8545091a05d411485390cf21dd436381eb03ce0a9c0de85ff03921a9c0cb8063005a09c2070c52701be1e6402685ed019e207c27681ad00161672016c10f0059033e020852900560f8401280df103e13b430281350352193c03086c30a8a056a026c52701be013402383e11146148a026c52702321a1401580a70d72028c33585d3035a06a40cb87c300fa1abc31c80df01de1acc005859d07720eec1ef814100c207dc03185410d8a00b401bc0150d7d00b60a682eb04ea108c2e585d10be615d439b844b0f2a10bc4418545090605d40b880cf0aaa000c2fd85b50ace06c4016830e8057037c3cc802b0bda174c3e18801035206b41f0800b01c100ae06f8041020e0f7c015805d00be00dc16687968057037c0a7866b01be010408383db0d720464342809f07c20f7c08081ed1016207c2ac81ad0c0a0c6c03581f70f9200ac275847b0dfd00ae353821b0d721acc35f842305d605fc0b58175005619e402683008233037c3cc84c704ae095435081a910020f8400580e1111217b2070c80107be037c070808510f204ec1f781b30f9204620f6c27b03da1d0c0f680df0d0a0824353881f0f920b1416386c700c2010c18d8702841307b406f879904de0a14143867906be1edc2f641ed84f6037c3cc81ed04de09f4140828304fe082429e863506be1edc2f24209844620a410442238cfa0c9c39c41ed81be07b4148853b09a61f2411184190d550a4606f879905221a0c31a88af06be1edc31b429181be1f24148828d052714ec34a429181be207c16382c500c2010c3e4831b02021f3406f87990a7616b20aac6670cba05520f6c27b01be1e640ea828b05220a4c2f1863503da0b143e8865d02aa01822f1c0df0bc6095429d86ab05921c4a026c33f069a013431245278dbe149c35d46df8d7614ec37d46d980860182293c543113d118e0fa864a86bf202c0d480e086a31acc1a886b30a4e150c07886dc86a314ec36f4251808221b20fbc45b08c6119422f86db0d661b640e881f704a20d7c0c884eb0c42036c1a881010a92054a1a8c0270a7610fc36f85130705094623284630db6117c36c845b03ee0d84359800701ae14ec36f87a90f1e188412880a30a92056c1a84251820215240ad41f780861e3c36f853b0d6507460d2818302d207e40fb86210426036c12882c70d4a0742102c37904091c0e084853907bd1c06348847b0d1d1bf602383e902111bce37780b70bed11be1ec846e8dd3056c0a980608567075415946e5823e0572370c15b08411b4629d80f108a51b2620e841b06e60faa208c41108391b061f2841a8d7b0f8c1b984208d6b0cf41b6841d02821042356c3e50eb11a5e1f4871a8ceb0dcc26e466f85461a9a19dc0ad01820cea2c9c175093213c21a8c379008601ec273835100ad0c0e1b683028abb05342ae44e186e6055c2704345812a0a6c0a683fb07a60d142e044d38b261b1a0d5c30d08460bac30986150c3a16ac2f987890b7620cc30c82370892113c033831f025a07d424184d30355197e23f8373066d148e29480df0636156221ec49b0922148a1fcc3cf08d20bac2178857086a20142778427003a02441c6855507e60fe421e44bb88ea06b425d46318e621e241c6839306fe0e0404e838b0a4705bc29145db8e621e2440845bf8a9216be1f2839881c3035c051815501c201822d6c0af014616b22c9c54301e21c4a2bdc1750da915be2328573061a234a2b6c0db020110de0ac8060869310dc1a484dc8ac70dcc270c3e90841130635c84b98942150c07886ee85db05dc1768432894314ec35c4487830e06b423a8213037d11be20383b088d70d8c2bc440f87ba105a1d2c5c909c50dbe1b98334868f0de401c423188fe12e2100c29b029506ce1f7840e83630d1c25040ed89821d6407640c38e760dba00ac0c30362060c00a41b18322030a00ac50b0a1a) (ReplayFast.packedGroup 6 0xba62e0809b0c350b6e22f84f910890aa6211846105d619b212ec2f50d65023604686ba8467150c330420b81360f041be832f0b01081629d84d283cb08243784189841606240f241d5829a1b2a05fc0bf0fd906c618682f682ff06c41fc4157877e097208bc373090103fe0ba8232814305d4269853b0d86028404f8297022e055c1dd83cd077e0dcc35d822108fe011c07f8219066e117c21182e702fd055e29d809f052e045c0a6804702ae191c2cc87250e9a1854283845f0a7203fc1f4865f0fe61aea0abc11d070e089c12f869904420e8429c804707d2016c18b81ad0c8a0ba435b873e822f05d43598469079e042c34c82210742075418981948143134c29d86c30fda02841e683cf040902862698539014103fe1f0804708fe130c18880ff069e0cca050c7ed0a761b0c1a48175029a03bc0ab84e10d6611a417580a10a0e097c34c822107420df41898195086607542f3808705b61a9c15481170dc614920cac42309bd028617584690c721abc0ba86150c3a1cc43c485bb101a190c0ca83cb0866123405084270a4a000c13d8567021622fc34c830b09bd0d2629d852e8683055c3f640b381661fb2085c4690af50416374810b020a010c31d43398cc21be446786aa864f117c233836304490c960d1830f815a03042ca40ff88e6011c07f84250c2d0c2605a88bc819b0db41764089819a022407942d986da0b62181c213046104261cb8875060a0cf41b6868710421082038c29d00e1034e06981088467126411943018cc200d437742f58cae00d436b4201812a0802008c01300210bbe363853f0f9d07a627e826503d109c62a3852c84a3117c23382e5044902461c08091071d077e138823880230044004859483ab0bac0ef41398a3204e2070c25101c100a60ea802885db0e94070413982720382172c48701c10b7e23580e085af1aa4070420b8416038216ac57901c10b1e0ea8340858b0e8c07042c186b6038215fc72101c10ad620980e080a3014407042b185620382156c61101c10aae0ea865a854f07544484125824a0382152c4b301c10a7e3d380e085271724070429183aa15f2025c04b01c10a1e1b080e0850b1ebc07041e183c20382106c20d01c1015e0ea80568507075425e404f809e0382029c1d500a501560ea805483cf079c070428183aa0ad213fc4a701c109f625a80e084eb0a9c0704271853e03820c4c18901c1084e10980e0830f061c070426f854a0382125c2ab01c107c610f82bf049207c4139414186fa0efc27e82650282111c27a86130886141a11bc14d04d6156c39385c084530f9445042258da21b0a0e6c1cd01c1088e23e82f483cb07940704221805a1a6210ac2bb0fad0826335820589c21aca0f5c2ad01c1077628486630a7619520edc18f1165076619b83dd062d07262568348838b085407041b3894a12c40404199895e03820c9c239001e08ea033c0670d25062e27c836a80b30dcc02c418584da19441318163809a1a020a0c37d01a20cac1e0862c825b004c004801105c904360c980e0811b196401a86ec80d3062c07040678a861a1202cc6e9007100f604683f705c100ce2ad81ee803318742dd861f0ac200f4192806901ed000618683c5084613e42348033000205dc0f582050cf605042f385f10032098c2f9858f021a08dc22485470b0e07d429d82d50c0207640ee848506b100ce18683c5084613e42348033040a10cc0a085e70be217bc131826d0be6163c2dd81b3117e08dc224854702c615940cc853b05aa076c2d9888480670c341e2842309f211a40b78059006617642d585750c2615cc131826d0365016618683c50a92108c23485f50bf217cc3c485bb0c2610bc18f80670ae6151c24d826d06aa15ac45f403382de0c341e2842309f211a411b844903ea00cc03385b70b761e2430e88b10ae6151c29d826306b2162c0864033846e0c3423484f9084611240fa816f078a152401982630a0e18540e28789092a10ba019c30d09f211240fa8033078a04340e4858905be061402c812d0b85071618683c5084613e423486130c2a18742d585f30f1216ec0198449085e0c7c458849b099207142664205878a13e416b814083f3142c286808101e107ce21186130be600cc29d81aa83db0f641d841eb88d20bb20e4c4f9061a11240fa8033021a192c2c4838500b207161d3812d0b4906ce08688bf0ad216220d8c49b09221cc423482eb0fd218c20d0c37f07e60e320cfc151086d04f61b9830281ab15dc06a40db801e0e72014c0290d661ae406d834280531ae40148685055e1f1c37a8238805300a418c80150a1e199401b80db8a7203c201bc0b301b6055c1f286ad027a21c441b402981c200a40cf80370caa02cc2d7403781c200a41578685055200dc353419f855e1a1415486a704f6067c32a80378a2e00da0cfc21b0faa1aec1e180150d7e11a4177419582ea10d2014c3190a1e005435386bf08d2065434280bf005214920cac6bf01c20a140b285970e6e1afc07081750a4a123416040e181c219e2095c4ef025505561ec8398829f0f8c38b4109857a092a070c10901c1033e02380ce8237001c08d41098a1204220a0c45f10861e52014c39d0c1e00a411f413b8e82097c10c80d1065606542ae81f3034101fe110807e82330884461410f86f21072086c449089a07d40cf40998132)) (q (ReplayFast.packedGroup 6 0x134a0dcc50103e506ae28081aa836f0a7432641b5879e1ca20d9c3c903d106c628081b0835f14042b741a788ea06d20cfc3d709e1048e091888e82df087c0b740d38a0a034a02cc3e900b106261358344830b0ef42f5414b89f219c207cc26b01f1039609880e4827711ec0e840cf831e033a09cc47b0d19049610982c080cb085c03240cb8852032a08bc4790b8d03060608886822b09b408a402987ae00a2089c0ab0d89042623e81da81d3064c00780b9015a030432a85ed022a068c089810901d1045613286988227069440b827703fd042628488a481d30f6404a8193073212a400780c10bda205c42d827705a20184203807681cb1a1412f8220817b1b1435d86bf0d660df440e83bf05d60c34154831f0b6e147441a40ab806e0892045c19f0fd9013e2a184ff0a76134c368804f006a12e423d851301d21172028c40309a5013e2a186d10a9200dc02783bb07ae0f2436e80510409013e04086d10a9200dc02787ed006a12e42a18267029a022c3928615065a141c29d86dd08b6134c1b986bd0fc6067a045c08b04ce02043688549006e150c0b286ab0a76026628a84d2812b039420483b4811702042a48543040a14243d98543040a142402787ed006a12e4133804b029a086c22980950dba0f44196817902e2187c3af808b0132144c15282de8133192436780030b0a053436e832d0c26108c005846f0df204ec04c409587c60dcc08386bd0816100c0cf8293054a1e2a040c5430a8e152438380370e09013e040804f0a8e0424382404f809e02060a48095006a12e4133804b029a150c2a4853b0da2134c01b80ab07561c9430a832d0dba0f8c02883c90296141c05e86a3064e020431040ab8a921b4401b853b09a6150c133814d0156084c05e861f0ebe145401940bd865a141c36e845f022d02ae1dd83d7079200a4028c5430df2114c2038106809f150c383404b840a142414687ed051e0a2c13d849f024a02ac1ab804b00a2049408a81130bee018402781cd0311012e0928357009502ae145828d0fda127c1478301024a02ac09c85530bed02ae05e80ab0bed05fe1b6877c81d30cfc12740318cd2024c074822c805f00bc018855d0c6505be15d8248826309a40c24129835e079a093c0370da1047e13787ec82330a843f641098a9200da075c40709a5039e09487ec8197075c428870e813702e411e4085806e1b72014c72d0fde0eec01480150ed900a61ea833d0d661cac36e80290f49020620582cf0a6101d6200840e80a711a421840378a1a00a2015c37309c900a628484d3005606cc040838703f214941b6850f0196039c03a80eb006e026c084802900ea149419f815d0262014c1ce808505fa0b8c10982b3052206040d3816880a70e541a981e10042014a084c417073204dc372403781ce032c28484d3036602042878525068600541f280370dd20e6410680b9056503ae06580e70056181431081330b45039e065850909a606cc040850f03f20db41a180150056108420e83e507b2078c0ee84df01ce11d426e40e789a6136422881970a761afc35986a70d761a64234821506e1032e28484d3036607e41b6802b0195026e09980e702aa03aa040c50909a600ac285808106da026c065c47509cd026e28484d3002a0bdc28580810136130429d80cb03ba1494157829f06da222410b820f00a602841a983e9060d032e29282af0fda0a8c353827b06da00ac04b81190d6611d427380cb0c420bcc08440cb85d611a43f680970a12134c1e980ef0c721abc14f802b09ee01d40ae8133098e1a64132832d0712184c0bb816f0e82169c0f880ca8233149415787ed012e0a8c353836d0056115c26e84e708ee02841ee81098d7614241e9836d0056042420e86b507fa167c34c8215043e0994407410989a613dc0a186050b3e1a640688215043e09943b440a186da0d7413c409b8a12134c25080150a12134c29d86850a16149413d808106da0bdc01584d108ea0a1427382e902ea0284103862108d2077433286b301360adc2cc85970e9a163408487830d760c441ee840907610426173842d0c5e0d4a03dc3cf0e621e240bf402b802a00aa02ec177087900ae285802b06e614242698081096211fc0fd402b8a12134c015805d00530ac429d802880bb002c28484d30a16020425885250056128408c807b0a1e0db4159821309c60c5402e805f021101ee1ec8155076e09e408f80fb00f5046628484d30a160204258802b0942143c1b681fb0a4a0a7c157811909c60c5402e805f021218ac1ec832e8213142408483e502ba104208cc1b9036e0a4411e8169067500ae28484d30a160204258836d0a4a207400583870a760bdc35982370d0a0a7c157802b07420464444830706a6014c18d82fa82330fac197402b8962142426985250cde1ac4157829f0c721abc1b684f70d7600ac0ee832f04ea107420483ad0c42138c18a81270406096434c821f04ca046213ac5090a4a0abc0fd841505fe04cc13a432f86da12c42848279082e04dc13ac6210aa20572015c6bb00560f7c06c8279076e1bd434e42378a12134417482b10fda149404f83cf05d609ec13a82f50d4e08dc10d81dd0b7a0882174c4d309ee02840ba81dd0cca0ba217bc53b0d7d046621188310f3e184c30a81770eaa0464398878906fe10f41fc42f5813e097c39a87271061) (ReplayFast.packedGroup 6 0x1a14010853f0d861dd4015801d07ca0c6413286bb017a1a64062c079016d02f60a683c50a0e187c3af88bb088100ae22d845f08d2076c01586b280431a1400e802104ee199403c83e5016f041404ec1a902a5008600e8685029a020431c80210caa14fc361819f0d6600a4234832d0c26187c30a87410b561d7c3c482650d760c4c10a809d0d3202640ca86a71106086c14484d50ae205c4043839d02560b9c2478804813b053410c832b049a0344031c2b9032e07ec13083668043007408d829e803b020426080b7003a02740c3853f0d861dd405e81bf00421acc1b9811103f207a4031825480430b942118251098219541e98097030e0fec18c82eb02ae002c1c986bb0ba203ac0e681df047a1cdc43c80c5085e007c010848d0642059c0f340bd8a7e1b0c3ba8081098202dc00e809d030e0fec28d864f0d6611a417583cf01aa1d0c13d85cf091a07cc211800b01f20c341d0837d017a0e341b285cb08da138a07cc6bb01d60f7c1d840d589f613f4110409d8d0a09dc072809f074214fc361877503121acc1898157012306b413a401d82821a1426080b707f6020429f86c30eea0074359847f06e60c0c15684e504fe09f432a81db0c7a025c22f80510a9e105c1ee86ba803b0fec23482eb079e007432a80970eee03e200ec46907f60f3c175828b0d5e18e4077822109fa141c30986150e821cc43c4801d071a0e4c0d08091091e125c279809d071605f4255816101a9050626080b707f6020414d809f0a7e1b0c3ba81410d6606261b9847f0606139413f827d03c6076c31e845f00a2062402c86548283053423483cf0b3502de05b818703fe09043c3824a816f02dc26080810d0a09dc072866507420df41df83410a7e1b0c104856308d20bac18981950282123428e838d0b960f1c0f9c1db05a90506175837d029a13a4217822b111502de040853f016e07fc15f40f98b82052c27e82e50d31007617584690e621e242ed87f707ee007205bc7750d86130434280b70caa03e4359847f06e60c0c272827f04fa078c31e8051028207cc20e40b7829a1b0c28d86af0c720d04104812304ce11a41758507043a187c30a875f0e621e243fb884f016e0bac39887f70f1200741fb883c85670d040588696802307440e6801085630f8c1cc42af89120d62108c03703c6085437486bd0db9075604c81c5042207ba0e2c037019a1be41e286dd06e6017c0e240cd839a0f7c07581d1076a0a9409680dd019907161768137854a014420b406b83c60752002c6bd06e604dc0ae805100d607140f0812d000a09f41a9422d81d60f6434381cd03af074409641c5845a0714096405f80be075a13cc1dd0cc102ee05d859483ab07c40fd419f8d7a0dcc1f1815102b2105c030805103c608b4176827d0c79047e32a86b31126067a08dc3e504b202cc1a086bd04f2106c07388a9060a07e4028811f023604820bdc3ff01be075200ec3cf05d611a442e8435085e201400e84270a9a12dc2c1817a854307e420e42538606011c103c2070cbd075e0fc805881bf037c13741b183ae0a8412980c9032e06c2154c3290071039e1f280b301cd0a8e05f823a84cb0f6407586870ed9093613284fd0792034428387450499093e15c83a9104e0ff412742a183ae09520e3c4750405054e0f8825281f714ec29980fb0d8903960728664816b14dc112405d816a017436240b589f613f401686a280bb14ec2a4805d08a502961ef81f907650176052818d01721bbc05a808700ba188410781f902a6016436e81c707361c1a0e3c3cf05d611a42d0841b06fa0f7c37c405d814a063405c86ef0162021c36786490c9e071c36e8707079e01ec175846907e60e2428385a10c2a0e04398805d0369062e07581ed03f60c2c25f818b03b50a7e29f82248533147c355429386721aac15d86c481cf039c12c428f817e0e62073c8a901cd0a363c3830e830306042d4407b88d20f3c03d87708103020435f428b89f60df42e2850683db03ac0f641b3843e06ca0e3c47b038e193c020809b0c4d0a160c78283030d0a0632086c484ef04c42f441bf822a19541318652837b0dec362413f88ea06b40df412d802218f207ec1d1039a04b41f840fb8a7200da03cc27710f6069400782530f3217f409f81f101f603f40308321037a01e43618545084109de29c85370d8600dc297427583b60d9a137c3d901d60ed2134c53f0a661b0c0ed84570ce9099e1dd83bf083603ac35d425981660e7a127c4bf03f5092e05d80a90bd9073e188886306160c440e786ba84930ff407588330d7502be05780a30bd901de20d807703e70544030414182b2107209ac2b903d207cc09a86990d4e00e410f83dd02821aea0ecc47f06e601843108249008a05fc0ec42498c4211fc0bf8376846f1884423422d84fe0bb210ac4bf03b6108c0d7420d83c60182103c3730d7a11fc20b813700a218842458004840b0a641dd83e307ca1acc2c986548407076c26e411d823a0a020aec11d02b9031608e80c4818f04740634057823a015a090c1210fd907fe12587ec82a305443f6415982b21fb2057c0af0fd902ee05d87ec8147028c3f640a981521fb2058c0b10fd907ee29884d283f3102c26941f38596134a0f8c2cd09a507a616784d283c7132c26941e1898a134a0edc36309a5075e16484d283a3144c26941cd8a22))) (q (q (ReplayFast.packedGroup 6 0x1361d0802d05020f7c0758751079e01540c6805d047900860408005008a1be40318021013a1ba402686dd07d2011c184889d10aa17dc3148452809b0c6417583130002137c22940218df20134098854702ea089401086dd008e016c02f83170aad008618c879f042a0c4c01040638df20efc140805500ba018c36e83e9008e1a5c42986e90a8e08941b981e3046d018e37c831905d60c4c0008547044a085423a83f080ab1a8c03382ab0a8e042c2bd82250dba117c05e40458a86001201ac37300d9003e00284c1006a00740408005001e150c1ef80eb0a8e089401580cd008a078c0ed806100160292022c15b068d003e0078033898200d400ec54304f1003e260801d005a150c2a3822500561b740078131030e0b940ab80870479003e23483bf09f6003a00ec69b0a860a0437c83bf0a8e089400e802b84260fa41b981370461007636e8469001f141c1df821503720b540e882a4800b03c401986c5000a08b414f4005806600740078655000a1aec1e4802b0d0a064c01ec099023900ae002801d0d8a0a740408499006600f4007865502ea081433285930a7e0b4c16d86b30d86116c01584bb06e6080c10780a1050500ce00e803d001e001404084c10a5619541e980ff0d0a14fc361804501d600cc310802b036e1acc1ee811101c61bd2022c65500e21aea00ec0f1003a00f40078655000a02043628499008a09ac34280bf073a08f40aa8399013a0b9c0b586bb07c6022c35988a908d2048421a80830bce131c4638256808b1b1400e803d008a03ac1ec807703e207ec0f1829e808b020400286c50932007401e800f0caa1aec1e4841f0d86011434280bf018202b41cc839d02d60f8c18282db06da0d340e340458d8a12640ba811f05b6015200ec0f1007a107c361801d01d602740458033021e0182019c1e90b9900760078655003a09ac34284c1083e1b0c04080050d8a126401e86bb01220dcc0228621046e044411881e103c6076c0ec8284803b107c36186c5007a003c32a8005010200cc075801d0d660dcc207401d81d6130431c801d09f206b4263859f03b60d9c1d781f100ed00ce260841f0d861b1401e800f000a1aec27d803306e601143108237046207840f181db03b20a0a022c15103f21b2201ec0f100c600f400781bf0d32195404086c50a7e1b0c116807f07c60dcc35e841703f20574022820700c9018e078803d001e06fc34c8655000a020420f86c300c61a1405f8155056201fe35d80d1079213f43598313065a085430987410b5601fc0fd82b90396091c186819706cd01fe1fe81f900a20ea4310830d00fd018e362849902ea06ec08f805583b61af41b98151046d00f60788081000a003c32a81bf0d3213f4260803d0d661b1424c80550a4214fc2eb86150d86170423f837308be09a40e781db058e16c40d38331069a18f202ac0f1010200140078655037e1a6427e84c1007a1acc36280550d7614fc361837300c61b240a88159041a08da031c4fd07fa07e426786210b5600ac34f405581d60f7429f81070d8500f631c852b003b0cb430a87890e620bac23483d309321fdc30181b50bb610bc0bb803c801f00741f280c5003a0014040806301360e8402a804707ca003c34280b901d9003e34c8297001e1b1429f81bb017a1b0a007c69904be086402383e5006e1ab411283e701da17b412d800f038502f61b981db00db017c11b4055808e0f941a080b304b20f9c08182f10c46048402a806d0841026e0318699003a001404086bb01d607b404d83e506820aa412c40638d32007400280810d6611a403183c501aa212c05e868481ab1acc1f280810682039c13d88a102161a12031c0810d32007400286bb00c6026e04d80bd8452007204dc6bb04de032434280e5043219cc2c887410be6182415c818b05de0892031c01d04de03741f280eb0ea20d04059825904ca00e4306804303f900762958081000a1264260801d005a0efc0318091877e0df41d080810d660c4c234853f05d61b0c0ca842f0bce0f1c048401d8a360074002869904be1a1404d82b3013204743a1409b8982001404086b308d20f3c0db84c10d6614fc361801d0d320204002849900f61aec189809b08ea076c1f8409b830a09142ea407f88ea076c2d8834b0c7901ee1a080eb07be106a00ec52b0982007401683bf01aa0014040803300c70fa4023806301fe14fc34286c3113a017c37a811080c70c640f24033877e0e8404086390d660c4c234853f0a0e1b0c0d58215004306b41b3401d8d32130429580d5000a1abc31c80810a3600741fd807b0d6614fc1f480470d8611fc1b9805f0cbe08dc310817f03c20a0c118401d83ca020424c80d50c7211a429f82eb079e180c361850702d605dc30986150c3a1d0439887890bb616ec0da87f7089e10bc1fb847505c215fc0cb807e800b14ac00e8021030e0014074823c800b00cc0108187003a020404d86550a7e1b0c3ba822d005602b434c80630d660f8c1b98005082d02b6060823d034602b42f6406386320c4c35d821509f60f2428386130b561d04068860b043e0cac031824c806700840c3801d017e07fc11f4021803a0204342814d004202f432a86650a7e1b0c3ba822d00561aec1e485070c3e1d7c04c8032817b1a1400e83e5017a031413b40bd803a0f9429f86c3017a094c35940bd8102) (ReplayFast.packedGroup 6 0x12200ec00100820fa4032865e8033089400c80010096084c04880cd01c20b8a00cc015001a0894026804b042602444538019003704f404a4019800202840348041004604a40e0401189820036006800101720042006c01901ce00dc112854700190066006854700ce000405080e7044a02f400580190166003414a80a7010e04c41c3801b0de600d406686a30e6a14ec39281ed0c2a15cc37c401b8a86003600a800101420294005800d0d0a039c3628019010e02cc03c84450d321104299872503da18542b986ba80330004008c0e70b5d003600080a50d6500160028323117e05cc00d8234800b03bc000c005000200842a181bc800b00140198000800b000400e80050776000405a80df00210016050800100520034002801f016a0114047800b03da00ec05081490a8e089401a80c7006e11940a5830d0c921b3c35186130c3e034428181cb0ac203dc07980190336067415e80890036030a014c01f017e026200fc0010a8600140008279009e151c01c400d8a860002002c549000314b432a80b50d860004332811500961a1404c80450472001400680fb006e00f403f8091012a007c09e400d81d20262002c045047202ec04c800500a5000605086c309f2195431c86af016a03e401484c107a603ec0898051012e0fec000825d00161194418854f0c26187c30a808d0be61584398852101d603041c9800d071e127424984ef09560ee406480f501e60c740a28449089a07d42064001853a02d402f80bb008a00040eb405f86e601b426083fb0caa1a1402f84e701aa123403b812d041601d4046405f81421a141b980b50caa13041e9862103f204d420b841d07ba050c099808d0402095434c40518d8602d407d802901f2012c02880bb00be018c0eb405f808a017a028c0a1016a00dc26086550d0a0a9c028825d1062187c3af86cd0c15014605a837301e2139c06a84e500ee04b40f1805100ea022c36440298142195405a80fb017a002c01486b303da1aec076869901b603f43428045015903f6050814b0c3e1d7c2ad860a81b7028432a80fb017a1acc0a5861d0b7602d432a86c3017a00a402580db00c601dc0eb40db814202f4359800b03da1aec186846501b60b9c18f836509ce03c6107862101160a8206dc0db00a903b6050814b0c2616ac186846509f218e407880ec81f7005445240f98d860134025806900bd02d607d80b4800b001408c81a503020a440b440f1814216ac23284f9061a06cc068824e81db034428181cb075200640ce812f05850126024882a818f1be401b86f68183051c3f04025804a031a024c0490c31028600a834901420302002c005049502861a480a1053d030607680a18142076c06080fc81db114c36240e7802a229a072c2e700a9038e17180728097012c1124001822e000206fc8070001032e065800081bb1b4c00040d585b20002034c0690001033e0848000819b04ec00040c5819e0002060c1c9000102f60a78000817704e400040b788aa0002055c2d7000102a62758000814b088c00040a188e2000204dc383000102663a48000812b04940004091856a0002047c8d10001021635280008107189c00040818dce000200ac015000101fe143800080ef128c000407388760002038c183000101be0c8800080db11e4000406585f20002031c4ad0001017e21c800080ab10fc0004053821a0002026c1990001012e23d8000808b063c000403981561a4a01ac0850db500ae1a08122801f1b140078684800300ac29b8000805700d401580010a76044a01ac533000100ae29c8000804309b40ee400181e20002007c1eb0e85000600785490001003e4528000800b02a405d4001800a049c00780050042013c01a80450d261a8c015809d000200f404e80ef030e00ec11e80eb04de0f6404a88c9061e0b14039806f0071000601580c1010202fc0ff828f0232022c0aa839d07c61be417388a9060a1b740008121067a0fd4263403b864a08f201ac005004209b4040800f09fa0114025814908a608b437c83c901a201341f1847f06e600d422f83170a0e0cd430f803b1075013613684fd01de1b7419686130e820264149404b801e0014010804f008a1a4c05f804b05621b72025c081000a003c01080ef04da01140278693017e055427e832d0c261d041498119054500d61b981db046e07e420b4021800a0084119402b851a08ea010c00f000a0204026813102f600840b1802b0a8e08942a186a3005a084404c81ef02ca1c9430a8053006900ae002804d0042058c025800f02f604c41f28081008a1b3c351802d01be01542a38225042600ac10886dd0626071404c8469032a07bc28381d50c26187c0b5817102f217cc3af813f0abe0b740d7808f08c501561f280b3016d0136114800e804300141318243001e020401080670a8e074c10c82250b221d042f9854300aa013437c83c5042200d601a86dc809b13f413787330315008600780050102011434980210a8e0894015804d03da033400581da809b1b7423486490d9e151c11282190096098c27e82430df20c4c1e285070daa184c30f817102f21d042d3875f045e023c2aa860701321aac14c816f032e09d4211819d035e0abc1394021800a003c08d8452801f003c01b82250a8e0012007c0050066003c26080050102008407583df008a013436e810708a5)) (q (ReplayFast.packedGroup 5 0x5400282810a7e000c022800b00020894025809901ba002400c800700e6033c17187870026146408e4005802a00142a3841f000b089400080030016011402580dd00120264040800700e6006c00680cf05c6150410786210026101400b4001800602ac1128547000602ac11282270a7e0002001c0030a8e0012000c00f0001006e02e8000803302c4000401780b20002008c0cd000100360628000801702dc000400991120002003c00d0105001600a841f000700540008009044a006409885490006035c033853b002200040118087013e027412a834103d21b640804003803215240988009000e0aac03380a1002214ec03e822509f2012c00f800b0a86008400d86cf0d4600d437c821908ca0f3c418830d06d2184c30f861d02d605b40b985ab0ebe16ec2a580030aca177c002804905ce0fb40658054800f00642a48009000e005c112401b80020f7c06c401980021b143428009000e089402588a5003a006406b80170692027412a86e903d2188403080d500860de4375810100ae028a00cc00d0142004402586850012001c11286990a66007c3598465079e1b540b58082802f003400d80908013005400c8087044a00240988549002e019c29d80238002028400884f9005a007c1df81f706a2141c309861f03621d7c2a1855f0d550076000885f005500260068001001222943628019044a012c06680af0bda0094013882d015214cc02a81a90c42136c37482a08033005411280170032028400880010a9214ec09884f9005a033400f837d077e07dc1a885070cee0c3430983fd0b5601ac30c86e90192040402084588033005c11280190002012c06685ed008202a410786210dd215b200cc0010d8a005c112804b019a14d42f680a90c42085c0f485dc802f006422280670012152400880a10a760a9c112804b002e057c038801f0042150c36786a3006a086423283cf10620bd436a86130c3e187401181730e8216ac3af85bb0df200c4049837d061a034c2e185e10a9600fc2b283ed000a032c072401781420044025853b054e089427c801d0042150c01a86cf0d4617dc23283cf10620bd410c801700de1b54309861f0c3a05b42d5875f0b7600c404985e10a96159401186f9061a001402482e707da026c02a402380f60002010c0a1002200bc31f8741107d007600083e9008e007430b40098032019c15386c5001a11142a08019044a012c00485ed00e214cc041801f800202841b983e900b6105c07583168013000405080110d32086431c86af09f201bc2998085003a1acc1e7883105ea184c30f83410b561d7c1248031083a106c2f0836d07be002435d83ed061a) (ReplayFast.packedGroup 0 0x138800300020024112800b008a012c00880e28003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483656 : (runProg 6 (evenMask 217) (s2483656,get4 s2483656 0) p2483656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h96 h110 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483656 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1172 71),Z2409,Z3821⟩,⟨(R u65 Z415 65),Z1503,(R Z2694 u124 124),Z4017⟩,⟨(R Z593 u92 92),Z1759,(R u57 Z3013 57),Z4151⟩,⟨(R u84 Z892 84),(R u57 Z2074 57),Z3439,(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1251 57),(R (R Z2487 u110 110) u128 128),Z3866⟩,⟨Z460,Z1532,Z2777,Z4046⟩,⟨(R Z700 u110 110),Z1840,(R (R Z3183 u58 58) u61 61),(R Z700 u110 110)⟩,⟨(R Z940 u20 20),Z2170,Z3577,(R Z940 u20 20)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1340 u92 92) u122 122),Z2594,Z3916⟩,⟨Z486,Z1566,Z2830,(R Z4074 u96 96)⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),(R u64 (R u60 Z3276 60) 64),(R u71 Z751 71)⟩,⟨(R u84 Z1019 84),Z2227,Z3665,(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1400,Z2650,Z3958⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),Z2908,Z4121⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3339,(R u1 Z814 1)⟩,⟨Z1116,Z2258,Z3753,Z1116⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1184,Z2415,Z3830⟩,⟨Z441,Z1507,(R u37 Z2716 37),Z4022⟩,⟨(R Z597 u92 92),Z1763,(R u125 (R u121 Z3132 121) 125),Z4157⟩,⟨(R u84 Z902 84),Z2122,Z3505,(R u84 Z902 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1290,Z2541,Z3876⟩,⟨Z472,Z1536,Z2784,Z4052⟩,⟨(R Z704 u110 110),Z1845,(R u125 Z3251 125),(R Z704 u110 110)⟩,⟨(R u84 Z948 84),Z2195,Z3591,(R u84 Z948 84)⟩⟩,⟨⟨Z247,Z1363,Z2615,Z3935⟩,⟨Z493,Z1592,Z2839,Z4080⟩,⟨Z770,(R u101 Z1932 101),(R u64 (R u60 Z3283 60) 64),Z770⟩,⟨Z1023,(R u60 Z2233 60),Z3696,Z1023⟩⟩,⟨⟨(R u7 Z343 7),(R u60 Z1407 60),(R u60 Z2661 60),Z3964⟩,⟨Z541,Z1724,(R u57 Z2920 57),Z4130⟩,⟨(R (R Z859 u89 89) u113 113),Z2048,Z3357,(R (R Z859 u89 89) u113 113)⟩,⟨Z1127,Z2267,Z3776,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1220 84),Z2434,Z3854⟩,⟨Z447,Z1514,Z2760,Z4030⟩,⟨Z626,Z1799,(R u125 (R u121 Z3142 121) 125),Z4164⟩,⟨(R u84 Z906 84),(R Z2141 u58 58),Z3563,(R u84 Z906 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1312 u58 58),(R Z2563 u58 58),Z3904⟩,⟨Z478,Z1546,Z2793,(R Z4066 u96 96)⟩,⟨(R u71 Z733 71),Z1867,(R (R Z3262 u123 123) u128 128),(R u71 Z733 71)⟩,⟨(R u84 Z997 84),(R (R Z2217 u105 105) u123 123),Z3619,(R u84 Z997 84)⟩⟩,⟨⟨Z293,(R (R Z1388 u89 89) u92 92),(R (R Z2641 u113 113) u123 123),Z3942⟩,⟨Z503,(R Z1603 u96 96),Z2859,Z4100⟩,⟨Z788,(R u101 Z1941 101),Z3321,Z788⟩,⟨(R Z1073 u69 69),Z2238,Z3712,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1468,(R u84 Z2677 84),Z3978⟩,⟨Z557,Z1749,(R u57 Z2927 57),Z4139⟩,⟨Z873,Z2053,Z3385,Z873⟩,⟨(R u7 Z1141 7),Z2335,Z3783,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1239 57),(R Z2483 u110 110),Z3861⟩,⟨Z455,Z1518,Z2771,(R Z4035 u96 96)⟩,⟨(R Z649 u69 69),Z1818,(R u125 (R u121 Z3150 121) 125),(R Z649 u69 69)⟩,⟨Z930,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3569,Z930⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2589 u113 113) u122 122),(R Z3909 u96 96)⟩,⟨Z482,Z1553,Z2799,(R Z4070 u96 96)⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u64 (R u60 Z3270 60) 64),(R u71 Z742 71)⟩,⟨(R u84 Z1009 84),(R (R Z2222 u105 105) u123 123),Z3656,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1393 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3952⟩,⟨Z523,Z1627,Z2892,Z4108⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),Z3331,Z799⟩,⟨Z1097,Z2250,Z3721,Z1097⟩⟩,⟨⟨(R u71 Z370 71),(R Z1494 u89 89),Z2685,(R Z4002 u96 96)⟩,⟨Z572,Z1754,(R u60 (R u57 Z3001 57) 60),Z4145⟩,⟨Z884,Z2057,Z3432,Z884⟩,⟨(R u71 Z1163 71),Z2347,Z3791,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1174 71),Z2411,Z3823⟩,⟨(R u65 Z424 65),Z1504,(R u37 Z2703 37),Z4018⟩,⟨Z594,Z1760,(R u57 Z3014 57),Z4152⟩,⟨(R u84 Z894 84),(R u57 Z2076 57),Z3488,(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1253 57),(R u57 Z2490 57),Z3868⟩,⟨Z467,Z1533,Z2780,Z4048⟩,⟨(R Z701 u110 110),Z1842,(R u125 Z3193 125),(R Z701 u110 110)⟩,⟨(R u84 Z944 84),Z2191,Z3578,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,Z2597,Z3920⟩,⟨Z487,Z1577,Z2833,(R Z4075 u96 96)⟩,⟨Z758,(R u101 (R Z1904 u69 69) 101),(R u64 (R u60 Z3277 60) 64),Z758⟩,⟨(R (R u84 Z1020 84) u92 92),Z2228,Z3668,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨Z334,(R u60 Z1401 60),(R u60 Z2652 60),Z3959⟩,⟨Z535,(R u101 (R u65 Z1692 65) 101),(R Z2909 u128 128),Z4125⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z3341,(R u1 Z823 1)⟩,⟨Z1120,Z2260,Z3756,Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1209 84),Z2418,Z3833⟩,⟨Z443,Z1511,(R u101 Z2729 101),Z4025⟩,⟨(R Z598 u92 92),Z1765,(R u125 (R u121 Z3136 121) 125),Z4160⟩,⟨(R u84 Z903 84),Z2126,Z3506,(R u84 Z903 84)⟩⟩,⟨⟨Z87,Z1291,Z2544,Z3881⟩,⟨Z473,Z1543,Z2790,Z4063⟩,⟨(R u7 Z722 7),Z1847,(R u125 Z3252 125),(R u7 Z722 7)⟩,⟨(R u84 Z950 84),Z2201,Z3610,(R u84 Z950 84)⟩⟩,⟨⟨Z287,Z1364,Z2616,Z3936⟩,⟨Z496,Z1595,Z2841,Z4092⟩,⟨Z771,(R u101 Z1934 101),Z3317,Z771⟩,⟨Z1025,Z2234,Z3707,Z1025⟩⟩,⟨⟨(R u71 Z362 71),(R u60 Z1410 60),(R u60 Z2664 60),(R Z3965 u96 96)⟩,⟨Z544,Z1726,(R u57 Z2921 57),Z4131⟩,⟨Z864,Z2049,Z3359,Z864⟩,⟨Z1128,(R Z2273 u124 124),Z3778,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1221 84),Z2435,Z3858⟩,⟨Z450,Z1515,Z2762,Z4032⟩,⟨Z628,Z1813,(R u125 (R u121 Z3143 121) 125),Z4167⟩,⟨Z908,(R Z2143 u58 58),Z3564,Z908⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1313 u58 58),(R Z2565 u58 58),Z3905⟩,⟨Z479,(R Z1547 u96 96),Z2794,(R Z4067 u96 96)⟩,⟨(R u71 Z736 71),Z1868,(R u64 (R u60 Z3265 60) 64),(R u71 Z736 71)⟩,⟨(R u84 Z1000 84),(R Z2218 u105 105),Z3620,(R u84 Z1000 84)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2642 u113 113) u123 123),Z3943⟩,⟨Z512,(R u64 Z1613 64),Z2862,Z4101⟩,⟨Z791,(R Z1957 u110 110),Z3322,Z791⟩,⟨(R Z1075 u69 69),(R u60 Z2239 60),Z3713,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1469 u61 61),Z2679,Z3979⟩,⟨Z569,Z1750,(R u57 Z2928 57),Z4140⟩,⟨Z881,Z2054,Z3386,Z881⟩,⟨(R u7 Z1146 7),Z2336,Z3784,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R (R Z2484 u110 110) u128 128),Z3862⟩,⟨Z456,Z1519,Z2772,Z4042⟩,⟨(R Z651 u69 69),Z1821,Z3158,(R Z651 u69 69)⟩,⟨Z932,(R (R Z2167 u105 105) u122 122),Z3570,Z932⟩⟩,⟨⟨Z141,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2591 u113 113) u122 122),(R Z3910 u96 96)⟩,⟨Z483,Z1554,Z2802,(R Z4071 u96 96)⟩,⟨(R u71 Z745 71),(R u101 Z1890 101),(R u64 (R u60 Z3271 60) 64),(R u71 Z745 71)⟩,⟨(R u84 Z1012 84),Z2223,Z3658,(R u84 Z1012 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1395,Z2647,Z3953⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),Z2901,Z4110⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z3333,Z802⟩,⟨Z1098,Z2253,Z3722,Z1098⟩⟩,⟨⟨Z386,Z1500,(R u84 Z2686 84),Z4004⟩,⟨Z573,Z1755,(R u60 (R u57 Z3002 57) 60),Z4146⟩,⟨(R Z885 u20 20),Z2060,Z3433,(R Z885 u20 20)⟩,⟨(R u71 Z1165 71),Z2348,Z3813,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1175 71),Z2412,Z3824⟩,⟨(R (R Z436 u89 89) u105 105),Z1505,(R u37 Z2710 37),(R Z4019 u96 96)⟩,⟨(R Z595 u92 92),Z1761,(R u57 Z3015 57),Z4154⟩,⟨Z895,(R u57 Z2080 57),Z3500,Z895⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1254 57),(R u57 Z2493 57),Z3874⟩,⟨Z469,Z1534,Z2781,Z4049⟩,⟨(R Z702 u110 110),Z1843,(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z702 u110 110)⟩,⟨(R u84 Z945 84),Z2193,Z3579,(R u84 Z945 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1349,Z2604,Z3928⟩,⟨Z488,Z1590,Z2834,(R Z4077 u96 96)⟩,⟨Z759,Z1905,(R u64 (R u60 Z3281 60) 64),Z759⟩,⟨(R (R u84 Z1021 84) u92 92),(R u60 Z2231 60),Z3670,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u60 Z1404 60),(R u60 Z2655 60),Z3961⟩,⟨Z538,(R u101 (R u65 Z1698 65) 101),(R Z2910 u128 128),Z4128⟩,⟨(R u65 Z840 65),Z2011,Z3351,(R u65 Z840 65)⟩,⟨Z1123,Z2262,Z3763,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1212,Z2420,Z3835⟩,⟨Z444,Z1512,Z2753,Z4026⟩,⟨Z599,Z1773,(R u125 (R u121 Z3137 121) 125),Z4161⟩,⟨(R u84 Z904 84),(R Z2138 u58 58),Z3531,(R u84 Z904 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1310 u58 58),Z2553,Z3898⟩,⟨Z476,Z1544,Z2791,Z4064⟩,⟨(R u7 Z723 7),Z1852,(R u125 Z3253 125),(R u7 Z723 7)⟩,⟨(R u84 Z952 84),Z2203,Z3613,(R u84 Z952 84)⟩⟩,⟨⟨Z289,Z1365,Z2618,Z3937⟩,⟨Z497,Z1597,Z2856,Z4096⟩,⟨Z777,(R u101 Z1937 101),Z3318,Z777⟩,⟨Z1051,(R u60 Z2235 60),Z3708,Z1051⟩⟩,⟨⟨(R u71 Z364 71),(R u60 Z1413 60),Z2674,Z3967⟩,⟨Z545,Z1728,(R u57 Z2922 57),Z4132⟩,⟨Z869,Z2051,Z3382,Z869⟩,⟨(R u7 Z1135 7),Z2276,Z3780,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1224,Z2468,Z3859⟩,⟨Z452,Z1516,Z2766,Z4033⟩,⟨Z631,Z1814,(R u125 (R u121 Z3144 121) 125),Z631⟩,⟨Z915,Z2158,Z3566,Z915⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1314 u58 58),(R Z2567 u58 58),Z3906⟩,⟨Z480,(R Z1550 u96 96),Z2795,(R Z4068 u96 96)⟩,⟨(R u71 Z739 71),Z1869,(R u64 Z3267 64),(R u71 Z739 71)⟩,⟨(R u84 Z1002 84),(R (R Z2219 u105 105) u123 123),Z3651,(R u84 Z1002 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2643 u113 113),(R Z3945 u96 96)⟩,⟨Z515,(R u64 Z1619 64),(R u64 Z2873 64),Z4102⟩,⟨Z795,(R u37 (R u7 Z1962 7) 37),Z3327,Z795⟩,⟨Z1076,(R u60 Z2242 60),Z3716,Z1076⟩⟩,⟨⟨(R u71 Z368 71),(R Z1472 u61 61),(R u84 Z2680 84),Z3999⟩,⟨Z570,Z1752,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4142⟩,⟨Z882,Z2055,Z3388,Z882⟩,⟨(R u7 Z1148 7),Z2342,Z3786,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),(R (R Z2485 u110 110) u128 128),Z3863⟩,⟨Z458,Z1520,Z2773,Z4043⟩,⟨Z652,Z1822,(R u64 Z3172 64),Z652⟩,⟨Z935,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3572,Z935⟩⟩,⟨⟨Z159,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2592 u113 113) u122 122),Z3914⟩,⟨Z484,Z1559,Z2804,(R Z4072 u96 96)⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u64 Z3272 64),(R u71 Z746 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2225,Z3661,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1397,Z2648,Z3955⟩,⟨Z526,(R u37 (R u1 Z1672 1) 37),(R Z2906 u128 128),Z4112⟩,⟨(R Z805 u96 96),(R u101 (R u71 Z1988 71) 101),Z3335,(R Z805 u96 96)⟩,⟨Z1102,Z2254,Z3724,Z1102⟩⟩,⟨⟨Z387,Z1501,(R u84 Z2689 84),Z4015⟩,⟨Z574,Z1756,(R u60 (R u57 Z3003 57) 60),Z4148⟩,⟨(R Z887 u20 20),(R u57 Z2067 57),Z3434,(R Z887 u20 20)⟩,⟨(R u71 Z1167 71),Z2382,Z3816,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1182,Z2414,Z3825⟩,⟨Z440,Z1506,(R u37 Z2712 37),Z4021⟩,⟨(R Z596 u92 92),Z1762,(R u60 (R Z3076 u58 58) 60),Z4156⟩,⟨(R u84 Z901 84),Z2117,Z3501,(R u84 Z901 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1288,(R u57 Z2497 57),Z3875⟩,⟨Z470,Z1535,Z2783,(R Z4050 u96 96)⟩,⟨(R Z703 u110 110),Z1844,Z3211,(R Z703 u110 110)⟩,⟨(R u84 Z947 84),Z2194,Z3589,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1362,Z2610,Z3932⟩,⟨Z491,Z1591,Z2837,(R Z4078 u96 96)⟩,⟨Z769,(R u37 Z1908 37),(R u64 (R u60 Z3282 60) 64),Z769⟩,⟨(R (R u84 Z1022 84) u92 92),Z2232,Z3689,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u7 Z341 7),Z1406,(R u60 Z2658 60),Z3962⟩,⟨Z540,Z1712,(R Z2911 u128 128),Z4129⟩,⟨(R u65 Z849 65),Z2035,Z3352,(R u65 Z849 65)⟩,⟨Z1125,Z2264,Z3775,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1215 84),Z2432,Z3841⟩,⟨Z446,Z1513,Z2758,Z4028⟩,⟨Z605,Z1791,(R u125 (R u121 Z3138 121) 125),Z4163⟩,⟨(R u84 Z905 84),(R Z2140 u58 58),Z3534,(R u84 Z905 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1311 u58 58),(R Z2562 u58 58),Z3902⟩,⟨Z477,Z1545,Z2792,(R Z4065 u96 96)⟩,⟨(R u7 Z725 7),Z1865,Z3257,(R u7 Z725 7)⟩,⟨Z969,Z2205,Z3616,Z969⟩⟩,⟨⟨Z290,Z1366,Z2627,Z3938⟩,⟨Z500,Z1598,Z2858,Z4099⟩,⟨Z785,(R u101 Z1938 101),Z3319,Z785⟩,⟨Z1054,(R u60 Z2237 60),Z3710,Z1054⟩⟩,⟨⟨(R u71 Z365 71),Z1447,Z2676,Z3976⟩,⟨Z546,Z1732,(R u57 Z2926 57),Z4138⟩,⟨Z871,Z2052,Z3384,Z871⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3782,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1227 84),(R (R Z2482 u110 110) u128 128),Z3860⟩,⟨Z453,Z1517,Z2770,Z4034⟩,⟨Z635,Z1817,(R u125 (R u121 Z3149 121) 125),Z635⟩,⟨Z917,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3568,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1331,(R (R Z2588 u113 113) u122 122),Z3908⟩,⟨Z481,(R Z1552 u96 96),Z2796,(R Z4069 u96 96)⟩,⟨(R u71 Z740 71),Z1870,(R u64 (R u60 Z3269 60) 64),(R u71 Z740 71)⟩,⟨(R u84 Z1003 84),(R (R Z2220 u105 105) u123 123),Z3653,(R u84 Z1003 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3948⟩,⟨Z522,(R u64 Z1624 64),Z2889,Z4105⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),Z3328,Z797⟩,⟨Z1083,(R u60 Z2243 60),Z3718,Z1083⟩⟩,⟨⟨(R u71 Z369 71),(R u125 Z1477 125),(R u84 Z2683 84),Z4001⟩,⟨Z571,Z1753,(R u60 (R u57 Z3000 57) 60),Z4143⟩,⟨Z883,Z2056,Z3424,Z883⟩,⟨(R u71 Z1158 71),Z2346,Z3789,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R Z2486 u128 128),Z3864⟩,⟨Z459,Z1531,Z2776,Z4045⟩,⟨Z690,Z1839,Z3178,Z690⟩,⟨(R Z938 u20 20),(R (R Z2169 u110 110) u122 122),Z3574,(R Z938 u20 20)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1339 u89 89) u122 122),(R Z2593 u122 122),Z3915⟩,⟨Z485,Z1564,Z2806,(R Z4073 u96 96)⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),(R u64 (R u60 Z3275 60) 64),(R u71 Z748 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u60 Z2226 60),Z3663,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R u60 Z1398 60),(R u60 Z2649 60),Z3956⟩,⟨Z529,(R u37 (R u1 Z1677 1) 37),(R Z2907 u128 128),Z4113⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z3337,Z811⟩,⟨Z1113,Z2256,Z3752,Z1113⟩⟩,⟨⟨(R u1 Z389 1),Z1502,(R u84 Z2692 84),Z4016⟩,⟨Z576,Z1758,(R u57 Z3012 57),Z4149⟩,⟨(R u84 Z891 84),(R u57 Z2070 57),Z3437,(R u84 Z891 84)⟩,⟨(R u71 Z1169 71),Z2406,Z3818,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483656 ok2483656)
