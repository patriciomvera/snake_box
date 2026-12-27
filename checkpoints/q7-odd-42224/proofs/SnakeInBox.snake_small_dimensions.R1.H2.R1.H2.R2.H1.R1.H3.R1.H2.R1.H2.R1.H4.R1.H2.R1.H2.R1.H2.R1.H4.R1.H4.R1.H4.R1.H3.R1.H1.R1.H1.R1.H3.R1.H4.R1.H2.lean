import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13892812828) (lf 286739) (lf 286739)) (lf 12282290339) (lf 1827023) (lf 141303419363561)) (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 14967070875) (lf 140754602934462)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 4362510365) (lf 1153045214564942032) (lf 3244349)) (node (lf 14966595743) (lf 112713432342661) (lf 130857723322538) (lf 3359103))) (node (node (node (lf 13221568645) (lf 11543371820) (lf 13221568645) (lf 13221568645)) (lf 127555161342088) (lf 132506252353681) (lf 1007715)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 139103322218715) (lf 1157563658807279808)) (node (node (lf 88520954929289) (lf 126459138850916) (lf 88520954929289) (lf 88520954929289)) (lf 69823216705583) (lf 13134568226422339960868) (lf 3260747)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 139104127639781) (lf 12482723847))) (node (node (node (lf 1122313) (lf 12080242740) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 120960574849172) (lf 974935)) (node (node (lf 46732801122323) (lf 15436636262) (lf 46732801122323) (lf 46732801122323)) (lf 12148048020) (lf 9298167940976811344028) (lf 3211535)) (node (lf 120409073868947) (lf 140200551866543) (lf 127558852591782) (lf 3391845)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 16107233392))) (node (node (node (lf 95118293049477) (lf 13893025846) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 794711) (lf 1711436586065690716)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124557991190806554) (lf 140202833862815) (lf 3309861)) (node (lf 990879889489084556) (lf 140750441922720) (lf 15638257893) (lf 3391859)) (node (lf 125905692565667) (lf 14832771277) (lf 131407411994799) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 62128917192777) (lf 141303419347153)) (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 68725718605909) (lf 141304359002337)) (node (node (lf 118207768879251) (lf 139652204838996) (lf 118207768879251) (lf 118207768879251)) (lf 8389140509) (lf 1153045214564843680) (lf 3440961)) (node (lf 12819095703) (lf 117111747289221) (lf 68726792478821) (lf 3473791))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 5839167571) (lf 811059)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 16174686353) (lf 139103053766813) (lf 3227907)) (node (node (lf 87971199107220) (lf 131956831289446) (lf 87971199107220) (lf 87971199107220)) (lf 106115691405495) (lf 1892455) (lf 3260753)) (node (lf 106113677893785) (lf 99135754491495030974873608) (lf 132507057823949) (lf 13422878792))) (node (node (node (lf 110511187370117) (lf 123157382692916) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577771) (lf 122609976533143) (lf 8523800631)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578662) (lf 69825498701915) (lf 3326223)) (node (lf 6241361947) (lf 7084410014100092207262) (lf 62129454243941) (lf 3424615)) (node (lf 11476967587) (lf 1925325) (lf 69826572574827) (lf 85772107743256))) (node (node (node (lf 918828892453732493) (lf 125356540198966) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228243495) (lf 794709) (lf 2089087)) (node (node (lf 99516339626117) (lf 15034081376) (lf 99516339626117) (lf 99516339626117)) (lf 104466155389082) (lf 8265145767599913156766) (lf 3326247)) (node (lf 2214846487) (lf 565315) (lf 132506789388489) (lf 3424633)) (node (lf 12148056197) (lf 13758931085) (lf 9372026984762365821102) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 15637733541) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 13087801408) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 68725987057741) (lf 141304358772929)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 8388976669) (lf 6778806307) (lf 3227973)) (node (lf 35736342749213) (lf 7822338331541218279556) (lf 68727060930637) (lf 10469212167))) (node (node (node (lf 73735) (lf 138550008840236) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 1744981) (lf 2072789)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 139103322218701) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3277149)) (node (lf 123708011454621) (lf 936859236700815496) (lf 132507057627309) (lf 14227767303))) (node (node (node (lf 13490069641) (lf 138550545711156) (lf 13490069641) (lf 13490069641)) (lf 130304007577741) (lf 14430027926) (lf 8523849851)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 105015642742935) (lf 69825364451359) (lf 3522841)) (node (lf 88521223397517) (lf 1581121) (lf 62129454243913) (lf 3211631)) (node (lf 55528894275619) (lf 1925315) (lf 69826438324327) (lf 102264782405656))) (node (node (node (lf 253959) (lf 139650191573046) (lf 253959) (lf 253959)) (lf 12819243183) (lf 794697) (lf 14093884496544902398014)) (node (node (lf 7822230218758660702340) (lf 16107044943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362559517) (lf 6510338141) (lf 3375413)) (node (lf 6375596059) (lf 1614019) (lf 1080992019110461640) (lf 3539321)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 13577312605488510992464) (lf 98966515908636)))) (node (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (lf 96768164659336) (lf 132505178579089) (lf 1007735)) (node (node (lf 14026940557) (lf 116561118134336) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 68725718556701) (lf 141303419248833)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956087) (lf 59930162274341) (lf 3490121)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 68726792429613) (lf 12080021511))) (node (node (node (lf 1122439) (lf 105565196386356) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 12544200348022960848916) (lf 1745077)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 121510330736797) (lf 3449251)) (node (lf 120407060603027) (lf 140200686117023) (lf 131407143297191) (lf 3342687)) (node (lf 123708011454609) (lf 647245) (lf 9298240007368016167116) (lf 15033491552))) (node (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (lf 8707655931444491223180) (lf 5839167561) (lf 8523833435)) (node (node (lf 117108525670547) (lf 126457259802696) (lf 117108525670547) (lf 117108525670547)) (lf 12282282134) (lf 140202833862875) (lf 3211553)) (node (lf 121506572230797) (lf 141300197744801) (lf 7047258185) (lf 3441009)) (node (lf 11611185315) (lf 7315529805) (lf 140203907735783) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 1794139) (lf 141304358756543)) (node (node (lf 30238650343447) (lf 17046683727) (lf 30238650343447) (lf 30238650343447)) (lf 8389091381) (lf 123710025212065) (lf 3408183)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 56628540203047) (lf 778319) (lf 132507192107241) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 1958095) (lf 132507192074417)) (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 122060556427418) (lf 1153061708313116862)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8389140533) (lf 1013431976714698912) (lf 3277117)) (node (lf 10671579287) (lf 125908377215173) (lf 1941613) (lf 3383707))) (node (node (node (lf 10000375941) (lf 13892943916) (lf 10000375941) (lf 10000375941)) (lf 127555161325704) (lf 8855446076609906966728) (lf 1007699)) (node (node (lf 14027071633) (lf 131954281152576) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 123709890977949) (lf 3162371)) (node (node (lf 88520954912905) (lf 131956697071716) (lf 88520954912905) (lf 88520954912905)) (lf 69823216705567) (lf 15906676933) (lf 3342667)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 130307900350637) (lf 12483354682))) (node (node (node (lf 84122371432581) (lf 13893009460) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 1761367) (lf 974903)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 9298154428528259072156) (lf 3244303)) (node (lf 981871590655615122) (lf 140200551866527) (lf 1071984270166769830) (lf 3424613)) (node (lf 2885984291) (lf 1695949) (lf 9298240007367613317292) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 712777) (lf 17249050845)) (node (node (lf 99516071190661) (lf 14228774996) (lf 99516071190661) (lf 99516071190661)) (lf 105015911211163) (lf 140202699612375) (lf 3211559)) (node (lf 990878240020267148) (lf 1153027620231053472) (lf 132506789404873) (lf 3252619)) (node (lf 12148121765) (lf 15906513101) (lf 140203773452463) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 62128917192721) (lf 141303419347121)) (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 51133398294557) (lf 141304359002305)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 3557138461) (lf 1153045214430625952) (lf 3522881)) (node (lf 14966579351) (lf 125907840311429) (lf 68727060930661) (lf 3506559))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 6107603027) (lf 679987)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 123709890928845) (lf 3252619)) (node (node (lf 84122707067016) (lf 138553901154406) (lf 84122707067016) (lf 84122707067016)) (lf 106115691405487) (lf 61029808365607) (lf 3342673)) (node (lf 123705863938201) (lf 114912455614601) (lf 132507057823917) (lf 1695751))) (node (node (node (lf 13490004101) (lf 125356405981236) (lf 13490004101) (lf 13490004101)) (lf 95119232770189) (lf 14899929286) (lf 7986798647)) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (lf 11437512784544503578646) (lf 69825498701911) (lf 3391763)) (node (lf 2214830101) (lf 9371810785588751483038) (lf 7047274597) (lf 3457383)) (node (lf 11476983971) (lf 1794255) (lf 69826572574823) (lf 94568200896536))) (node (node (node (lf 918828892453707908) (lf 126456051843126) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 6510256153) (lf 69826438225983)) (node (node (lf 117108525670533) (lf 15301640271) (lf 117108525670533) (lf 117108525670533)) (lf 12550750362) (lf 9371954918371161129118) (lf 3244331)) (node (lf 4228128799) (lf 581699) (lf 16175145189) (lf 3449251)) (node (lf 15369412773) (lf 15906611405) (lf 9372022478413690945710) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 98967589650476) (lf 1597587) (lf 1597587)) (lf 11879637129) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 68725987057693) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 11658630516849915559964) (lf 1876069) (lf 3227975)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 68727060930605) (lf 10470088732))) (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 6241820741) (lf 2072757)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 123709890863261) (lf 3326211)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3211615)) (node (lf 106113677861009) (lf 1044945627757707400) (lf 139104127590605) (lf 14228185172))) (node (node (node (lf 13490135177) (lf 139650057355316) (lf 13490135177) (lf 13490135177)) (lf 130303739076749) (lf 122060220711062) (lf 8389615723)) (node (node (lf 99516071190675) (lf 117661166649416) (lf 99516071190675) (lf 99516071190675)) (lf 104465886920854) (lf 69825364418591) (lf 3195163)) (node (lf 121506840682651) (lf 4362477601) (lf 7047274569) (lf 3285391)) (node (lf 55528894341157) (lf 1925339) (lf 110620845065368920025317422) (lf 105563317338136))) (node (node (node (lf 385055) (lf 105565599039546) (lf 385055) (lf 385055)) (lf 16040468655) (lf 6510157849) (lf 14093884496544365527102)) (node (node (lf 7822230220957683957892) (lf 16107823216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8389140539) (lf 6510338129) (lf 3391797)) (node (lf 4228112407) (lf 1630403) (lf 7449976939) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1695823) (lf 13577312605488510992432) (lf 100066027552796)))) (node (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (lf 127555161342116) (lf 132506252353737) (lf 974947)) (node (node (lf 10805715081) (lf 117660629778496) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 68725718491165) (lf 1157564759124345056)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3162443)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 132507057873125) (lf 12080701492))) (node (node (node (lf 1237127) (lf 12080144436) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 14832804037) (lf 138553767657652)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 3557187605) (lf 139103053717661) (lf 3547567)) (node (lf 120409073885339) (lf 105015911309487) (lf 130857454854342) (lf 3490145)) (node (lf 7084274890716363292816) (lf 745551) (lf 9298240007368016167084) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907596) (lf 712789) (lf 8523833403)) (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (lf 104465886920854) (lf 123710025195679) (lf 3277089)) (node (lf 121506572181645) (lf 141300197630113) (lf 7584161865) (lf 3457393)) (node (lf 12148056227) (lf 6241755205) (lf 132507192058031) (lf 10201194520))) (node (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 6376104027) (lf 140203773386943)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 8389091373) (lf 141302345490593) (lf 3424567)) (node (lf 10805829787) (lf 55531042021381) (lf 16040960235) (lf 3416479)) (node (lf 10846928735012479320070) (lf 909391) (lf 141303419363565) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 1712209) (lf 141303419347177)) (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 1810525) (lf 140203706269886)) (node (node (lf 87421443301523) (lf 131955623329876) (lf 87421443301523) (lf 87421443301523)) (lf 4362444829) (lf 1153045214564941984) (lf 3350935)) (node (lf 12819095707) (lf 117111478853765) (lf 62129722712165) (lf 3408255))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (lf 10994520702001000833058) (lf 8855378520966094717072) (lf 1007667)) (node (node (lf 14027202705) (lf 138551351017536) (lf 14027202705) (lf 14027202705)) (lf 12953460881) (lf 139103053766869) (lf 3187075)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672815) (lf 130307497435301) (lf 3178833)) (node (lf 123708011454623) (lf 1646665) (lf 139104127639725) (lf 12885426183))) (node (node (node (lf 9731907717) (lf 116560312827956) (lf 9731907717) (lf 9731907717)) (lf 97318390292645) (lf 6376054855) (lf 8523800679)) (node (node (lf 29138736029701) (lf 16107724912) (lf 29138736029701) (lf 29138736029701)) (lf 34638307581975) (lf 9298167940976408625308) (lf 3260687)) (node (lf 981886983952621714) (lf 140200551833775) (lf 130857387475110) (lf 3539301)) (node (lf 2886000675) (lf 1679555) (lf 1957999) (lf 16912539772))) (node (node (node (lf 918820095555379332) (lf 117659958689846) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 712729) (lf 16980484317)) (node (node (lf 117108257235077) (lf 14362001487) (lf 117108257235077) (lf 117108257235077)) (lf 12752216234) (lf 140202699612319) (lf 3227943)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 16175145191) (lf 3375481)) (node (lf 11611185285) (lf 14832738501) (lf 9372026984762366017742) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 68725718605853) (lf 141304358904033)) (node (node (lf 118208171548823) (lf 125358687682646) (lf 118208171548823) (lf 118208171548823)) (lf 8389042221) (lf 6913040483) (lf 3547567)) (node (lf 14966841503) (lf 125908377182341) (lf 62129722662989) (lf 10200743943))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 5570224147) (lf 1695811) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 139103322218709) (lf 3260675)) (node (node (lf 87971199107208) (lf 139653412798566) (lf 87971199107208) (lf 87971199107208)) (lf 106115691405471) (lf 108203214782563847118798918) (lf 3227987)) (node (lf 106113677893777) (lf 128107132035269) (lf 139104396091597) (lf 1105999))) (node (node (node (lf 10268844169) (lf 126455917625396) (lf 10268844169) (lf 10268844169)) (lf 130303739125925) (lf 122060220711062) (lf 7986667575)) (node (node (lf 46732801187861) (lf 13422420040) (lf 46732801187861) (lf 46732801187861)) (lf 11437512780695877238806) (lf 69825498701855) (lf 3211543)) (node (lf 6241394717) (lf 9371810785588483047582) (lf 57731273498697) (lf 3359083)) (node (lf 93469629776035) (lf 1925327) (lf 62129856897071) (lf 98966247473176))) (node (node (node (lf 385041) (lf 131953610063926) (lf 385041) (lf 385041)) (lf 7449600047) (lf 696393) (lf 14093884496544902529118)) (node (node (lf 117110136348821) (lf 15302516836) (lf 117110136348821) (lf 117110136348821)) (lf 4362559541) (lf 9371950412022486253726) (lf 3178801)) (node (lf 6375612447) (lf 680003) (lf 15638241481) (lf 3473785)) (node (lf 15369281669) (lf 14832738445) (lf 1974385) (lf 139648178307096)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (lf 15637815461) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 9731940489) (lf 12885549120) (lf 9731940489) (lf 9731940489)) (lf 16174686383) (lf 68725718556749) (lf 141304224686273)) (node (node (lf 6715326495144419672198) (lf 139652339056726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 59930162520133) (lf 3293511)) (node (lf 35736342732817) (lf 8412670172895966150788) (lf 62129722466349) (lf 11543085063))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 5704818709) (lf 1876181)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 139103322218653) (lf 3350935)) (node (lf 120407194837147) (lf 140200686117047) (lf 131407277777095) (lf 3244383)) (node (lf 123705863905425) (lf 1044949476249747592) (lf 130307497500845) (lf 14362001415))) (node (node (node (lf 7379382255801213173892) (lf 102266795671606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 792728653582860428) (lf 122060220711062) (lf 8389615707)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 12752183462) (lf 105784551419033653416149022) (lf 3359007)) (node (lf 86322065875085) (lf 1441187619047604256) (lf 7584161893) (lf 3375473)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 132507192090855) (lf 10201096216))) (node (node (node (lf 647199) (lf 12482797626) (lf 647199) (lf 647199)) (lf 11745452199) (lf 794649) (lf 14093884494345342271550)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 3959857197) (lf 12986944728738600452128) (lf 3522869)) (node (lf 6375596055) (lf 1613893) (lf 7449960547) (lf 3219847)) (node (lf 1368103) (lf 663631) (lf 13577312605488242360368) (lf 102265050841116)))) (node (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (lf 1044931881714614408) (lf 123709085524113) (lf 974931)) (node (node (lf 11879456905) (lf 123158187999296) (lf 11879456905) (lf 11879456905)) (lf 16174686381) (lf 105180088500219139439820828) (lf 1157564759124345024)) (node (node (lf 10330320810210796666888) (lf 138553498501216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638576148511) (lf 13134568226422340206628) (lf 3195211)) (node (lf 106113677910173) (lf 127008023060679) (lf 139104396091627) (lf 12214255623))) (node (node (node (lf 1368199) (lf 13087703092) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 121510330671253) (lf 1040503)) (node (node (lf 29139004465171) (lf 15301640259) (lf 29139004465171) (lf 29139004465171)) (lf 3557072917) (lf 139103053652125) (lf 3383707)) (node (lf 102815008776339) (lf 105015911309471) (lf 130857454854310) (lf 3514795)) (node (lf 8265006124671624773776) (lf 876623) (lf 8855504637150434525356) (lf 15301927012))) (node (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 1062944631225090188) (lf 5839167513) (lf 2072701)) (node (node (lf 86321931657349) (lf 138551887888456) (lf 86321931657349) (lf 86321931657349)) (lf 104465886920854) (lf 140202833862871) (lf 3326241)) (node (lf 720662262378037388) (lf 106115624206496) (lf 132506789404901) (lf 3482023)) (node (lf 15369281699) (lf 7315628109) (lf 140203907735727) (lf 13892780056))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14967087323) (lf 140754603065566)) (node (node (lf 30238650327059) (lf 117661971955796) (lf 30238650327059) (lf 30238650327059)) (lf 8389091357) (lf 141302345474257) (lf 3473719)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 15906726059) (lf 3441021)) (node (lf 10847144907794593103878) (lf 1712335) (lf 132507192107217) (lf 109961632350236))))) (node (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 8389140525) (lf 9445746397716005126304) (lf 3375425)) (node (lf 14966579355) (lf 125907571875973) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 8855446076609906966672) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174817457) (lf 121510733455517) (lf 3195139)) (node (node (lf 720660063086346376) (lf 139653278580836) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672799) (lf 1062977070777794724) (lf 3244369)) (node (lf 88521223381137) (lf 4899528773) (lf 139104396091621) (lf 12886007872))) (node (node (node (lf 10268778629) (lf 117659824472116) (lf 10268778629) (lf 10268778629)) (lf 97318390292621) (lf 52232641372183) (lf 8523800663)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 1826911) (lf 3293455)) (node (lf 1286173) (lf 140200551833759) (lf 1908841) (lf 3359079)) (node (lf 11208532131) (lf 1794253) (lf 62129856929895) (lf 17046757502))) (node (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 6510256201) (lf 140754468831452)) (node (node (lf 117110136316053) (lf 14362992726) (lf 117110136316053) (lf 117110136316053)) (lf 12752216218) (lf 140202699579551) (lf 3309863)) (node (lf 1302559) (lf 140750441808032) (lf 15638257865) (lf 3408249)) (node (lf 15369347237) (lf 15906480325) (lf 8855513644349823500462) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 68725987057749) (lf 141304358904001)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 8389042205) (lf 7181475939) (lf 3178821)) (node (lf 1318945) (lf 8412670172896167502018) (lf 62129722662957) (lf 10201653272))) (node (node (node (lf 7231862348606289805445) (lf 131952938975276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 2072805)) (node (node (lf 82814444134824463330082835) (lf 1597519) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 123709890928797) (lf 3285391)) (node (node (lf 87971199090824) (lf 138554572243056) (lf 87971199090824) (lf 87971199090824)) (lf 140200686117051) (lf 108203214782563847118798886) (lf 3391829)) (node (lf 123705863938193) (lf 1044949476249747652) (lf 139104396091565) (lf 1695879))) (node (node (node (lf 110511187435657) (lf 131953475846196) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 14899929238) (lf 25233899624)) (node (node (lf 46732801122309) (lf 13893173320) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503480342) (lf 69825364451415) (lf 3277079)) (node (lf 88521223397525) (lf 9371806279240076607646) (lf 7584161895) (lf 3391851)) (node (lf 1351717) (lf 1794243) (lf 69826572574767) (lf 100065759117336))) (node (node (node (lf 647185) (lf 138550679928886) (lf 647185) (lf 647185)) (lf 11879702695) (lf 696345) (lf 14093884496544902529086)) (node (node (lf 7822122132367603810436) (lf 15436734566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362559533) (lf 1843297) (lf 3326257)) (node (lf 2080595991) (lf 811075) (lf 16175145161) (lf 3506553)) (node (lf 99517413499013) (lf 15906480269) (lf 62129856946225) (lf 94568469331996)))) (node (node (node (node (lf 873787397950718084) (lf 102266124582956) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637717129) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 10805715085) (lf 13893107776) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 51132995575837) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823350956091) (lf 55531981545509) (lf 3342663)) (node (lf 53330676293657) (lf 1630279) (lf 68726792429645) (lf 11543830572))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 51132995510293) (lf 1876149)) (node (node (lf 84672462880915) (lf 14362001475) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 139103053717709) (lf 3416479)) (node (lf 102814874558611) (lf 140200686117039) (lf 128108608413863) (lf 3318163)) (node (lf 123708011454617) (lf 1044949476249731208) (lf 139104127393965) (lf 14362402902))) (node (node (node (lf 86321394720901) (lf 105565330604086) (lf 86321394720901) (lf 86321394720901)) (lf 1062946280693907620) (lf 6510272597) (lf 8523833451)) (node (node (lf 99516339626131) (lf 125357748158536) (lf 99516339626131) (lf 99516339626131)) (lf 12752183446) (lf 123710025195735) (lf 3178785)) (node (lf 121506572230805) (lf 141300197744817) (lf 62129454227529) (lf 3408241)) (node (lf 10773132750418740527108) (lf 5436448837) (lf 140203907735787) (lf 13087473688))) (node (node (node (lf 647215) (lf 13087752250) (lf 647215) (lf 647215)) (lf 12819226795) (lf 598041) (lf 141304358887615)) (node (node (lf 30238247673875) (lf 16913129596) (lf 30238247673875) (lf 30238247673875)) (lf 3959857181) (lf 123710025212113) (lf 3359031)) (node (lf 6375858207) (lf 55531042054213) (lf 7449960491) (lf 3375485)) (node (lf 56628540137507) (lf 647239) (lf 13577312604388730732592) (lf 105563585773596)))) (node (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (lf 127554490237064) (lf 132505178546321) (lf 974899)) (node (node (lf 14026940553) (lf 125357211287616) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 123709890978005) (lf 1157564759124213952)) (node (node (lf 84122774184073) (lf 139653010145376) (lf 84122774184073) (lf 84122774184073)) (lf 69823216705591) (lf 13134550210374361710628) (lf 3244363)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 132507057873069) (lf 12214919222))) (node (node (node (lf 1630343) (lf 109963242962996) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 14832803989) (lf 974951)) (node (node (lf 46731190509587) (lf 15302418532) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3162383)) (node (lf 120409073901723) (lf 140200551866551) (lf 1071984270166769830) (lf 3375461)) (node (lf 1335331) (lf 745539) (lf 9298240007368015970476) (lf 15436144742))) (node (node (node (lf 112711552868493) (lf 12214460470) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693858444) (lf 6510272585) (lf 8389501021)) (node (node (lf 99516339658901) (lf 139651399532616) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 123710025162911) (lf 3227941)) (node (lf 990879889489084564) (lf 140750441922736) (lf 128108608659657) (lf 3359091)) (node (lf 99517413499043) (lf 14027432133) (lf 140203773485287) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 14832853147) (lf 140754603065534)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 4362510381) (lf 141302345474209) (lf 3359035)) (node (lf 12819112095) (lf 117111747322053) (lf 16040943787) (lf 3473789)) (node (lf 11745419427) (lf 1695943) (lf 132507192107185) (lf 10469629980))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a64548c3030fed28560298a1489f704b427d81b50c2e2a3e14a808a942b06d450a4a8b94f211c43fe846908ea118440187c9100a2a2c405854b151b18d44044a8b8a8e1fec3c9839d142e0424540801704061502540c049070a0eca53cca8114f2201a540ca810c9d2a2622483b0950f0aac14b808a950329f4408863f0c82190c40588050fe6137454087c9150b043c2274a8388da1ff2540c4770ffa29fe1ce844a94fb18f4327471b814209cc04546a58d4a1c6c1e04a7994f229ee23a87c894f3193c31f86410c8611c440588050fe61ff40878a168ceb143428e46738746159c1cf45738ae615d428d46198cea18643394a778c3e18943384a758bba0a5430a4a73835206ac44e4a7185322932537c649063e0b2a509c1b7142529b652d808b14d704cc19e82e694b708ac52d4a4f8456293a534c27b0441299e2e585f094cb18c43ef4a63873a1152530c1ff0399297e09b80b694bb1c741e04a5b86760b9252cc91d14af0c1c4144a1b9162286a52ac3410686022a529c4691139294626e8680949f04cc0454a4d83b20862525c22d05d529260d58126943727e42b68a1a8d6b1ad43914a038656280a523c46911d129160bd8a2985ce0bac0bf8a2894870a340454a41867e0b5a51fc20506760b4a4e3c4b50356271a51ec631101d28ee17f82ed102d28e619b8339011526b611081c704451d1e4d68746946f0ca416b4a3586061faa519c22d04ad28c614a8220945f0bfc1818830945b0a740f38222945706ac0964a2984ee022a513c1dd043d28962c1861094470a742d786169443078c50fc29d04452876104821e942b106c1da83ff01160a54110822304fa285250dc3c307fa0ffc1ca83b09433116c4234a17873a114235bc6b71415285620d86110a4a0eda509c69706cd28460ec828d03fe0872507c20105b11bce32182ad0de60afa506c2ad057d282e286854b0a3d282631f89ca940f27ac00b4a0584aa095c1f7806494070cb404549fd840a27f2500c27113ff05fc04549fd86620b4a4fdc293040a08824fcc3fd07fe0ed24fbc633114927d623487b893e70a4c04549f18eae27be3bd874093db11a442249eb86e20dcc1d949e9865e0b9a4f3c46912012796197868093c70ed41d983df072927862d582a112eb106c34c86168d6f1d0435b876713a11c2e2aa870a8d731ae43b4864e8e170d5438589750c9d277e2aa864e93bb0e742a046cd8d9a1b4e3ba86d293b7276c14c829d1145276e40c82a7105d26264c4874093b30a640f1821893af079c2b6821c93ab035409549d38c6a21124e8c54b0c9d22d645a8016939f18e43e649cd88360ed24e5c54f0c9d27263d988e30115271e20d850a928f22ac3d489468e871dac3a149c590ee1e8c00b49c38d1222724e0c851137f18c442249bd913e06dc48b49bb836e04b24d1c9a311ad26e631987cc936f18cc4dac639120d26ce2b681eb043d26c61538614935f061c0a149ad8f061d524d5c31f0ce117362e685c7135301e41e086c1134f1dd438e473b8e7a1cea4d2c99f0ea9268e2b588da8e931dac3a449a1820e0b5a4cfc7830f0126763b587689337158429e499992ca1d924cbc183016a04524cac4c70cd9264e3c386fb8ed61bea4c8c2090a81263e0c28482931712cc25183d492fb1aec37a46bd8d7a19f42ec88d90a96235c3d488cf11560e8431a844b11a225ee22d88d292d706d404549678ebe18b235ec97d12ce237433e896b10ba1af4340497388ca234a35ec5d911b2192c3d488cf11560e842ee83150c9e1d943b386bd0d6e1bdc3a0898b11260ce4197808b10f20aac15882cb059203d40fa8973009a25ec3ec497391b208640f18973103d262e2ee85d911b2192c32787670d6e1de43b286bd0e8e1bdc18a85c50f52233c455898b131e0b240fa82f3060e0c2443c881f0ffa0d0c0f1829d0116087402d809b008a0954171822d02ba035c00b4973839e07ac46b850d12e5263e32587a9119e189431482b10a5e21e40fa834301160aa41838309103e1ff40f1805b043a095412f809b05c6160c0b084850cc1262e2ee86030bf2262a4c6c05b04bd262e183898a8d9301e435a86c893171ea4467881f03c60bcc184825f10f21ff41a1805b01151bce37989898d6e1d9c327498783ea08624c2c05b014d25f641f896711ba25f443c8681065e0c0c44949838396083a4c0c1a50372022a4bfc2a7043525f64b382f911b925ee07d845511a525e637b86bd12ef1d9432749758d761dc24b5c96711ba25ac34049738b3214724b8c25f04b6072411d496f893e12ac1ea496d8ef61de24b5c33511260cfc179887892d318e446849678cfa176431888d10f52233c45583a108b6112c46949658f061d1a4b1c7830ded1aae00180790d4e1dd436046a980061aac35449618d761c2a4afc0f50595257623488d08e5f1dec397495b80fa01fc1a4495980060f0435487630e3d255e22d88d092ab0f4c26146b380061ad435949538ef21dec3b349518dee0b2a4a7c29d0c1d1bb635f87730dd92536171825a929706bc0cf808a9293177433f494783b607a400b49458aca0824110494387a2005a4a0c1f90b9a14ba49ec93d08c224fe23888d2927b242c23188d49277118423a87e0927323f423088fe926f21ac2a7886c926b24d4490854f124524d62aa854b125121a6434855510d9) (ReplayFast.packedGroup 6 0x2d5451c869b06cd01ee32e843109822d24587807b00fe0a7c027805b014e0f8425f847f02ba034406e8017169707644d68a7104aa159c4c149e193c22d2c5b24abd8c7a2af25b2c46908de1f8a5a5c053086227845a544c588d213125b1ca4f04b52d8623f82e696ab0f0c1e584be969b19043218864930b107c4c24b4b8cba2c3c26082a70ade2d2a575c05b02b927864f08aea965f2cbc5a64b1b814e0fb402d84c293c31a645aa82a1083615bc30b859f13c200e420d86990c2a2cbc5a6847f08fa14244c0827f04f20c3c17c82e916b9278634c841b05422d542b7861513c22d84002800b03ca2d3410e847d04fa2c6a5b0c41b0ade185c1f5843116c10e561b8839496c32cbc1ca83b695d7106c34c84310cba20743cb882308b611bc41387cb1692142423e84df150e2baa5afc45b104d2d7643b898b0fe92d6e01d80390f2629243c74b59828e130a5aac2a10ade2c4a575c56f16991da642b8aeb0c86193c17c88730eca1e0c37b8769061a20645298b59019a031c3fb87d30966014c5aa4b5985f221cc44b88910de60c3c0e787f70966128c1ea822f04ba2d5e0ac82ea96ab0ab444b8891017203343fb84a314920f5407a822f05960c54172476b8212113a3b4c643061a206444b889107d61da444f85a307aa0c3c3fb84a314a51da61f58583061a20643d38897090a10c432e851316ae15bc2dc83d312aa15ec32784bf0ed213bc3b5877d05f219844398651114e116c237889b0fa6137453986850cfa0d041a184fd01160a6c5aa4b5787d6160c44b8891090a193c3b487670ed61dec3be87410cc20c3c31086510fee146c453837508d2116c237889d11361f4c25184dd00a60f541db857b09fa19f25aac05b16392cee0f3852696432c8459d4aeb8a8e0c3440c87a7112e2244234845b08de227444d87d300a62c84450854f0a96276c44f81e715d52a16542889a96a707d410d4b5188060ffc2a14b4f840a0b525a6c6150c2e0fac2bd83d49697088401e8ad2969306a40db84c0968f00a40794b458a9e156c46c4b438312022a59dc39d167612fc5a0c47d08952cfe104855f0fc92ad631e8ab4967b014c0964b21873a2a3459d83b5159a0f5427b841d0bc22c842294b3b87ca0f841d749958b8a265259cc053025d2cde1b08367031227ca50dc65d07860f2c2618053143603740974b35807600e44dd4b3386660cc40454b1f8d22137458f85089663190c4354b2f86e20dcc1d74b2d854a27ca1a3c345068e022a595c41d0a112ca626e8a84964f11b422d88931136014c592c10f02592c8e1048aa6964304340454b1f883a28e43404b1d809a029a58dc9810a112c6623687d8962f11b444949558792255258ac04d025d2c4e20183fd0c292c461978364961f0f141e784be961b008410c44c588b6242a260c4c5078e1302585c2d5040a022c08582d6961300ec01f8454960f0a9c1b24aeb88de2baa582c05304452c0e07a8b01898e113a57fc57f046d2bf602d8afb002e01140f280a704aa105c11783d495f70764116825495f307641018af7845a073257ac1cf03b20794506801701722bce09b815e95e3081c2ed853c95df01441104aed85a20882575c22300a61f4a574c6510ce12b9e02d81a702c91a8e3b986a300051c463b1871095cb0c541644ae384c617ca570c05304412b7e2ec853a95bb0a641af4adb81360074091805495b30fb40324ad78606229a391c72307812b5615682cc93ff0b6416b827b13fd2b4e02981a9025e26b4568c0dd01a2005a567c05307652b361ce853a8d5703e407b86aa95770ddc55d464d81f619341654acb853e0a3c04546ed85161bb403c46d191be11dc3f646bb8d761b42360c6c100f12b261cc8ac78a1a14b2562c18702892b0e2db8aae958309ec1a74abf82220b6255ec64310e11c7e38f83c09577143428d4ab9821e11422abc3770aae1482235c46b0fd92aae05a8aaa956f11a448f4ab58c7e24b2559c10f05ad2ac6026812c8243048410c473184020b52390c7310d5f0f043578720955f018c12f4aad84ea072c11d4aab83060512554c22f04b925ae0d1896a954f043c16c455f873a157c2a04aa58ac2086a551c033006a0b32550c45b121d2a7e19482e6953b02cc54dc47f02852a660d982a506c92a5e0c08a798142022a0f0c1f103c2005a27dca7909f61ff42ac880908da2a5631a88029517043422744fb94f22a2c27d4a158bae148e2ce860c89f7201c2a388010ff613ec2918805073a2854406841b075e0ed45468a9507aa175429d4a9586fe200c23780530f912a3626b844a942b0e742a388010f2615544048541040e18d4401846f0f92014c1da841d0116137c225452388b6200c291880d0aaa2a32291c4fb0a8e148a4b7c10b0115148e40384650f92106c400845b10061fec02983b7070a148c4b78a95142a1fda54ac699036e142a549c651147928563188639101e0c0c3f8452390021e4c2ea852301aa14f41038a150c2a1a643fb86110d26167c40783070fdd2856154808b034604ba291c5d50ff61e4c00b82030a7913ee403854710021fec3c9880b0a9e152c4068809083613ec40283a308b60ebc1c1880289f7153c406854b101218d4401846f0f92151c403841b00a60edc1da88010f2618bc31b8523101e1fc450a84df089213ea50ac41b0f26113c0868a150a12)) (q (ReplayFast.packedGroup 6 0xf442dc49858142280238ec29b14850a8e1518b988983044416b448f8e3a1304247496780b61b143afc16502c200a409b80f085471d7c15187a7112e11a422d889d113606d408789fe8ebf2c9c151c98b05462e62247c48f02ca058412a813b026e15f407883d5003a0f8c053471d84ae097c1168061002e0eae09b82e685470eac1518b8c88a71e0c4b342a3912e1e9c229871d054602840cd8a428e3b091c17242a38f4e224403d871d02c90a4615182910115114e2298b8c8a5703d40fa82cc88a7114c2348a7288a71e9c44b889100f6114c38e8ae702ca094c295471d81a2037400b853f845a0b92229c4530a7e1c7412582e48e3b2d8c0b0453f80b62b9c12d80d101ba2e22295c453091e130612782e4891f0584527825488a7097c02d825f04ae0184115822d0116005c09980d1020a02da1d5c48f04e201ec260834902fe06340c48469113a11b422d85031126226c22983ab0259130613887a7112e130414d808a898305fc0c28161048e0baa247cb8d10ae13043d388970cba123c0d581a714aa1a7a247c48f10ae13043d38897112201ec529852b0d1a2954451805b15ce1b1405c80d1039e07843798555113d14ae18a88570c8601ec32e88a70d3a19442368893083614fc263818d0ce20d343c0827f0f061d943bb864f0cc2151c512448f971a123c539889d10ae130432187a7112e224403d865d0a56193c236845b0a8e224c44d875f0e3a1a723afc67914aa1d4620e85028e3b014c20d853f130a0ed40c68449011629245088ad08a57123c539889d09820c5415686430f4e225c03d865d0eca1dc43c1870d0dee1d7c3c086f505920b2c57e80f514aa229c34e865115d219bc263853f0a55174e1e085d30e3a1dd43a8453f8836140a295c44f0b8a07d43d388971122226c1cf84290c5a14ac45085650a7d2e7e4cf876495fb016c57386c513af02e40e78a0c8983190c03d8a5309de1302362c16105c60952260ca730d8a0be426088728d8b1e9c44b864f08da14142858893031a014c20d841d1146022c2aa827b13ae227a260ca73113a0c5432187a7112e22443b287830f021414263818d15d2229c1a084d901162bf40688ae680f70c3403d84c110321b145cf846f17421f2a5d1c04702592e8640c88230f2e0a945854b9f90461e5c1528b32973b013458e812f07da008c03546c58d8a2dda3d1c4c708951b163d186c493eb043c5af47a386520be440b44c180f61e8c4fa829909812e6e22d846f0fc121de08982d689ff0fac1f6825a898321dc32e843109820d7427f835e90ef0ca432e843116d6255443b84c0973311bc3e94b978bba184a5cac20905b127d63d1898b861e1fda3d1c07b13ea262c14c87a29727043c2264b7981162d9e01d803d05a51e8e0d8835d05f20ca43d1846f0fa11e8e194887d0f462ccc218865d056e2d9c5ab498b93ea225c448898b17262de4138829b0f4e225c03d808b067a2e325bcc9f5112e22444c58b7917270be44398b91845e0b925c7c5d70cfd2de64fa807b171e228c44b8891131612145bc85830b46227c2aa8953114e0cfc5c649538ca229f44a98660971f225c448898b0b3e2de644b889116f22e3617c887296ab079c3f249f594a627d414c807b14a619742188b5508d213145b28769021e29cc1ae812d009e2cca5c5c3e107d6184a5c4c22d002d10d62d5852680f70c3403d843508da207a5c3c57b0cfd2e16026812497070c3c17c87f49703050c1734b7f8ad6185a5bec32f0d052d5e2368878886b10d403d8b4988da254623787d8886b01ec21a877988da217221ac9510ef201ec2368435161f0be443c443588da19742188b49086a0c3c3fe443588da22ac3d488cf086a0a3c14f8a03161d10d623688cf1156262c1178b570c862de412a85830b3e168c0e788db11ae155432786f30ece10d45bdc77b0e8214825bcc98b045e2d5c12d495180f62c5a3bcc07b0ed11b761e086b50db91dce0fa82208d7f1afc03c476988da11a446a46d78b8a151235fc6bf0ee61b5a03dc30d0ed201ec3bc895116ef11bc3e5495192a22dd6237830f0f91254614c895108de1e3a5b9c07f00fa0d3a4a8c4310cba2c7c4a88b7188de2dbe17c87d0963f11bc3ee4951894606c44a88a0306b92c6e0f2825492a310740288b1a8ef310c432e8b49163e1de440a895116bb0c3c3f7495192a2208c3cb8293054a014c04589bb021a2d7a4a8c2ad0f2e207432e84311692014c56989bb0a8e03d4327835d0eca0c543c189508ef319742188b490ef22c7e3218b4d157a1e7c4308b1e8ef30a643bc4b21821a137c22649e188020ff428446c58cba10c436247798cba10c45a4835d0cba10c45a482b716ce1de44f08a1b801a00ec002803901e6049a4f0c65d08622dac4aa8a0310ef0be41878b5c8ef32cd415b865d08622d9c50d845b13c21214218865d16da2dbc3bc877b0ece193c2a3854f05f221f443b8881110e014c5904b6f85f221f443b8a39111a1944330858b110a15b45694b6d85f2222250dc2b70cba2d9c5a48a1b14052dae1e183cb09852da607a812896cf2d2420e804f014e016c02c89bb025e02c4079407b96ca0c3403d8469105101ee3b4829900f52c3e045813305d208b41238ad102b901ee186876913c21974218807b0d8b2d241ae44bf8ea61b1203dc29900f627d432e84311692) (ReplayFast.packedGroup 6 0x177c2c04a5385360a345bc4a4f845a076410081cc948f03540838105024a28fc026808a948b0ca4521c29906b928b61c6802d0b72097a512cb91002527ae47484750fb922ee45d88e892e7233c23888e892771104465c0b305cd23263ba84650ea5231643388c188ea1f3a45fc93b121611943f148bb88c2239a45cc85d08ee1f3a45ac8b512e61f6245ac46308ee1f82458c8b10fc611dc46a48b188ea22be23887d89157093c126802e91231ef4173485b867e0b9241ec045014d0a3e147829f10390416082813d016d2076501808b02660ba23fdc2ad05951f5e15682c88f7b05041e747b391c608b4117800b0f5b004c3ad4797845608b41ea808a8f27225c117800b112e08b411780130ec1020e04189ea802f1f0400b47838f721e0a3bdc7c50ef51dd63c787748ec71e7c3b147618f4e1d823aec79b0eb91d6e3d988b48ea71edc3ad474f8f7e1d4a3a6c7930e9d1d2e3de874c8e7b1f1c3a547378f2e1cf2396c7a90e6d19ce1ff86728e0b1eb43824373807e0dca33bc27f0ced1c3601e870c87470ffc1d1439f87fe0e7a1d0c3ff07410f563d7872c87370fdc1b5839a802b00541ea400b80160f52009c01307a9005e46280168f0722ec00b477b9192005a3bac7d7002d1d8e42d80168ec3224400b475d907a005a3adc8b9002d1d4e46080168e9f1fec00b474d917e005a3a5c8cb002d1cf640e80168e6f22ac00b472d9162005a382c8af002d0f3e1e7801686e70dcc00b43c5878a005a1b8c371002d1bbe38286ee80f31cdc03c40038e6e000a38ac7370e291ab63a986ac8e531d4c394442f8ec610ba372c7630dc91b7e3b186de8e271d8c38947198eea2972353c7750d4d18b63bd862c8d871dec36140af8ef602ba36ac73d0e311b2e3ae875a8d8f1d743a545798f0615e20bcc78302f118b63b0862c8af31d342bc46c38e9e15e2217c72d085d05e636a8178815f1b2c05740798d8e01e2358c6c300f1000e35880028d5b1ab400146778cee15ec2fd85e8942b00ec59b4a1196262cba355c0330d55174e1fd85d293d7021c52249e393d6278a4e8c63f13a1250632589409403158459d49b38b4a2aa24d3c687142919d62a586748ce70dcc3394997856229ba4c1c56b145924e602989b283f700d40fd41fd806a07f2217c36d085d103e1fa840e89ab0fe426a437d86d20df21cdc037073510361fa840c820700cc08147818aca2bc23afc33f0d091c6e201871a8e83100454b439186e20e4202ac03900a910961fe8424884f0ff4213442387fa108a08bc03b022d046601d8118822b00ec08a470d84ea260a2f3c4030bcd083e01e820e898b131449c44eb880213aa1c7c371071d0e4e1b883928bcb100c2f245e9880617a2276c40109d913a620084e887470dcc1d1439f86e60e7a2f5c4030bd50e861b983a08def09e457f46f580722b6a304c1571539123e01d8996886f10041fe860885471a4458841e183c20a8c5c143d18b96143429743318d22137428242a380f60f4415181e116e90a8e15186f503c20a8c247843706611ad61ce8ace886f0c3c27d87650f061bdc156835d062a280c16482cb009a07d407a8221043204942a38436897f12fc03c448f8c860cc618787f283c3078458f848f03c20a8c03d8431056e1c341ae833106661ad4599470d891e0a8c37ac32906b9123e24781e1163d123e24781e116e10f061e089a70e651b1607d88808d4f1a9c00146b580b605840b280b3028a03c41e9800903ca1d02247c78103c20a8c03d8431056e1ad41b186910d322af437a86c510b6123c3af81e503b2092c00b813705d11bd6218864f08de1f5c3f4848f0aaa2d52362c2b7086201ec15181e10d6a1dc438686f50d8a004c00580f102ca057c02d81330116262e11582e492cf024c376478183c22d923a0c23b04a91ba602282188d8b0adc57a848e8d6b259c50141e180f60f440f046098a0623a21e8c40107fa140c52341e1854601ec32e83d106ce0d74194833106662ccc02d8ae702c2034406e8145078e0f4c1e78971002e182434c85b903c209540e5804d14e1182615183d106ba2ccc02d8331065201ec0b0833315ce03440a283d312e20cd41b3865d0d36182458e43d185460f441ae44378172073c37943d1854601ec3628a39157a0f441b3846914021a6435a86e90172057c0c2834f04ee095c0e781e705f2223444488850b16155432789530ece10dc5bd46e987a21b1451c836708d2280434c86b50cba262c03186e904ee095c0e781e705f2215444488850aaa1bca35ac65d1316018c55e83150b06094c35a80b902be06141a7827b043608642a380530c9e1d943b387830ef61e043a082f9111a222443c86510cde172c15e88870aae158444246b58d6a1ba6045818d031204b402984250a051ad655e831504c209ec10d85470c9e1d943c186f70f020be442a888d10ea1e8443d8889055a1bcc16486510cde254c0e085c90b96122424a81fd07821ad4374498b82c205944c5818501660d3c0a28277078e0f4c1e7825503c216e2500c65d0d3622ec3b4856f15a5262e0b0825b030a09dc1a746c587a201fc03e805b15ce0d3c0b080d101ba05141e383d3079e25c436280168dff1e0c37f46c580fe2c740268b4b06ce1824348842287a31974501805b15ce1b140b080d101ba253458e8afb03ce0d9c30483e3002e))) (q (q (ReplayFast.packedGroup 6 0x22460a08011000e0f4c4488c7905d532ce1048cb2997b0a946344cbb86520b52374c1e50dd132e610489dd8ace277265bc4cb09922fea65ac0eb01b21d72659c5610a8132c601d803f08a132be3a4878716e132b64fd8205052632b400f821a873f00fc1cf4cad80fe01544fd4cab966621dc0454ca9840a0cec16a4ca7897a199a652c1d30b1e31c2651c2a5008a088a650c35f06c20a4c61d4c9f8ca2162c3304b3b8a9a2cea64ec13702c5326e16c818905a932663f587cd06061f4a64bc6510cd932561b3835f066e30ea3a3c7470be1324e01d803d05b13246102834505a9323e14d8045191b07941114c819902214417a883099030be417d881298cf02d4633418386520b5c16a820519020a940458183153d322e1ce8acd132a112a644c1ed0445321e37b8684990b226c14388269907227c143882a990330ec1ae4c7f873a0eca63ec78518f725b43304c7984ee08da63bc32906bd31d619b894898e7162c638c50d0a921472636c58b0ca231b21e8c64507a131b6330864518d931be20184010cf931b62e5877712ca14342a4852e88bb117444d4c6b87860ff41ff8c63075d31a6028822298cf060c08b44f38efe1b2c3bb899f0a92172c53384f30cd9319610582d88a6f14dc1d04c6380420e52630c21b013a087a62fc0cd01861f7a62ec30f0602229262dc1ed03ba0dcc2a046a590021a9253cc17b14f1150e2b3839d0a85316644682fd1021315e13b827b039911561ff840108a93156059848298a7189c28d4a139426314c43f4a13942611a44414c53861e18c44454be18a1e2f82628c2a505262ccc04582db82160b6a61ec10713a9284e509830f1115284e50987d108de30f2509c30110e61c3c18588168e1f0a6450946a38d461c3c1be4c4f8bc60cdc33f4c4d821604b2625c12f02fa04aa624c209044204bc095817d151d311e10482d494471a4c51146a983a21aa261dc1ad187531162ea8acc9887175429e4be984122fa2618c87d095230c2620c29d155d30fe2af8880987b18c443f4be98ab615545f44c3b833a022a61cc15f02ba0fb40334c37861a18dc41b4c358b56079c500825f004e18d41f48390986706a41b34c31897a2b42617c87908ee1f42616c4dd0d1a19f2615c5d90cfa063433f4135826a120a614c56f0c2904560c58114984f258c4b282cd0a6203d41cb845095e32bc43374c258f0a27bc28d4bfd8b162ff24c9c6490a8214ec0fa85c513261f5a60bc9ef182d308e310866098430ddc43c4c1f8b9e17244d44551803a00a410f4409881215445334c1d83ca018412f8255183715f411d4c198a9219142e58ac687a315241e84ac98c8e172c5644c1786ea146a60ac4510896062c058811498270f941ca4c1196961884296431b86360a141aa4ba18b0a2e82593c5cb1696186432b8b26981f03d42264c0d8cb219b2139c6170c1a09cc2f54bed8b1e17ca3a3c7470a5927ce6058bed166606744f9835e981706b4604c2a506cd301e4b28530980b258c1b68aa3059a0b2435681730d9e040a5ffc30305e620da13ac27517fd300e0ea82be98030eac29f877a97ff072c11b4a8f85522a3a5fec9f10a352fee1cd87130e3d2fe62c6858512b125be20d83b6841b2ccc16a82d7041a25ba5fbc2b3056a1a9a5fac4dd08952fce33689a50be12fc632883190c9219c25f7c2a106cd17362fb85f30816101c2e64bed96660d825f5c8d5073a242a4c6c29f13192fa6442855f10f12f9e07480d70eb5099e13385d297cb143c28d431d856203e418e4be38bae19f25f0c71f0a221aa25efc7910ff226a25eec2a103c12f6e38f87131352134c1cd4bd985e60be441c4bd7863e19ba5eac31f05c12f4e14185f297a311dc46847218b9219ba24ec72109392f3e40380d701d21e0a2c8c4950b22198245ec3f507f617c23ddc8eb117a1eec4d44bcd866a29422e3c5c70a592f2e15882ca979301840174bc78c6e24925e2c0610ef50c7618e82ca9787163438c4bc1866a0b525dfc8f7002a002c009877a977b131c20285028f5b238c3d64afd8b662bf25ddc5af0b6e2ee22d9c5a70b662ee647980150016004c00b4afd924623b42d6801500162bf25dbc327064a1b025dac0d701d21dd25d9c36d056221625d8c68b0d2e247a4e1c9c3114d2ebe5d789310d26247a5d7c6890d0e246a5d6c3f507f617d25d5c6970d2a246a5d4c31516952e9e39984d482d705ac0b68670899b0fec1fc866c86db0db41b784528647196c26683228643196c19085cf0cdd2e960f782c09743163438f4b8d862e2dc25c4c5cb0c8a19b2078c0b301e12dee2c2850f0a392de62e485850be50c8e191867095e326942f947ad80161eb2567c36706c20ccc5654725912e2bc2352c00b159d103e20786a50e492bd64218af496eb218400a800b00261d8a4f8c9f10be52dc632d8b4a96c714ec2a0827d0bd12d5633e827f0d012d2e32285cb0cdd2cee286853095a3002c5684b37830a06342414b2f8b5e199a593c4c9099a26a257fc823105e16b4366c00b0d992bf6009874a95eb0054009800b0eb92bc600a801300161d824c9c9930cdd155e2c7855695b703d44cb4ad3898e0e5c22646cd8026005439b40ab815604c4366810295a3005400989c4959f0054009874c8f5b00543d64aa98c920b2254ec5df0a752a5e0c180b5023129be02d825494bb) (ReplayFast.packedGroup 6 0x25fe47b88971a0a16ac37d424d91ee23cc2d588ed049208e427885830c0a342c430824d112e157632585470aba23ca126c583049a09242d586050a52342c430864b0e1a151c12783cb079a0f0c5be88fb0ca215bc37a88430c9e1d9c4b68661061e25fc35281b112e52df6200840316f9343615a80f70599342e20084030ebe23ec6858c7798ee225a685c8ed1a0f19142a3855d8ade233c327876713de153468344f191e623bc2ae88ed09e21594684c20916a115761e685ab0aba09d45a844f190c2190c47b88ef11e608e42c183ff079a10041e185130b8208b4124824f0aca13c43be899d0c9e156446789f900a61f74681c46519ff112c47344f18aca100c1fe86151a1223ec3288b5103ea0f2c1e683c30cc212142788319112e1a6447484690926238c622c6a5188a33fc4f54c4582c2059409b80eb07a913c63288661090a0f2c1e683c309e223a434c889706121a946828c450eca258c16380f507fe0ff42008503089a06ac47380fb0fb91bee471846d0df531162898c410ab21bee62288ce89e3190c23488e309e21f5c68144f18df61e1c2788ae89a130ffc56f4d0791c634161818d038c72210a4bfc48507960f341fe840107860d8c28382e311d205844bf4cff87960f341e181b7035223a44bfc4930d4908e647b8089079a21f411d82390392072c67f897f112d340647789d98aca2d424bfcd010dea210a4bcc2b112f2334a37ac97f058227642b786050dea2fba680c2f911ed33fe179887c92cf259c4774cfd8d161a0a4b3c96719f718bc4764cf988d2238a67bc46f11c5259e319884312ce33cc4114cf58d1631ba679c54f0c7e262465249678a1a153c31f88970f560fcc11e822d03b214fc14c88c1062a0ca412b88fb10c2160c2e5863310860ab432787650eda258c4b2899f0d960b2c4a086190be617c40ba896699e3302c5018ca098e3326c654808a8c3f094c0078009011604cc61c42ab855631c2167c0df05810b1e167861f058d33be03d88988e3b082c16a46478c8e211a129c22d04a61c7409982ea8c3718a430d82c88f4725944cf8c1917120e5c3d14b03960619c2676c58b12a533ae181885684a7094c29f471d801e1c7457d4ce984b609542c181cf0a39339e257850294970ab43264253845a003c525806300b600545018a5505d60614536834d18ae09fc129858099bb213c5a5884c99b7162c2904cd3863e2aa2525c13b1495325664a863910c532562348867036211bc23687cf10ba27c606f8b3891830cbc172443f86560ba2155c5cb13e1025666e8094827318541f1860e812b0254150835d02720254150843f0f3e2184501805b02c2253409d85b10b3e2dd209cc43f012a2154664886f02720be441a4139887e0254150879f10c232545f7835d16e61a64673879f10c205940af82c100c601840c2824b03be094c045876304fe04e42c08b74812b336c21f82ab02ca026404a86990a15025666d843f055605944338095025e2302155ccdb0556334a673c0df1189339618a8ae899c72af43274cdf8276058266dccdb054e334e1b3869910ce11a4669886299b710fc3cf886102be337c1e38ce31556336c3cf8861150e0d9c34c81291189338e5018133150e0d7266fc43f02ca019c66b843f02ca009c34c886708d211044314cdb830a3366153835c99ab1674333443f8f3e218421f8cd5106a336434c84b30362337c54382a10556336c1b04cdf99b206c434c8366992b1a3c64a8cdf033a2a1a670c06104bd33664338ce119b108ce195823299c3335431c883499bf0d9c1b082ab1471336e0c282c102ba00940334cd599b60d443cf886100f6218c66a8cdf05f20c3442a88150542167c117825b00b6207266fccdb06a201ec4318cd500fe1e7c43082f910aa280c119c23305c933760d888670352230266dc86f096a219c25d8cd988d2218a669c0e1118910fe66c8835087e218c669886f096a11a44334cd981da037c6684cd7854e0d9a66ac4b9094e2dd2669c35100f533463e7846f10c5333e1158254999b04ec1734ccb8afa0b925a1c1ad00ae05921c7c38f005d027601c836706c209c404e8b4295e7034c0d58af296d72dac21b41cd99360b540e682770695331e2d4859b177d1afe35f819895ef076457b4cb785d606346634c758b62167c5df4c6b8276058a61ac22f0b3e17542c04bdb8276120a516c36b17b513ce32284f287130e245164a47801a291a5d6c36b18d5224614e8c348b87003444845bb8b760f242e145cd975a17325edc3f917b531262b28c48945b009c5164c1f87f6307a635c3f9196d1a8e1b486a2983b002460e4bdf8ffe2f7a4ffcc9313fd316e2b08c5a959315245644c3785f630da620c6430c9d2aee2d88c408dd30a6c374454d8a9a2aea622cc6b13f12f9e3478c7495ff16cc57f408380fa020a5ddc56318892ed60768be69763037c5da45b38b4a2eea2d0c5a10b65270e5d889c299931a5459746cd90461b32568c87d15a1041606a81048a6f00f429b4673807e19ca1d1c03f07450e8601f83a0998305940af8061026e1cf2359c8fb001633022e3c42b085a1acc38b87230736171a663c2770699331611782ea998701f402681190259330647d801500261cf265fc3df08490fc62d28666803f0164003802d003e091412682e7014e0fc40a9814298f30cac17581c9046d)) (q (ReplayFast.packedGroup 6 0x82407a82c710c105564718377119e08e4289877112fa1d944cf84010806283415f88610c4a1d7c47d8b4b11de159c37d40cf87fe0ff406380cf01820af415d87dd042e0dd40aa4217847215543b389ef0eca0ffc2018a0b0a3e23bc31085110a8a07d41048c0510c105561bb88cf00a60ec2044c08705da225a043c08111ee021c67a88fa810f0f2c18a8765133e08e404480870cd2085c47383cd10fa0d3c5b888ef1a1211542b3810f02a90f361e5821711ce33fc42183150eca258c1ff84010652218460787fa842f0f3410b84650fb9085e040821711ed0f3622188ba87971b84411887d09e20f2c172845511ce0f345a8856713b10f3604088f706a208e404483cd0f5e259c11b47af810223dc38787ae8797020447b835104720f2c0448087079a0b9c05a81430352290c172823718ee259a278c82310fa13c44f0848f05cd27863ee845516f9208e27888610eca258c04088f707fe10041588ce110461f7432682cb181e239a411ccff10860bdc17a880110461be60d48a428dc313c4430876512c607d437086f910f923ce0f489ea8dc31d944b184f10dc20b944308cff10860ab40fa83ff08020b3407a844d010223dc1e682750e1e22ea370c1f510c2020447b87dd0df221f437088e701f60b34156824c8dc31b8417346f9810223dc1588ce105911b861ff8401091e1132278c23912fe23ec62388ef0b96153c3b2899f12ca0b540fa852f0c422e243cb808111ee25fc47d8ab311ce132c47482178d2e13c2040c21711f6020444b83ff0f5e1a4437086f8842f08e404088970cba17b41fe84010cd223cc34d8cf7036e2dac4218d13042e34144f04b6b842e3444040889719ee085c0f582cf047217b4334865d11e61a6c0db84ef08622daa67bc7dd19ee1f7410b8d0508ee233a682c3ff07fa15b46824217847217b4334865d11e61a6c040889707fa1004476858b0aaa085c4218953061e121440081b10a05344e471807b0a052c4e14c81e093b3118c4674217847217b4334865d11e61a6c2778b1313b21f7431c865d0df62dac06f82cf042e04ba589c081112e08e42f686690cba23cc34d81b70fba11bc68b48f38dc223ca37ac31505cd1b8622180810dea225a1e1c0030dc2075a040cb13047217b41e683c30cba16e41798303060e0c2443e8843104620040f1808105812c4e1818b129a1f15546204cff87fe100431c88e308b633fa685c54f14f9341e0748d0380c2058a622cc4511cd33f61bc851a99f3116c4714c7998f20b9a670c40108060c5418f8cfd11f5334e0d4835c98ef0ffc20181cb0a8931be03080dd02c931161ff8401172527ae07182c084731e5c11c89f913c3233c23188f393c2239a3d7c3ff0802112c45d43d5820e0b6211ccc450f5e23dc1ea823911e61a4c1e583cd078625cc35286330602210a4b9c4b50ccd15762ae89ea8f5f3114637830310851e5e4ec87dc87ab25cc479415599f2233a040c7af010e020406b80e90f2e0f540ef815504b931be68988f292e715bc4b94c45847223cc1fe8403112e15bc15386130d3225ca5fac1e519c12cee0f2802304bd2b960f182c0940b0ac466949e187fe100422549d987fe1004681455d87fe10042ae46fd8c7a1bf237ccbf511cd1bd623288bb09e21f722aecb93117513c60db89e0874f2b94172423991e608e427883cb0b6631d41d386f910c216ac47689d911de18fc14e8583079a0ff41e184031312073c50286150ade233c2ae88970dea210c18786a5186633e22aec8f3053a100c1fe855d0c2928160e788f309e20a741d3860504351be62d588ed0b061be430289d911de0a7410d863f039e262237cc29d07fa100c30a856f01021be442181e30582086400e805501be281237cc3cb079a0f0c17c830318ee2b421d3c8f309e216ac47683cb0b6631d414e858307fa100c68786150aca23bc68a88430df20e9a37ecc6f11f51be620183fd0c2a0f2c1e683c305f2342c56843a7853a100c1fe86150ade233c2b288ef0a8e31140fa840110c20e9c3eb83150d0623ec683835f112d0e9e28686f90dfa27bc363851b074e2cea68bc63911c5345614e840307fa1854689c56f119e18e423688e29a1f23cc27885ab0c0a343c42186390df5343e479860509e20f2c2d98c751a261a646874c458c7e190c622415582aa0baa687c303112d13c647984f10c0a343c47b86931a2725cc4f589f980a627e2687c605079a0f0c32e85c11a1e233c2368d118c6a238a687c3ff07fa27e402987dd08de343a622c8ef04122182278c82311e60f341fe83c30806344444b82a709e2185447685c10aca31144774d1191e6208c1e583cd1a2223b457e8307198d344641183cd0786144c2e0863305fe210a4c4c54b13112aa615683191551343e4718d0587060eba680c669069908e647983cb079a08e42d98aff15fa09d46228d0099f311dc3ee4989931219d2622c5830c7e152c327876713de19d40e9824c96fb1194473424d8c66210a11cc8f3079a0f0c47b8239104617041268307112d2c4e31b884292ff10042018684849b0934278c56b054e2c4a126c69911d218d467c423989e223cc11c88f70b060f2c1e683c3045a092412785ab11da14341268b1312fe1a3c34c88fb11d219442a5846911c618e44218b7d0efa1984187848518892df61ff83fd0e86146c1ba83af12e5) (ReplayFast.packedGroup 6 0x43c55c83a100a6275409580e5141e1d3a198c643008a2af445889dd169a1f3c26e8a9d1296293434881b7066214241f08c090849293632189dd157a2d3402287cf153a217452689dd0c8618c41e64a4d88da218a4eec20916fa2a9c55e88b116fa13744ee86911499277602288b9008a08245be89dd0fb22fee3188bf988da1f7a5e8c46d11f922c63218bd104122df455388b096fb2af41048bc116f92f4655e8b4d008a1f3c54e885d08e2219a598cb310d012a761ce80530ace1ad454e83b507be2dd4271844a979b11c44684b7d957a190444d8c47067e2dae176888096472d943ef48b1808a190445887e080bb01740b24a8780160054543404381ba010c093c1a7024d2af631e80450fda190448a8b2315792d4610488969667139c3404b3189ce022a596c1b30df60b5a58fc209112e0882585c047025d2c26271868495af08241694ad3836606840454acf821e28da4a7c565129d2b2e271867c952304240954a8f81ba2f22067c561073a014c2af8a170766080c08480ce950f004c3ba4a79825204bc086804d011529760d3808a94ab002c00980150e95294e1178a5c944f2d845ed46dd8dba0662233cc93068e147a22fc201144d115e22f845708ce234a22fc8fd08be234251ac04f14692946027808a946b069c09748c5808e2e8c09586e10052086245fc0d10ec122e651a87d28da3138c3404045917e011431f86430da21a4445c896b179a21aa45cc643008a1b4445f86910236231426e8a4d117123164628b4c8da3190431e811b157a2ad448a8cb90da1293619a868091731374225839d117128562a286730a79276623b88dc91cf11bc5e8453588de23f220bc63108de2422022c045082e18fc5984417808a2ad44b588bf0c7e22841fe82ed0d12221c19f8a50808b011420b86430799105e0228abd117e046c344864313b2215c26e830105fe0bb433e87f3102a21542ef84b512e616dc5ed8b74808b22fc31e811b14a609344ec8345067e2d9c0224345856e0d145ec830310e50d1650a88a4808b0ae41a583451406137415b86850bbe178c1ff804517b20c0c0f088e710e501161a582b9114a0bb44458c0108060b9c0308045053604ec0538417177d0d1665884dd089608242278111022614d43428345068e0ffc14d86e919ce0dcc04f8a4c8a6b12bc2f1853501160ffc14d8ce70042027c1b981d90439294e45f863d02360adc529868913b213743188a510cfa0cfc2ef85d913d62c241a2833f0d1229541a349eb93d629b618082ed0fe9295625a83ff0cce18bc2838417014a02642de816502c230740784a5389de1f1c453830105fe0bb440888e91066223457c8403035e0a6c02d8161027604dc39e81e5107a26cc20b86b2948f11bc4814a39920e28a617c887e944b11bc47f4a1585da222a501c8990606241a4ffc2ed138927e644c89f385da21fa4f5c87305ee1fda4ecc64113b2226a0c1c0f515a500f60c1803d197525ae31f8641121d23161048bc0917f18fc4b586430236231445f811b116332e445849d98c8218fc5a6890f041227624f0c9e11246156446d49e18ab6155446b40878862021c04448bf823622fa4ecc2ed11020cfc1738c6705b9261617b880e9303002c00980150ea525fe009800b002a1e0a4b5c4751231259e009801506e1252e2ec8c2c91f70e1422048f7802a1cb2477c3a1089523b647f84b5100523a648f84b51021239e14d840291c718bc4834115822a112a040c08119e1233e0408c708c3f020430f409d8102027245dc0811659094e0408252915b020453c48978102314243ec0811941060e040818290c302046554843810227ca411c081189120760408c3a90030204567420d810208323eec081151d002e040800a8027020400947af810228923d5c081148d1e5e0408aca8ebf0204529428f81020a3a37ec0811039005604080148df7020459946e1810226121a3c081068d18ae0408a548c4f020451c455d8102285228fc08116150a46040829089e302044ff44b781022a1a252c08112d511560408980886f02045144403810229b2200c0811405022e040808a87ff02044a543fd92560c0c45043f380960e0463f43cd99d621ba1e5c833061a24ca1c5c06304aa13fc0148164869728bc452830d10310aee2da81f10716149a15ccc5d1522203a126cad7126508e63c0834a8043079410e8021003a110210bc2830445055604f80a50441033e1c383708113241c40784b9094e2efa043c4bb094a12dc3524081810e020447b86fd0c7a190c47d88610d121572043c08911c62c7c04488e3010e11b446740878112238c043823913f215b44768d0f10c2116c6224089810218c447b4087810223dc126808111ee18c4043889719f2239c044831512fe23ec18c886115661e5a044c08111ee33ec04388970602200467c88e30ece27bc397877112fa08e445687ab07e61554067808902aa18ac313842b085a0afc601851b03a22fe20aac43908de11a424284370fba06ac474408991c633e406782390aaa239c044887d0eca25944b188ad07e61004201837706f20dec46781550572145c0e8821708a60aec47783cb10c21d7c47d86570cb22fec60c43cb8eca258c1ff8401181e0b2a15dc4030a8607d410487d710c1085e46788e712ca258c11c88ad0f560fcc20084030b8e23bc2a18a6303ea)))) (q (q (q (ReplayFast.packedGroup 6 0x283c6844d778ffa0c1c681881e9aeb0e8c48889cd8ade27326b9c3a11726234a6b8c6371adf2024681882a9adb0dac1b7852c9ad718bc3f24d699ad21f9a6accd59173535a623687d90ace26441ce8b9a9ab3326c55f87dd1ab2086a5c0c3d31701359e5598d6588b6244a6b1c0530ade25ba4d0c41d01150f3e4d081e303b607a439b41cb93422d9c16080df01c60b5c16a82e705ca042c0e583cf02852ec6334835107022d925c5c027072125c61608253176113fe27f83ed171609e44b84d6183d2076c00b4d5f99361f7410c4d5d89522f6a6acc1db03d21dd2134c2690a5d35562db87249a9f10b422949b384a61ee44bf8d33136601844a14d418b4a08bc12b4cdf8952337a591cc4502ca01843ba43dd8cb2132433843db87b60f7255bc47516450e061c08d41156e18e44294ab787022adc1264d418702247c698c4691211304606980e30e792ade1c08ab70c62242255bc381156d191e31c88488703191c1c0889d123a0c0c4248bc9923a0c245e480df100d2f265728a58870318c41c04a5f8b9625944cf8c1093330764101821c8703191c1c0863310910e06323889d070224f617688828703191c52f889d16d6191c44e893d1332014c69a825319ce1e0c0f28061136600bc1c0897f027612a40b14a5f8c8e1da447f46478c8e18e449e8a5f10ae191c41c8d5508c2350444d8d31063e21cc238889306960ae40298d4f03ca0e145e44d31913622943288bff0c6a2c0c44f87650c9e151c2a588a1073a264a5ffc4711125297e32386391aaa34c43238d551ab2214418487f101c22ffc55a8a5f04a61d7402381e500c200bc1c28d5b88e220fa6acc6471aaa0c0c15c834b068a03841298a5f0ef6011c0f28061005e0e146abc47111b9355631886478c8e11a444c89070612200c1818d53860e21146a8cd031049353e69582530ec10d36116853f05d6315c0c2834c9a07078c16746478cba11a44db8469113221141808469108a200c4fc8469108a11c446884c5113234ac6a6805304a61d6c32381e500c200bc4d983810f5a04ec2548d029a9b0bfc4124ac78a962b1a6a5c2531a6a1d726a4c3fb07f218626a3c04703ca08726a2c6331069350e1468cce9a83038415c4d2381aa348a581c963133e2c0c3fd436d918e19441b64d3985ca34e41754d3f8c5e20aa36bca17073a1b5a69ec83105e6205a68dc5cb1a3534ee30c86710cb2307a69cc18502852e960718ba49a6f16743d64d3581a204dc1d582eb045e08ac68f815d02be018c25480129a6704dc6628012981f0e5c6074a3383be28ca697c9e3005a0eca696c99f12c60e7453186d781ea0b1c16581f50c4a1b5c3374d0381ba340a0f8c04903e134ae0688a5e9a5300cc01a82c69a4f04cc0af4d25804e0e4a45fc0dd117d297e0848a5e9a3f05fc1a643dd87ba148235fc0910d7d34764158377103d341618c831710a931961bb8a0a983b014c0878ab919fe283c6954a8f83ca1cf20f8c38703e22a3a49ec93d1a0a00e402686391a3a3194104851f193630740454d1d9a0a014c1d08ab90989341649e8639127a345468284c49a3725944cf852f0c422e22682c10f19fe2ae45078d049a2b034c083812a93330bfc414493d927a212444e8999060624724ccc93d109222744cc8b6b8602201a4cccd150c62131249ec93d0f4e34a4693810f15720e846928d1c927b26646498d1b1a3e13140708d2f0216118449e8847146a022c6548b6a933326646968d3188c2244c18188469a5f0384094812709e134b60878cff1572345450783a100a634ac23488450602200a695c9d501ca0dca694cd1b1a4f118444d4d2580a6283c09589d51a4703943b04d1d88d222624ccc9990c623472690c2090ac2316c50e4d1f88c233d268ecc93098a346e104810f15722afc56b8a0f118a0dca4ccc62f0c62279c262810f15720b641cb81f51331345667f80d11a29346601c812a88bf24842b683b308be0e1c3a74d118ade34424ccc9dd0a1a152c32789990a61345e230890c9a2b043c67f8ab9141e03741b94d13820e03440954d11883e0ed2632c10f19fe11446328d0981a63416071837298cf04cc6334cff821e04ac094809b09e133ee317888499f3076410c828d0536022a67bc0dd01a21d3a67ac847060220124ffc9ff147600140238c7f051a0794678c205043133ae0ed81e90f05339e06e80d10f0533860ed81e90ec132c60ed81e90eb532ae0ed81e90ea531fe02380dd18fd1dce2a38772824f01340934ca1862a2aca63fc12514bb066c52e4c77839e087a603c1f5180d31c6117858098cf066c0ae408f811e1afa628c80b07330e643fe4c4988d223f2528c03914a13116006813715d6022a61dc5ad15e930b618087ee983b09fc50a4af784120c141788813106e2bdc16c8c93119e041c374875c980b082418082ff13d61fbc16c8af71926233c08386e90e99300606e875c96fb082416c8c931936041c3ee8c5b109e155442547158e2a1b9a5a6c0610eb52af60708646956b28bc4288307102528ee51d883705de204a4ffc9ff0eb92a765ff834510a12936649840292d7034406e877a9163034406e87528c8f034406e875a839b08240ed81cc866301143238852808b0cc431f88b112322ad402287e712d6190c594886a91630cc44b5863f0c8621ac02287e71162277623489029163) (ReplayFast.packedGroup 6 0x1116319881287ff17b451783ff0fa20bb44dc43ff8bda28bc1ff85551ad50ffe2f68a2f13421f245d884b50586117c3348a7d0c662ef43b287710f9a0a0c1448285050e267c4be87cb14b618bc3f280370fce082422283ff0c4a0afc5cd846d039e1f646a085e90a85111633782bd8b8a0af21ffc0b916462d6c1ff42bd88da1f642a18b9a806f29f43b389ef0ee225f43b2899f12ca172c2868b4b14be0f4430c86570cb2111415e851d18ca163401b44458c4a0afc0e8844508da07ec2e3c715073510a621485c6803f0f1c00f4b2384a62c8a10bc307042d1ad62b386b48c3b0f841f186668b8f18742e34c0f8c8a303a581c0451605007e03e801e9a23192469642ab8a920aaa516cc931abd25e63248978806f00dc51642178612085a35fc3f50d7d2f863228d1a94bf191452f436f86de2f82462c0051189233e64988ce9983094c6604c7f800a31fa67cc00f19f10fce2b383f2931318fc4c44cc780a234425c2c1b317091fee02287fa8faf01143eb4c0181be300255bc4ef156d2a761a88a9c98eb16bc63a45a78b4e331a628c3e91a492ef63e4864f0ee225843b686cb0eca267c5d884b506aa063c6b48b678b9617d45de861895ef36dc25a82530c5e2bdc2018ae701a236aa57bc00d1b8d268651789a1060226e4319854f15ee213259fcbb108b62cfc19e833b1926022c252804d025a043c3198846934328bc22f89a1060218cc57b864f109a1d942e58a5f133e18641cb84c7172628625a2c04d04312cae236883e93430c044dc445f945e2ec418a83170632268422f87cf10aa1fcc25a81ab0c6620d459582ff10292cae1d5853f159331bc3b1445f88be0c5c3e883151b85117e4d08315145e2b242a785551ad62acc62383a3168a202c02983ab08bd2b2618a8bed1762193c3b2896505fe37146e08ab316ce311c54d83ab14d62cac3af8ac896570c5422d8b2a9537311c5b38ab30fde202c4028db718322a6c6284dc18f921f2c1d58ccd0a7e2e443ba8a87000a07942db8dc108052b260d58a4f0c5e100c0268ae700b6029c06e88b1083a1d3c3a58ac90e59321622d8c849b97116c4024dc185362aba5f6cbb113722acc3198c47109a37042e5854f0eda023c3658bed1b9318bc4254dc7800a1d2a6e2c4b5096212843f78b910d4936de317880893430c645178db7126f18cc180883490d31e7c5d8864f08b6151c2ad8869126e21944d0885c9b872acc6de4be98c9e116c2a7888117d2221a6dbc3011b6d3706327845b0a9e243a6dbcdb7145d36f622d88809b6f0c544dc8ab31b5318cc50c4c718076044c0454b21820e04b254dc05314b60b9c2528d7d189a02cc0a1808b153612043a84a2f88de07c60f88bb106a21fac6388851145e0ae46d483449343014c2af839d076a081c59089a09af711b446e4c7183e224bc63887eb176235ec4378dbd125636dc4078dbf88da36e446e4db7860a0bc46db888a9b7b172c2a7864f0eca258c4cf8a5f0cde186431284c70596111c60789129af707c46bd4dbb8c32297c31286590596111c26a4db79062078c57c82c11b6b038c069877a9af735ec3f54c718fd60c5418c8d6710dd07c60f88c710606213a638c1f118e230926c6c46d11b531c60f88bb108da236c0298d8d06122032612c46f0fd107c618181f096571f2c55988268c37116c26a41f188de07c21e7cb4b0a1a30920f8c66906a21a746db830912e20c1c0f8821786a20bcc1e78a9c83e30c1c5d88309042e151c2aa855b1ae21e6c3f88813109620fc0d5825300a607c46008a071b26365a10bcbb10612194432787650ece267c4b6866f060e171410b87f1102606ac1298c011b2e121425184b30cc22bd42c18c70842f19445d883090c9e1d944cf866f0b9e2ba4263876712da16441838b4b099a27bc3b8896112c618dc6b7858b1b32254c2428489165636d430d83771aee014c2828d8d031e1fbc405835503c6159c10b4b2b85be2ec469e8ca9192611b419e84a501162cac6bb497192e2349e17987d092e30c2418389709647349c5914db7862a0c5c18c83091b6d36e60298d8c9b6f2ec41838db51a7b0d440478a9d0fa20f3e3fa8d031a79023e4b881cb0fe2204c0d58ccd149e2e44600808e83970f3c0e549718f9a1f243e581e312e136d63e78d8b9b1620d228fcb670a3d2cfe22d8b3f1b672acc16a8209121d2cfe23687e717362cfc3ec4d9d84a636726d8c45b1221023e6d88d96806300c40474db189662bd26d7c4950b2e19826d6c5b50b462bd26d5c0dd0e95303e4b18a5f181e0b2a30dc51b17ca144430d86e38e321b8c0fe4d9f8dc6367c1654da984a625ac0d5812f008e369e6ca877a91ef004c00588f69b4b12c42db86669b4712843524da189422bd26cfc2c7056607f228bc517087136760af8165026e018400b4d9b838a07f26ccc36906de146a6cbc25302ca057c03081370eb9365609b815f1b27128c2598d329b0b043c6c24d918ade1f746348205043531a62b787dd18d2022a6c7c053139a04ac08783a29b1b06ac06f812e9b170c1c18488151a061fca629cc53087136262b78053043e088c13787dd094a361e086812c97db0a1c5f64d8588b2244a526cae7149930060688c009b0701b40cc4d819a122a826bfc405076135f62528129025e042c5284d7b9a1235926bcc1db0ef534260878cff1572)) (q (ReplayFast.packedGroup 6 0x19c430c88270c4217142e585ef105a150c4cd8d1d0a36320a0b4ca7d0eca258c3fd899f1a9234a40004091835618cc0b440318bda28bc22f8bb109de01c40b8816d02f229f43b2899f0eda1b2c4b18355029a00c403685cf033217cc2fa86db07b21ca4236840c806317b422f8bb109de01c43348a2f006e29f43b686cb0eca25944cf809102e2258c0a68d491a521dbc36a807903560d4435f80310bea1714317863302d21fec55480f503ea064469a825303820dcc2a2874e8383011c06e8a48832320b450a85450a860e5c40f8d1d075105e653e876512c634a43b686cb133e0a1c17f8355032205e42e785f28323163c28a416d8bda28bc038816d0aaa36da0b6c171176217b4517845f00e213ec3b289630c661fc455487fb09de05b414482851b6e07d427d876713de1d944cf87910ffe00040ba81010ce2186440286210b8a172c2f7880b0a36150c1bb87fc8003267c000416d82e22ec42f68a2f08be01c427d876512c618cc3f88aa903ea1db4365899f0ff21ffc2778355029a18bc4048b79038213bc27d876d0d961d944b2899f0122202c317880912c605343b786d50f221ffc35f80310bea17142a28a15072e0e743fe8377075101e60b885ed145e01e4384899d1a1e35aa03cc171176217b4517845f09de18bc3f28d0f0aaa1d943b38963133e27bc31987cd0ff62aa40fa819105120a1403c8175020219c430c87e10c4217142e585ef0fce146c2a183770fb101e64cf85550fb61e34000c0790d9212fc37387390d9e05b40fe800108b6040a0c8c171176217b4517845f00e218bc3f28d0f0eca258c31987cd155207d43b686cb133e25942aa87d50fb613bc1aa8b79029a02443f38191038301b42e781990cde17cc36c81958cb22f0a0c8c78d0d7e0af42fa417994fa1d943b689630d96053435f85f682e319a45d885ed145e00dc03883510fe61f3c0d584b51a8a0bfc40a8d3504a62b220b7c9eb0fe105ae69a82530c5e31bc3a541698fe2204c25a8d4b01ba365a0a6c16902d6189416540718bda117c51780710e0e1c244b1899f133a116c327846d0a9e02fc31983010297211c41f86d7109902fe01b85ed017d032e4cf896302e205bc53b82ca80e30c0403840bf90d21f3a038c5ed145e186c01b85ed08be01c41aa8195029501c618285ed145e0a141ff840300e229f43b2876712c627bc28a8179017e032c31988351076053453b86710c320b2431085ef0a3a07041e1414d82ea0534165858d06f218a428d41798bda28bc28a840314fa1d944b183ff06a60a140a382b3092e052431988351076053453b861902f20b242e285cb020207d4426846d032233d2159c5ed145e100c22d8a7d0ece27bc397876512c60a1438a8633106a20ec67a814d14ee186416485c50b9607d4236884d0323150c41f414d9a9213440ba82cb058e1894159866f16961724371414b806e2ec427785ed08be28bc1aa814b029a06442018a7d08b60efc3b3876d0b9e1cbc36583c0877f0efc28ac6331b910efe53e876d0d961d9c4f7872f0eca258c22d8d490e2a35143198d2910761b043648d3b0e721cac1df43c19a92186433785f30bea188c32b865907b210e426a836907810efe4f7872f0e2a13541df842b0cb211b421c840d06f617dc5fb85150c591c561bc858d18a5186e3c3899d0c9e100e31986dc87ff17b4517828505122ec46a286330dba20ec53e87650ece258c4f78d290c5e212c1ff86710c3234ec31085ef19f90ffe26384ef14fa1d946a489631a521b2439c816d109a0ffc26788471a222caa1ffcd490d921ce430d416d92c6172c6dd8b4a806f17b422f83ff02da24e40b683ff058617b4517845f06a2100c15b89eb05da26e438a8289050a268401b8cfa9373155467d47158bda117c1aa816d08060bb45f4876d0d961d944cf896517620d444f582b707fe1c5427780911343221c6de8209021e2afc50789fe880705b41ff85ed08be28bc319883708061b762aa8dc88807196c2f6864f0eca267c3378cdd0b8a08245538a1482db0ffc38a85ed145e2ec40b68709133a29f42a7855513420bfc59f416d976217b4517845f07fe1c54334835108060bfc4d0816d05120a144fa89b9149e296c50d84b514d61b7250dc351180a202a4fac64f0eca267c16185cb14be18641cb8037098e2e4c57b8c8482db2ec42f68a2f07fe1c5422f840305fe26840b683549343153c2aa855b15ee20ac40f87ef105a014c6898d2082db063c15b84ef0bda19a4218864f0eca1db44b2899f0d9602444d084b514d605b41298a5b0dbb1b741048a4d19260b6446786e901a2043c4a185e914291b763df808b19ee2b9a0b6c82d041227d416c40919a92172c5a585f50be635b430c86570cb20f64048816d0db926e6416820905b2043c64249a18fde2a6c50d880b15f2296c19e808b04121ba416c81070e99100e5d885ed145e117c1ff871517da0cf419d8403050e0d54319879b011601344d085470a9e21341048a1d16fa08824d0c3ff0bda28bc5d8845f0e2a18cc0c784030c9e1d943b6899f0d962684426820905b2043c50c49a18fe212d41438b66880718cc40987f10f36094c20184b518022b9a49cc7070e12267c4ce8a7d08b62fa42a785550ab6196c33884c712720bb4423884d107e043c53149399a123604469890d041224e238ac5ed1341) (ReplayFast.packedGroup 6 0x194400087e90f9a07043b28767133e25b41798307032a2ba433787d10f96131c2e2829d08da1f6420d856f0c22160c2cf8661150e12145ed41c180021fa431e864f0a9615645cd87e70fb22eec1ce8a8d150e065618387cb03c62aea0a6c5f7017d052e180884a817f11b446b408f817e023c2fa814b029a0c0423682ff02d2106c2fb82b30fdd05ae6d28d410cce25cc6d141698d261ff40bc881e829b18cc3cd846d107e106c2b78053032a288c142896f050e00b40f9414b817e052c0a685f5000220341df80531456043c6d8414d80020c04427414b9a1200046d840bf811e00042fa87e90d2618cc3e683010f9212d459782ff0f95023e0e0814b06a2023c1a2863d03e22a7405f814d1b01023e0e0814b0c7a07c42fa808f056e0c0c3e2880f03562ad4129896b1b2a05a46c7877b11ba011c6c28124811f07040a585f502d621443cd87f1156a0c1c22f8253011e12cc6c98c010eba0cec6be804703ca01841c7416b8382052c05f863d02d607c20e0c14b038217d211cc309124907061a881c1068a08e442882fd106d08e631e81f10cd20d4405f830912562e54623810b0471070618081c1061221420e0c63d03e202fc18487c5125615940e08c4682971fac181814b0f9900de2fa84ef062a0c5c18c803708061f7c43f88630c66211432688ed100635345358a5b0a7e272455e8ae68c9b100c01b86238c660c044224447873a2732201c001006e0c5c2fa84030c66111c444883714261fd42fb8b56888f00dc2018633088d17de34989c6888f000418a85f5088e134417f8dc50c461a4c2fb4623901a20bc0d583ab0a7e186e6ce80dd002d17de66a86670b5e2bfc66687ee89a3213c3f88693096a25cc6668cd51875111e00083150bea0c0418282e5109e204c11786931b4a36845978812877f11b41df4403800200dc18b83150bea1f443f486330f9a100c18087c888071a4c4b98ccd0b5a2a1c25a8cd4806f0d4401b840314062112201c319006e218c18b887f120e17d418a82b7060e0c2404740378bea00dc18c840310de341418c8315060e0c245b088150fe612cc5c88b748807100c26884471539134620185f5062a359c18383090606023a0b5c16b1b01100e2fa803706a21f7c64c83190f9e11b43ec8b9b0c7a07c426887c9094612cc5438bbb08061f9a2fac63d0cd20d441c08bb10fbd17be0298a2089a30c243f5414b8806052a25fc46d120100de1a88037153a2ad464c845f06060ae40d5825312d605946ca8bc488bf2ad411e8a9d10a20c2422f44a588c623f222fc8130fe206ac1298c011b2d00de18c845f060e0c2425287cf1a0a00dc40a44a588be0c2418382b7062e0c5469e445f856e0c6418a890710de02fc22f40378fe606ac06f8af304a600da223c31508062acc22d844688bf311c4954447862a36cc3f04403856e02fa1ffc46311a107e616482cb03f207dc35543d9905a094c699874e879f15241e743c18afa0baa1dfc8d10002236a1d4c2b10c990d4e31b884e867b03ac0b2431b81b203ac3c142c798a2110215ec25317690ace2b78a228513014c2b78a1e850f15bc3ee89ac850b068c62641cd81ca23ea0e0c33d06761f74252808b009a2bb40964199805a0dc20cac053139a28746c483a28323128c259800a82f316bc4b9417181b203ac3ba416d8972129c699414d86a219a40a68c930aca2e544118047039a2644083837282d70d44334814d192605a61048823009a233a0a6c0df01a6038c3a68565041207340ed8c61119d052e31e81f10fce324c2b282091ab102fe05f85290c7a2ec4000845b08da342446980531ae904060f48d78817f25c43f540739226043c3f5400188de0002038c13302c101b643a865b176500de0b280610ec500c61d5874e800318f42f68a2f08be00c400087070e12258c4cf899d08b6193c05f8d0f08da153c319814b155207d41768887110a30fc43c4001806217b4517863300021b7417689b8800317b4517845f176213bc038803114fa1d943b6899f0d963524317800100da01cc14283210636173c0cc8875110a19bc2f986d916f20652000cbb10bda117c0188037145e13bc53e876502d20ab44b187fb02d618bc55481f5133e3524694876713de0bb44438885029a0a240008175020219c430c88810c4217142f785431842146a0a6cbb10bda117c018803709de01c453e876502d20ab44b187fb02d60bb44438aa903ea267c694876d0d960d540a686bf0bea171450a854316ad05ae4cf85cb16e2297c30c8447098e303c44041698bda117c0188a2f006e18cc53e8765133e258c41b865b140a265c338866f19ba07d407a84c70b8a113c50a40378bda28bc01b803110aa0bb46a240918c6628ea03cc63302dd00c603880370bda117c5178bb10cd20d440b8807900621c1c3848963133e267427d845b0c9e343c23686330a9e052c3fd80f505fe34fc69a82530c5e07043a5403180f219a45d885ed145e00dc1a8816d035612d40188555012205ac69f409185fe1452018c5ed145e05b45d8807902e219a422f803700e213bc1a88a7d0eca1d9c4b1899f13de34a46a4817900620a2414280910ff62aa407a81f502d234d4129862f03821d2c0008175020219c430c87530c4217142e585ef0a361d3c1bb85430e5905a60fa8a7d0eca258c3fd876713de267c0b481750202))) (q (q (ReplayFast.packedGroup 6 0x2e741f6874f0b7228ca57bc2b70bce1f9c57b82fd10152bde68182fb10592bce107822092531a5c34c8691125624a44968499193d174e15b85d295db0a4c1af4ac5893233b254fca9f15432bb43f34a9f8c72240c54f81b710ed2a7e31c890306ba29de3df88bb08da116c23788d9121e1f9c515c0531b0d21de23489188daf0d9c1b08333117513065158aa0846f21dc45d873109822a7c1728b810286111c11b83c711de1b5c12f4a2b8c72240c5158a771206039c67f4a77958a1efc55986fb0366043c096804f14ed2b165578919158a18e4481846f0fce2ca4550c6391542240a576c46f15512b2631c816a958b24b44508639120600de2378637006d2abe2348aa98c72240a54dc201168a119a093c107024e119a546cdb914ef11b446c43d982760f62524c92b061a0c3c17c83fd105a202c44381b1095e094c19e874f01b2365219ec061067928ee21f8160945711bc3f345a98b3616a40054823826e208a45fc3450696094c45f825302ca057c03081370ec1288e0298567043d287e022844b151a138c1c043e989022b12013c02707d20e5250ec10908a1286e1b3835f036610020b9c13b0699040e16682c902e6040a4b3c38506fe259a3cdc7a70f360c0c3e2498593fe2e0c4c249ff90a20bf43f849f583ea1f5a4f5c1c7142927264e48818939b196c5eb49c98b4a3552393c23d13b62fd2329c6530b121982388c7110e4d271e17284cf0cfd107e20f86149173094c3e54195938e1f3445c8194938f18e40ca48b986a218c445c49b98656262a4d7c401199510fe40e822b087d26a62aa8cda846b08d417249a18b1e26224b9c4750fa5036e31880db107200a44b9876101b20ae24b9c1d9069525c602289de92c30f1c1e985bc81b7036c670495f88c6224a155c58f05552526232889a9273080467c4937807634620bec4750fcd045e0be81169243039c09748fb82ea1fea43ac1b515a60e02434c3ab19d5208e32684368f6b1194489477988ca20123b7c46511f91ce62538c6a8e5701840178389045e0952384c58b12011c1e0ee821a8dc7129c5dc46a98c7224120eac1d50d51139607480d70e7904d627281348dbb0bb444446db8db630b440946db860a0bfc3f846d986120bcc3fa46d798d216e236acc8705c91afe4b1895e8c9b058c04b815e8c370d0417282790d0917be2d98aff0b3a20ba2f3c92b0c6621322e9c9210c6e213228ac515178e21422d0c8470c66244a2b9c08b0c562522157c2ad055e21522a6c5a115fa167449144e982fe0d22269c33f05a9134633f868909d11066173813305ca08ac0458ccd18ea0a4420c801f155d133e2bf82790bcd133640784b31239117e666800a880723942014447890226ba21ac45b0ea5100e45b87b513510efe2bf8274871f18dc3dd4355899a194447a434d82c6057c02d8436862f32740318d32850b0c2414242b3956a15ac2d581e7053a097c21a828787d22e2a133c2530e9d07ce22d846d11a506560b5862f03230d4431b8c9882f318bc0b5c5f506a200dc3ef816b100606ac0c884b50c66211417f89f902f220920c8c03702d6200c3ef8351120e280c6a9417984a62af40b28d95169905ae01b8623029905a63198844829b0c24483414b8ade17ba047c3ff11f900de2fa8001006e1f94491808f1012052c0a6892482971f9418383031ade212a047c03706122494319814a806f023c00080370bea19a41a88195032207cc13382870d2618cc0bc82ed02d212d45978cd50cce205c57f813b17b632dc66641698bea06440f986690002023c01b819504ce0a1c349863302f20bb43f787f50b5e0a746d2816b08da07940b483951ac505e634987f102f2204a143c26706a2203441781ab096a18cc42782ed111234d4129861a84cf0d4411e82ff03821a4c31987f1147612d44b98cd50b5a134457a813b196e2f6a0f9c191000217d41808305038218cc409846d107e106c15941f1909a0e7442341c18c66213a0c8c1f3006e023c0ca863d0bea07c41338191101e0a1c0d587650ece258c4f781c110620a741a688dd062e24ac2b28d0310a22a74554825303ea25ac6ca8d470ef50d36418880f069a014c4288a9d0ff6094c07a896b14910c5e0d5854d18ca160c0e7825f00c20b3c54e825312d6369a0e0c80f047a36fc55a41918c7a07c418382f3060607042a5855903220c0c1838217069a1fc4409845f109a128c2598c3515e9070618182f3060e194431e81f109de193c3b28767133e27bc4b68ae90cde36bc263831708da06442b78053042e25bc1ba8573069a20ec3f8881308be21340e084a30966344461a8980869b014c2b78db914421fba18bc63d0c9e1d9c4f7876512ca0c0c286846d062e15bc02989cd12de0e5c1ba8531141607d463b43179aee20fa143c64f0a96156449588dd08b6014c223891284cf19a41a88309060a20c4178888b04ce0a16180885084cf078c16080e301a60d343bd41f3806e023c0ca80010bea21b40f987f304ce17dc3bc426790de0d441e68d8a83e70c2449b886e83231ff441f8879103e23640d580df04a6365461a872d00c206440b241c18eca267c6a4877112c2000426784d30d5e099c2e986db1b060d520cac0010bea1fa40ca869303821f2425a8b2f0f9618cc17f87cc838317d40e083010f99070631981958fd60c0c31e83090f92) (ReplayFast.packedGroup 6 0x20243ec0051159218600288969087001443e481d800a2182400c00510851f76002881c8f7b0014400420d800a08323cbc0050fb91d0600287bc8e3700143cb4371800a0dc237ec005140d1bee0028942851f001414743c5800a0f12370c0050df9078600281e08dab001437d462b800a1b821a3c005068d189e002862a8b7f00143134291800a0a422d9c0050e3512de00284b6886f00143a04401800a10da1c4c0050801022e002808a849315f448d832f04920eac666813317720fac1c4801704a6294a1c4c00501d62d0c045822b14a509262be832f071216cc00382488b67001400b87bd00260fac1f3893a871308b452942498492039452442498012111c2be832f0c6a1b542dc824907120fac2204455800a22ea0a7c8a3065e1a0400288a3065e00ec4f48b870902061c5dc83eb07ce24ec2208447029e2a3201dc8a30076213c31988c10b7e16cc124822b08a916fe53189048b6718dc2dd403b800a2414451832f007620341d585b3125e01ec2df853f002e018451d81330f2e0a8c531c46912350a8e0d882a28b7f0014197846912361a440d88b8706c616fc1f783e302c2141c0c388ba8b670014197868b07fa230413c881d06c100ee4518147061e24bc6d8868b065e00ec54f84e30b65294e31a85ba88ab001422a82a2949311d43f447098e1224120a9c00507c20fac030813302a61e5c1c5825f129a08ac00f808a812b215c3f9809510d90f6631883d8948f046c5238a230ef5291e237875b060618e43ae479f8aca1e7a08ac11508a1288e3ba846f0c621d6a4f5c5dd066e1a0a294c529148d08de2948236899f14a4267403193d600c24e3c529138d285e511803091df14a44774a1594fe00c2500ccb3006127962948d729333266401849bb9a4200c24cdcb510061033e06780309327266c0184991988e00c24a7ca530061252e4a78030928b2b5c0184937929600c235ac6b5006124d658f803092572e540184919942a00c21f9c3f300611c7638e8030920732e401848c9986a00c2450ca63006122462948cdc910f2be4018484d991600c22a1c543006120b662d80309017313c01842738a5209ca3f3c89100611f1e4c980308f8b2b3401847c196c600c23dfcbbb00611ee662180308f6f30ac018420d841a00c23d4cbeb00611e063c080308f4f2804018479f932200c23cdcadf00611e3e55280308abf157c018470d942e00c2103c207006114e629c80308407080c018420b841600c21cec39d0061176e2ed80308bc7178c01845df8bbe00c22eac5d5006117862f080308413082401845658aca00c22b0c5610061159e2b380308ac7158c01845eb8a521c32107c529041d15162a280308a7b14f401845418a8200c229dc53b0061179629485e48bb314a449a45cd8bb200c21d1c529074515c629485ea898314a42b843a18a520e82226c94500610ff6197867e818b0a9c5bf403f85320d8a01dc68b13c900e624385cc801f262400d851a801b03146014005807e003c002803b001a00e43c1846108a21eda01cc03f001e001401d800d0f3e0ff43df8039166a1e6a1fec0390f8a1304321803f001e001401d800d0eb6116c234846f0f521edc3dc878f0c9e11343b284c709ba267c3e38ae906322cd43d34039807e00e4007800500760034318875b08b611a423787b70f721e3c22684dd0f8e0ff44dd87a68f53151c01f80390076116c234846d0f6e1ee43d483b5142e106c018854f0f811efe07389368f3f114446444c199261e7a1fec00f000a00341ecc75b02f311bc0bc417d81660fa2018c17d1232130442683d912562924018890287b305f448c83d911421a5c1fe403187b21304426807b061a0c3c17c882d101600c444343fd8fce0f64450817d123206dc260884d0f7e0d9c1b088bb05320cb441682f5110d099e50d8361054a1002018c17d12321f9c1ec88a1036e099c018816487b3130442683d906a20ff254fc67f0d022a7c37b82e4953f004422382e687b313044268a9f15420f64180880a87b320b43f3817d123206ac25a826702ca057c031806107b12a8626082ff10992a7e44384c105da2132546c8bb06c5291e13f85ea8fcf1304426817d12321f9c52486310fcf291c3f34a7780a6043c5968b2493bb10f4097492986520b92018c2530f7e00c246cc04d08cd05f60be84c1109a24a4405847508e211a43f388d9120618c41fe89ab83522ce2496c1e51a8524a649489dc82fb05f44ee4921829e10fa14fc36706c20a7c200426781a20374133417d898221340be888708ea1f9c07082f7101505f60be8921105a130442680e10616202a490c921101624a649484c1061e2132494c6311255248607580d904cd243e09982e690ef189c598486b8652334a3a8c04719111c1e10087068063016c03084010061179e40e843f0456054412d44c189820adc2f344c18c72240c550875109820c244504751955e2464546880a8cab0c5416544878caa121c330474f8cb626aa2e9c05312411306554846f0fce18e448184c110ee06dc53b83668983130431c82b70bce18cc3f385d30a262a7c18a87bf06b20d5c55789190d322bdc443840106561d3c40582cf009a36e40ed857115e51d3e348892d0ca21a64260886b0c86240c289814712521ddc4cf867108da131c22d88d9009a243c20e812f0ed61d4458e80e312aa)) (q (ReplayFast.packedGroup 6 0x1f8e0b987e308ea1f6a3f1c56b0c9a2254570829d05fe20823b4c46911c119361538ae08bef17dc0b984690c9917de2fa87db008a149446685530c9d14962b5805312de17dc44a82a712ea149458245f786060c0447a85f70ffd193631a88e08beb18d423788e0889b0fdc1fd852c87af16944a7438187ae05cc23a8045070211343f587ed0c6217d2226c30307af01141c0897302e50a3e1478254863706743ee871b199d0916122828e859f0a7c0ce87dd0e360cac1af423785360a3404541219176081409089fc822f29dc22640ef8412081414c80b105a203bc1ae8b3b0046045c12a8237183505ce18d880702e60b3c17e8882859f0f5c44e82cf053205cc32e864d1092078c31c88ff1372020c03e87e306ce0d74197869b12861da23f1c3d7113a0b3c3268849137218e447f88bb16c91e0e1ce8c148c9b05cc18d830f100d0c6e16783d7113a0a640a3864d11061e0c18d835c8f070b3c12987dd087e04dc0a8892d0f05193632687e3059e295c4248ae501da289252bc2f902e5193616783d7113a051c14c81731a061be4424831b05f2220a323c64d0802057a1ebc64702e60f5c3f1865d179126ce0838a408e2315bc582464790920c0c0b943d782e611bc47f83030c8d097611785a304b90df61eb837d0e22103246ac6d505a90b3e5398849059e2d944d9401180120044160863901dd21a61018a16899f133c342486783662c52414c1b30b7d13161538a06859f13145398849105205cc32e82fb062229644418807113a0cbc43482ce898b29cc42484c510ce190c1c08a57100e18e447f80df1356235252bc829062205ca426c567109913160b984c514ae2272262ca73109229fc0878639098929fe53f8a8d970a1b5416b4a7f94e621240738a7e94e720a418681729253159c4944a6f97ce022a515c045139528762e6867e8637201c1c481ad065a0cac129805b0636057462282e30f060794537431b900e094c0b98389035a0d445e7831b1092078447f4247851e1c6c1238133147526ce31c88fe92ff0e7450e491d8b9a19f20b9c173109218cc48e4173923a18c40b9491f83322c3248dc8bb0259242e19285cf15c61f5a331cc1d074f0e8455c4173923a0e9c331890b11fe227423787e306020bb417f8807110620a41298ce702e5242e44e88ff08de1f8c17f882905da220c333845b12162dac12984a9097a34ac4d981e50f0505ce48e85a50b6e25fc33281728cc72894331427584ea0baa3d4c38905cd198e1d388ff0fc6198c53988668cc7198c22a81a104ce220c14982a514560d443d4887709891ea648d891f127a1ea253fca7311fd29de4c8804d0da929ce2628a530ed128ae15386639866201c17b8a0711050e9e47f83a716c9090e121823f0be50e9e48e8663113a2eac4e188ff008a1ea42e58d0b0eca1dc44b1899f12fa29dc43389cd11060e9c539835b08aa1314515876894e72274539804d07120d7417281a91176201c115830b10510e9e02285cb1a161d944cf8867139a220c156896303ea17ac1d34a73913a08640e78a0d017203344038a7306ba049418a80f50ff529de331889d123a270c5d587a91a161d944cf8a7709890d5e1ab82db08a929de567888319422dc249ec5cb008a273448bcb9f1395235623688d48f531ea444e80450c9e1d944b1891703ea08241038867117628143eb8883062a0d741738a4308aa04cc414830b100d245e3d488ff122e219c49e8a170ed124f6022864f0ee225f43b28963113a073c50680b9019a201c5398b69132e1fec441831506ba0b9c0998454922f0b6408784c48f53156c2aa891711aa23fc22d84c50f521ad42af8a1d070e080c3c1466391fe24740228bb1123e11bc3f186630602201c17f882914ee24f253cc209142d29de1298ce715ce0d34313813305ca08ac0454a6398fe2986085808a9253083402788968dc7081c04545bb84a6179c00b80d91b390e3617c838d11110fbe14f8a0703421c6a02bc23114c100ee1528b1c800f00ec44486311146001c49780570c7218d442785bb0b720f1c1f583ef07ce0f0400b892914761b8a494c0b308810f06008822d04a634e21c6c30f061a2034129882e849311541ae40578c6224bc1e0857d07a6015c09b82491019015e49780171a72094c417830d008718e4427400791460e3402b86310b0624a4436892f0c72213c53189310ca2001c53b8a79090a12bc48d86610eee258c31c884f199626bc18a84750ff61fa407a804294f32d0c4d74a7787a634e2531c0eb0dc70c3c4064057871a228c31882e50c72213c1c48a77101a03ac02b8b430e720fac5dc438d8c6215f4531838d07d61b8a1c6c0eb0afa11041c683e70b71298e531880c81070e24045808306b929de187892e94c724bc124c639029f0c3c427403b91462224197803b029e1a2c34888c104920b9a52ec47111b500160028bdc8daf001436b4267800a099a529c00514ed24860028920853f001414f4877800a21da2f3c0050bcd08de00282369477001451d4875800a21d2411c005104526be00289ae82e700140b9443f800a10fa4b3c00512cd286e0028a5c833300140cc4a07800a286a4cdc0051625106600284188ae700142b9434d800a0d324a1c00518d124ee0028d90926b00144cd40cf800a033a45dc00515a522b60028a78912f001449a4081800a) (q (ReplayFast.packedGroup 6 0x14962368904889b28041048abf073d100e104899287f71d9453e42cd940a0b3436287d0877b000436e884e8777234423b87de87731c94009801500160f621c7c05b07110d561aa80df17310d5606f8b7701be11bc07480d70eea094c3e8863305e61faa151c4dd089501de152829310ed01d60d2808a80df0ef41dd83b900ee01d4037835505461eea1aac3550c7e11342a5853285470d54151838e87f3043422a43f5903a1b545a74387883a06e40b9435587f623841de83bb077201dc03a806f08b611b420188cd073a112c1de806f00ee01d41dc83bb07f6238422d840308d20e1c475835511e2155438788f50b1625d426e83f911f10d561c3835507f623841de83bb077201dc03a806f08b611a42368403119a0e742b1841b07ea0ed463183e507ce1404285860d0c2e137c2d943f7886e14021fac56307f623841de83bb077201dc03a806f08b611a4201839d08360eba1c3c387119a0fec2fa438787f623844b9838711ca0fec4c2435587f623841de83bb077201dc03a806f08b611bc23684030fb623341aa87bb0c6e1ae21aac3fb11c211a41aa868d11e20ef4037807700ea0ee41dd845b0806137423688cd0a4a11bc3ed83f50aaa1d641fb899d073a31045c9885e86ab0d5444a83fb11c211bc38788f511f205ac181838f8c6e21021aac3fb11c211a423688cd0a4a11bc3ed83bd00de01dc03a83b90776116c201870f0d221a6447c88f106aa1e2436583f50f760e3c35c43878abe25fc10186b5070e1c121c7c3bd00de01dc1dc83bb00ea0fec47084690d3223c4387846d119a149434888f906aa1e2436583f5071d1ae642082a3019d149631f83bd00de01dc03a83b907761904201839d0c86217c1fd88e112ea2e4c4b943fb8c6a23ac38788f507f61d1c47843fb8a4a0fec1de83bb077201dc03a806f08e2118423a88cd08061f6c1c2856f0c722104151854112fe080c382452587f61ae447887690a491d1e2c585550fc61d1a3b4c79b0fb60fec1de83bb077201dc03a806f08c2100c51587688f3711d41fd444d8a9611323b4c5630a821f141ce870d04fa0ecc0868a5087f71da43cd869913990fd638788f507f60fd42c585550be11e6e44a870f11ea18e418188408ed31c3c47a87ff0c7221043b482a30f3623344788563145e239452b82f9060621ec44a8465140e1f6a52bc70f054e0a741a54a2f8836135c1ce87bf12ce0eba226c50d089925d61de83bb077201dc03a806f0c7a19044ba88f88fff1ffc515c2a30e8d1ffe38788f5139a28945158563083614040b98485093e1ffc50887bf0baa18ac472860d0d0619042c188f90ca231f41aa4a2b919a1da43a34a25882a12ac28049eb884216fa4e6c6b911e11e6e1de83bb077201dc03a806f0f361f8c2aa86350f751ae638788f507f60fd431a863911d621042c58555008a1ae42f847478c7221021fbc70f11ea0fec1fb83f50e8d272e28280a30a01266e26e8be2930b116c47049778836185a4bac4dd080525ce23787da82f310c40bc496f840615024a7c3b507660f7c005493789ba19f2387c70f0c662102496c08b096e176c30a48ff836e142a0fcc64b03f100161a8800491db0d444cd40cb8c92032a326c56f0c9900ee0d9803a917b19244e6474f8c921d3a10bc65d042d227634789ea9107129c5ed487580fe21d2424c2df13091a8631e8a2e8d3712b447643818d2a0e02277c4ef0d351a7e277869e837b13bc0de450989de1a82213c4ef084d108e277842289d713bc27541738a1205ca281c50302e5141e28381728a0b14140b945018a0205ca285c50b02e506d60da8172837306e40b9419f833e05ca0d1c1a302e506960d2817289af135c0b944a3894605ca250c4a102e5127e24f8172836f06dc0b944fd89fa05ca210c42102e5107620e81728837106c0b944f989f205ca27bc4f702e5137e26f817289c313840b944db89b605ca26cc4d902e5137626e8172882b10540b944ab895605ca259c4b302e512c62588172882310440b9468d8d1a05ca257c4af02e506ae0d58172835f06bc0b944b5896a05ca34cc69902e512b625681728d271a4c0b946898d1205ca348c69102e506c60d881728d2f1a5c0b945238baa148a1c0c6870d260e02410c69708d205ca387c62f0e1d1ffe00a801300161c12387c70f02e611a442444c58d2a1312387c8830ffe1a5c0db870f04ce208417a887a91071f6c23788498c6223823ffc8950ffe046c403c63102d515061ce85408fff18c4470845b11ca1da446688f90546137450a47e3808a22f435cc6b90eb11da63b4855b008a193c3b686cb117a11b4470879b8c6a23ac2c5863111e91da62388173074a0a8c47885650ed223e449b839f0f351da623688e1008a18c41aa8787133a193c2ac87e287f30fe41fd83f50ca22fca3a3c58b0a1a1d1a292c47111990a8e15181730ed2149428687e38c6a23aa2fac46d11c10a8e292850d11d60a8c44a83030fc50a8e2fa88f90a4a143447582a310420c343f1c62f11e90a8e47582990c5e23d418782f90ffe0a8c43d45f788aa0d9a2fac5f50a4a1434475804506aa1e1c4ce8a2b0bee23c22fac5250a1a18bc4754525808a1494475854b089a14ce4b289768a4b011429288f10a9e11344b28765139514961fd83f7008a17dc3b28965089a14cc2a981f5119a1f8c29285f50fb5) (ReplayFast.packedGroup 6 0x33e200ec6330c6e2b940f1874d01c60a6400e80231676086412a820501de15f451b823a871720d464a87f28637082465d41538cba0be418783cb111a054c408428f8c86013432787650ee2258c4be87fb0fae03d40fa8b8513ae0862122c38906c5054e129815307920f4c1178d330e7a01840f2828e82a7054c123824512420c6c359813b14760cb602d87a88637094c0318161026e04cc39e80290716007412f822b07c6029c045424582a6094c660843f02a204dc547831a82a7054c21f824507d61acc23e832d144e0e3c0ae432d848a0fac35984a31542242412989e908d50916122898d07120a64546424582a610fc12981cf048a0c541c4832d0652016c438815d0172139401488530e7a034405887ed141a1bc44b18a4b122a179c35984b309d6113a2f3c47d089d054e09d81530d65091612285e706b9054e129813702a61cf2550c4b9094e1aca546c25304be01841d5873c94ff011456a4a73883629660d5850a8c2314e43084a578f02022a501c97310a5182639d860892e7280c4b9846f0fd909be137820e94a3115415281330f51281634c8bee92e725cc319893292e718e44848a0511be014c23489731022197431b82fd111a0c2418888a710662b940a5829918220f041678a3292e7037c4b94a318ade106c1db4a2f964a043c43a84f09457081c5184a058c7211b44844a038c7224224fcc469036d27ce0698107151927a606e80d10e790f7e1da83df076514f60fa853c937724ac08389ba939b1e5c30949a58286262e4f98844930b131c202850092ef06bc045497587120b924b9c1ab025d250e25084b10f59245e0d284df02e501d620d84dd070e227403a8172919b15bc1538a108fb70bec43f41f9811a07e23c5ca67134a2dc20a1c143104a1e2c43f88cd0fb62262466c143104a020440187bb862226da3c5c143104a0bec4db473b8daa06e436b460986be0d840d28454844f0ce422a4197844e1bac3728d9a8287050c43f8633120e18240cb46f584be095c04b84f48c130a643198907028621fc1b382fd100606c40d48ab689eb05fc466447985e621fa167c3c707a616e20cbc2f31131055e1ce8b408287055c44c83ef0fbe050c15084750ffd050e4828157113226dc31b82cf0e12200c0a18909120226dc2aa89530926055c44c8add02ae2264196871b0ffd055e4db81570286242431b8197119205ac0f1830910061f8c55d89170f59065e48089050aaa065a0abc1431212055c482854f136e18dc0cbc70912a6121439d41878fc6200a0abc9b70286242431b89010a9629f43b3896d053a182432887e3090a19840cb858317ea094c3ad414382861a04197833f1132061c0ab8802830f050c34089b7065e1eea0a1c1430f161bd423c84d907820b9c31384f51006061c4db87bb8612226237ac143030e26dc37a88991212078c31b82eb05ce05ac115818d0f76250c473478b936e061c44c847909f21cee3f186098612200a27acbb515d511e60a182eb045a11d43ef8ba50eb611ce0698ae4881f11d40b54187936e061c56e418f834a06e40454187828627a4484832910c619241c4808d031a1c6c18a84c71166194414f8637140e1ffc167818f12021f7c2758ae9100611e43c2878b092625b439d86610ca613d4239858b0b2e103a0a1c18709022b9430480b30fc6050a4acc4d70a0124b62d68d36895304ec2548ccc832f04dc0f783aa82af12a40ab8d51060e12f20abc19702ae1f8c41287db860e26da25ec633120d12a60f78825060e1c2a0f7c3510cca094c0f7884514061f6c66282eb095208ac49684bd00c2056c02d80630eb6022c3d9818d18a924b64968400897b337c25e81608fb7094c55e84a9998a0d3425484bd897a1eb20f7c66504a618dc5da81ef023605ac484862700b6069c0ae41ef83de26da332c35110fe27e41798664832f07bc1a88197026e27e4332419783de065c412870b85fe19964db8844832f07bc4838351032e1d6c319825313f221120cbc1ef120e0d440cb89f902d1065e0308185120e1f7c4318315028e0b8c3178901032e01843ed862b1635065e321869b0cca065c12d828305221c2c48241ef860e0bcc181882510fe211412987e312b20b8c0c2813702b21d6c0f7823704a92566179887f060e209412982eb0456256404584010312057405b8b4c92b30c1c412805b02ba24b655b81ae922f11d425148f988c223f247ac56f0c1d23c620d83b491d710840b948e583620d8a470c4210c2516c62d8859f0f59233613b808a915717f433e48958ade25da43ec4dd0d0121ee028821c90bf138433d88418f2e18523ffc29f06be06e41c447e384a62ed432387db062e1d6c0f78d0700c204cc3f187ff04be09541f3822b1156026c04547ff8c56262c43e47e38f5a1ecc5c8862b04a91f6e129815f02ca04dc5a647bb920a18f418388250f36221c1818309108a200c5da8ae48f3719443b4c91716951d1e31b88448c8f04ec3234723894212c41dc471f8d3206e40d2892c8e330e742258563145d01be0378ba0881f01bc207470f80de25620fcc06f03f10dbe037836e885301bc21446ed80de1bb2382c06f164d1b760378bb6893b01bc24e46af80de1aba364c06f0e311b1603787228d8301bc36446b980de1b02358c06f0e3d1aae03786b08c1b01bc35545f5882a142a299cb2b1089)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4942b5820d0422038c39682011459084631c88d10256043c4bd420d8052224c08d804d0421049601488930236049441f820d009a00c4108c4671592237a106c0291126046c106872d0c6e07a41118639055205ac2338972841b08040ed821e83f7076408f41258052224c09282ff103e0724396820103b2086a0e4c0471919049614e811e8243154c2a788db0a96235c2a380311306207c01488930c6e0bfc41f40318052224c31b883f0062079c08fc2ff103d00c602380310e5a18dc0148893023e18bc159411f820e035405b82d7009a047c0c2821b040a022a08fc7970426326a018c2010e0e326c3cb40298662132c09084690062083422a811f036e04bc0928107024210c401481db168e21ac0ec81c909da211a0e4c45b024100a608f81b7025e00a40928107086a0482018c11f040a0724018810f07460804083819904220ecc54684568393081448d4121839227ec45d8215024207ec590875a83f707244fd811f0052115a090c9fb1176047c0fd80290242042c22a822105a20d7210ac11f038e21844d6420d86660b6a0fdc1fb0dae00c433189fb1176313422a89ad149507ee018866307461b5c4fd88bb1502313437e845513590726018811f0a8e08442f48a530ade15b41d18801072a30f40e483b1080a07ec5e0820d08c21d4a106c11f039e00c40ec8731062a0ca410682151a2e21c42c78461104d085633a892712461e2c442420d8e7e267c230820c83f700c452983a30762107446a41c9987a15b42b78a53023e084410a854706ea06641d6837f037e07240ec83c714a60e94018811f039e0b0c2f281b311761b5413082810b8a345c31f850d14161cfc4b2852d0a5e07ec23085c68bcb2ce4070806b00761b541ae44ed904e0bd444043c7806206dc44b8c4d13ba0384285850300d61a44276803b07a61b5404585e505010e56018811f0bd2294c2b7856d100223f423081b7167a1d0c08583ad004e0e5401d83c707ca119c27685028e8700c408f85e914a615bc2b688010746151c0db8b3d020e0ec4658875b083a07642338743121120061d1802d0052200447e8461125306dc59c4801839a225c43383b107c2109a3a1c3a3120a240442288250b96163c65287430eb235fc2f845e98bd2200408f8211154e1292400c9290dae00c41d08ab90bd2047c23187531956211c0ec81dd104e130418689130d2a200423881b7023e085401881d903ba13041c786990daa1084495cb9d0a1524a62f4811f005211c444bc1b7025d17a608f88d10dae225c39681e90bd1225e08f81db0bd317a441f46d7820e035409045e9823e084465d887907aa17a439681d905ea207a2f4c11f03ca207c186851f8c622372265c10f024b27f448d412193fa22ec092411f823e048436b435789962f82090c43f0241047e28f846306ae08142f4810b0116115c08f81070a3e0804018889701ca24a244bc44307460dc444b872c92530d5c10284570bd2047c085808b020e00c428f84430746080422d88d10eb600ac44bc3b108c210722f4c51f06ae081422b88bb040204b45d180530bd21cb406a89568bd3118c28fc51f06ae081422b88bb040200c42f4812d189a041c087808b0746234c3a980e5005623f41d88469083917a6029804d07ea234a28fc357040a115c45d82010a3e04b45d1804d07ea1d4c06a8bd08a3f0d5c10284570402041c087875301ca2f4222bc8bb10ce2984094435786ae0864198c04d0daa147a16cc04d130d0836488891516e2220208bc90701ca1dea018c209126a00c453b821880e7118c4c0403194ee24d408b8209041a01fc018899113e6076c0f48aa7066a2a82018c20d036601fc44b85471376073c49a811706360824494811b13222a9c16c8315066a0cc4552800903b200c42e285e90792115c318812f01c201ac58e840512562abc55d807308c6237255dc58b0be21d543ab899f13de1474310866f18b12abe425892515530be44424457925218ec22b823a954b08245538991066a0b64083820d036601fc49a8117151e2a8637d85e912312a3e014812e951b00a4525c72d1477118c3a9492b926a045c4948a3b11b5100e50089bb080624ac4c8839f009a09fc638487188e2118446d8a53122105e6181892f02f221c251dc463122124c60da81a38346022a0bcc179060624ba0bcc93102f211a45d7493182f211a4498498d867e33321a3c87d0cfa272c1a38504926324c425a8301101924c6498846f0fd20d4422d846d1222236c26e887d0cfa09fc43e84dd131a2484282862709d128de0da808a944f19f43408347868e189c13f84e8931b1374490834710f924860da841d02e522e620e850a90e318c4482477381a20eac31383410686069c62245258a4a236a39ec541114207d407a8a7e8a4b18d4292473b96aa022a378c41b0a151ace3e682f90fd5182614784650f910a3e14787f10c72116c40145758c6e2022147c4610aea203c15c84fb0eca2e0c4b181b7061a1fbc14c8a43062a0e243eb828f009a1dca2f3c867071115f631788068aeb116c272c631100511ae32b85750c5905c63e887c9117205c221fc29311750f8e0af802302c10f2e31b8ab4871f1a640db836484771a5c304401d854e007434c835e803b1a6439d401195ca18e44018011003a034c077c46f0f91004657281e300220804507811f0216) (ReplayFast.packedGroup 6 0xf2e00083ca899f21f44908626872b13645ed4001872a11a41ca852b099e000441985ed0d1218bc4b085530d9a15ec268867c8aa70e54267800110661a245bb84b10c3a18cc409830114b21fba295c395099e0004419852b0d1211141808667096a1fba267c445056e20bc1ca843108de18bc0b588330d0e2ddc29584cf0db514ae234839489e311d434444ed8c5605ca04cc099103d0836029820c89a711bc0b544d189ba2d7a267c4b50356199c2f784d91156047a048c2f310620b7c04841ed83ba07b216bc81305ae06c4409846f13e21f2a217c6970ccd0cc60d480e1066204ba124c31504910cc604c8053103d0bbe32986610b2e1b1204cc4cf05de0cc4231882708ee1f2c23883a50552205404c88330ca2134422086390c6a204c6288ce30eca2c0c18c8819036e0c3c21744d181ce03845ae88128663156419844cf88e212b4257883109971fbc25dc30f05650266236882508c6209c23b87cb08e20e9426e844b074212ec265869110320c243f784af035603842208503197e02640b244cb89ba24dc2f185df12621414255849f0d9912ee26e868d17c617345128acb0d990e9e2f983a70be1115e2b68053167a14ac10f4435883605ca15ac2b51a9d10be0b287ee85a31a641b0842f06bd0aa615482d0885f069425b405580fa015216bc63910490b4616b82d0824b08242b3812485af209416b82ee878f1a6444a43c58d3206c425786f085af197415b8c81102e0c3c3f7803d05ad0ece2f985f104ca0e9e04986ec872b18c441243578d1e22740c7850685df18c441842d785de2ddc41282d70c620d2a177c2ef10560b5c317834a83db07b439b42ef8a26043c22182ef05ae0adc40c834b0db629ac1ab885b067e134c4c683bf09a21a121abc8190696046c4038832866318d441542ef902e206417682d685b7159c4b742d785520b4641282b38c72204a154c17f16ed098623a87ca84271c34225818b09d5084606c80eb078902b605680fb085d08362b6822283f712bc28541cd8d32063c1b241b586ba0d7c277818e805b00b4586415b8412159c4c8812586661b5422a8aee824715bc092411f89b212842834031821e118c0184107836a0134053812f1256056c285406980d205fc4224069820e01a407280d50eba047c085893901c21b6a08fc1070246068c278812c80d301a4083c10f00a6047a034c1230256312c0978107035601a43ae89390db5072e318885080d3048c09781ab00d2079436d40698246312c09781b5011608140d581cb021e110c10a821f043219cc3cb85b3039a12ac034802f070a047a0e6c1cd098215120e5c9d302ff116c087412580a623c2091c461021d047e231883e821f047c087844f02fe072c08f8cff02462a9c104866303f60494087863f145e290433c84691349072e0bf811f021e04b4029804d154e081410481cb011507ee0bf811f021e2a9c1028209034613c40458b3d039706341d08b92834701340da812c82ff2acc08f41258052047c0878a0f024a1d840238b2519fe00a40728899021e2acc462817f040a068c0454125823e33fc014810f01aa22640928053164a13c40d1c4690369049608f8abf074e082208fc0291136047c17f83070b41047e08f80291136068c4408a41021604944d9875308ce0cfc41381cb17221d7c02c81e519ea097c4588ccd149a0fac4c041a385da0bc41778847100a340c4134125823e00a444d820109a6049444082ef104d049e19f82e505ce111c2674125823e0f5446c846719361ba449c8752824306d459c411f80520484423811f121a226c181862f1225047e0908847023e201448a80291136046c289816b01c20bfc18182ed104e244c44084bb14990486014889b122a046c092411f8052226c48a811b023e0494423411f80520c0444d40318c7e047c090881f0052224c0d1883f006203540fd88df1366049c53641fb81aa041c05b8029112619a417688790f5621d409e8a3f011500c60148893023623440fd88df02d6000428988db134600c44c141fb8052224c4d982ed10f1068e08380d307aa0b5c05b8205030a022c026812a824300a4449811b0242013423388df042220fc092c6371591048608f802911260bfc68a883e823f068c468811f0e5a0804553897a823f00a4449820d0c6e20fc08f812511b607ec09088df11b2084c10ac28d19e1084e090821311bd083609288db03f6048446f88d90982085410f41fb839e07ec39681ed03ca08320fdc1cf04c1068e09088df11b2049446d80291126068c0e781fb0e5a09860ee81d9041b235c4d0881e83f707a40f2811f107d068e09088df0346081410082130e59068e092821f0c6a1302090c0291126049446d81210c7e19a400088d10cc6234c0fd872d008e039453e8765133e2e3443c812f10ea233c0fa820506ae068a0fdc0291126000446881fb0c7220fa0fdc0291126048453e8765133e2e3443c8a4f023d04960148893023604942b5820d107e07ec130872d05662a6c154846684c307ec0148893041a20fc092856b02360984159c8df02d60c0417f83030ffa207c46e84bb07022cba130c0470422207c14e8219042b0814109c0470426234c4f2866312ba1372109c45b08c223440728c4b146e04ba108c02905fe224a0fdc20d107e07ec39680291126079408f41fb805207ec449420d928e)) (q (ReplayFast.packedGroup 6 0xf2e1f282850fe20f2c55a43f38e32155442743cb88ee20fc23783cb10890f96237884508ea12bc14287f08797094c65a8d97104611041c28a4686f30a8400041d78ca21df43ac87870cc217c433684851309070e0e181d686470d04172427184e219fa190c7a3108d065e0cb88bb066e2bb2147c36106ce2dcc0c482710115089e3188862815714341bb837908510046055880f1092089c3f9801105f60002113c227038a0b7c23481b7051e2ce4541428f81a6038c3a681db150606dc1618053167a0c84086828f10090c8622a836704320d743488ac085c318e43f842278f9211bc0e2c6391005065e1b0822706cd02ae27d8765133e02ac40881970f9218c42378802832f1a2c31987f105ea000414c8add10520d9a055c0ab07961fcc3048805063e19a415886430bda0b7c3a78b71117a131c2e281970f9213ec3b28963059207d42a184770ff9065e34b81b70a0a0d840b984b116e610942ae88a081570f2c3f9831f0c12196c158864308ea18cc3f8893d09f61d944b186ff133e265c3eb874f06460c8445e82f50992172405582e1038a065a1e5c0290f9211d411d433185ee284a16bc02904760ace3188ab684831324606423f848208fc33a426984da09a213cc19f12ed08ce014885c813b155404e408188ea1f9201ec631113208cc468803d120a1a5404084b503621bc2040c9050d2a0a9c6198ab6807b22641198001007a050c0408844807b226434589090c7a18bc48089df0ece27bc01e8ca502d100f646881690ace1a2c484863d0d2e277c3b686cb0ece27bc3b8897d0eca258c2aa858f1166074c04e82f50a3a0dd443f86290a2200f415f88630032118448588fd0f8a150435a85c503ea1f7c2f885f314fe024c30642618b960e6c38b871304c2299c2f98093080e1b04193870484c3161c2ca8bad181a1ac2119c0010c6222640b4808108e21a5a040c08105ea21fa0f6c76714f90296004891e813b074c2904099895e06c4075815f168604cc119808a8003000440f83cb01320006052882503da20c404e88270002206423287cb0662132a0fdc41b119907b63188825014b2d7c04ec1ed03f6209413c883108d211bc3e583f310660acc1ce897f0e1a112c08684d7013a029418782610fdd0296418882508d20f9440b8001103211bc3e581b705ae111c2618a070f52029428543e58002206417e82f905ae1fba04ec1ed03f6209413c883107e620cc159839d08961c34000881908d211bc3e581b70822142c1f2809d15110fce000881903f6209423481ed06a90ace000881908d211bc3e581b705661fbc17e8267102d0ace3288001103211a423787cb036e0b5c03d850514e6131c417854f0abd09e60fd882516ee09e43f782b3102e0bdc22242b383da000440c82a9940e10fc133427983f620945bb8001103206a459e81ed021a09860008819035217da109cb0307f507ee31882130552000440c833105660adc640881703da07ec66682e505ce04cc247844f14a20d8c47287dd09d609e41fe41fb8426000440c83310f960acc15b8c81102e07b41c481ad08ea10740fd42138fde18e43188813061e20c20f6c001103207b410988330d1620c423488250996109c0f6421383da000440c8213105e1a544188469104a0fcc13087ee884f11a4412800110320986198826087e711a425d8824842719a40f685ed09de084c40b857f0b6607b42f685c704c1084e2d9866903da17b427785a10c62084c31783f284270e742e1821287e707b44b7839d0002206439b83f300960ed46978cbd084d171e4b7839d0002206435a897f00a61cdc0cc83df076a328c21345a1855220542d081830eca28220c1c54f0305168633481ed0bda13bc22183a500020aa440a881b0f2a0c9c1928d3f0a9e172c3348ce30eca1db44b2899f0d96168460c45b38cd207b422183a500020aa440a881b0f2a151c2b685671056172c2868ce30eca1db44b2899f0d9625040c18c19064e16861cd83a70e2616142c6806f175a19645c44183933e258c2e586430ed2189452f82cb030618622bfc2a9102a24f422241ed8002206434b86910d3220c4419882f03da159c2e5854700020aa440a86430f2a15b4415858b14fa1e6c3b68327064a0efe36583a683db0efc00088190d2e20c434c882f0d2220cc2bf839703d914b622a822283db0aa440a854f0b96194400088190c8629f43b2896312ca267c60c852d0cda20ac31484c70c6a209423787cb036e1dac0f684568aff0efc225800110321a64417854f0d2220cc34b88310ca2131c2afcb890f0e267453e43bf8002206434b88310d321a441ce855f05ae1fbc17e88170a821f143e083bf07a60bac69c80b50e19157e00088190d2e1a4434c855f106620c432882a9102a190c53e876512c6267c3e289950e79157e1ce882f1062000440c85551056157c3e28207077e18dc4098c81061e205c3f786e10aa7107402883b489a3081c57043cb88da20921aac4dd10fa0e1c2df409181ce24a202ec5ed13b623d2000c4d107960004048881706a20d2c55a82b3104a11b42378b7706aa207c0b5883300ba28d4313405d8122205c1a8800106960acc1e5882508de05ac419845b104e2ad423484dd0c362ddc26881ab06aa333434282e50afe1bdc366861f09660172267c4dd099d14ae346899a89a3000441883090fdd) (ReplayFast.packedGroup 6 0xe1c488807708220b0c03381b7051e2cf42f4438788b6241203bc90508d2241403383871b622414033869100ee0f1461243878d2224142df845b12220e1c6c64411920a21b4033802918490f8e234890480cf228c4448007101a019c1a9c2fd125d019e0bc81c0800f0d4c3f48007114605e4237861e800f001c292884e800f0d4c3f48007125e18340d88697096a210c60583670532115423b8185031a236c0b083e30a0e1044033400786a61fa423a81b10c5224142578351061a00044ed833d000e2db2314c3531849187e354884e8b7711bc482400786a20b7c003861f02da16ea30fc2530e4e005a306c353149114961a987e9071b11bc354435386a60384482846906a6037c42780dd01a214941c6892e8a4b0d4c06f884f02f2228c01481a901c2241434b819705520a3c59e8d8c86a7183449183530c1a248c0bc88a3035204bc02985248c3b23b4000460d8a2618340d58b39025204bc4f080f5009a18740228179114600a4436855d0d2e193c4978765061a258c00087fb062a1be230ec60d035604bc02680470252213c68182c1187202d46b0460d88d224140218179114606a459c8a5c8c07219c22a838906b917de0b9850507c210922f7c109025117a61d084508b5732bc1e8422b845600020cbc68b032d09b610c821b00a61302135c26b04da1f5a1e6c17711f5089e238885d08d2218c23a87cf044e21bc18787f30b560f32113c469044d095612a80008bcb25fc1ce80530ace0b6c54086fc8bc3218c2efc63110dd16f608788568b5703844d5424d8cae1c820a9c65d02a60932248ca97023201f43d44187830e00021c6c38d002d026604c87cc890f203c243849117bd168626e844e8a571f2407d8804816304b4058812e881706dc1cdca0500010a2e0a1884484c314342e586490eca1db44b2899f0d9630644a082410736098438b87130dde01bc2f885f308160a2a1cac2b304e90d5636a835e84eb0d54319827486ab1a2434b87ed057f06543e942758f9a09d43f486310c5e1f7c3f285550a561f3c1ca87d306aa1fb453e877112fa0afc2d58b9a857f0ab425a85a10f92317c18582bf00020bdc0e787d1053235022d5cbfb0fb209d43f4862f0fca15541aa87ed14fa1d944cf83950fa6177c3e481b10a0a142c33384c709ae187420e874f0b5616f44d787d08bbf0e543e9830b00020bdc33387d10b6e16944dc8a87031e171e26b850486ab0e543e986310fbe2e6c23683550fb116ae25a83f10cce16dc5434395832a0bb43f687d106020bfc3e48001096a0fc433385b7072a2a1a295c7cd0c621f7c11d87d3032a1fb429581950fda0cfc17687d08a5721f45cd44598836158c38f42758c621f7c2ef86930a56199c2d684590fda06543e986330f9a3324000862f0fca074c66a8a870b0609d433a874512fa08ec0e987cf141a0bd418580b90fa2191c3e442758d2614ac33385ad0c621f7c22c87ed032a1f4c6648cd5150e1594153801d0f021c7c1b18507031a11b4240808b069e1f6463c827510f514ae2d0859d08b21fb40ca87d30d260a9c44a84ad17f21f6222cc5ab0b8e12b42d087df0a56269c3f0841b08b1171e34985c70b5a167454384d90a0216b42ce8a8709b21a4c45545c78c621f7c2e385df88362c622e3c6930b56185c3cb84e10d0218ac28345ab8d2616ac2d9c59d0bae16045f1867f04ee1384045879711c116ae2d985c70c6216ac3ef45c78d26137426c84e10fc22a1c2d685c70c06225423187d88b8f10544e645b3895a1f7c2d0852b0fc215bc22cc4590fb116ae23683bf0fb1168625084b1150d16561d583431889161e2ce85ad077115fe31e83190ed1157e2d580008a6b1184402413f827e015c045438789ba0e1a28dc63f158d0df620d837c868f13741a3406980d220d20f3c56d03ce2c12266c253095e0cf43a580d9062d0a86150836287f7128c1fd44cb88fa05ca264c1ab068a22fc12984a3096634cc3b044c3883623fa196c1b1094604ec196816089770054005801306e5111623787e4887f14d43f044298c96309a213c1e70001101e4d6820e87f70fec25884cc87f72efc25a86a487e7164c2f943c5836e1a441b243bf88361a34280437d926205ca11ac3071071082e4258559107d026623788450c6211dc41f8465108e11d41e588390132214c34883548133214432883cb107211bc4228465108e11dc41f84750236026441b89ff190212bc1e281b10c6a213c425858b046a1c341ce844b09be135c555816102be016c0318cb50f06022c57a820b0bc2151211ac5cb0f4614342aa873f0eaa0df204cc46f108a0fec4288651079620e4237884508ca211c23b883f08ea046c1f98407109e162c1df83110fe212bc0d880990e1a240c3c1848f02bd02660d884af0c7a172c11f866d1696131c18a88830a06104457a823501320eac3ae423f8f0a1e244f786cb047e17ca1dfc851109e162c23a8465108e11bc4228477107e0fcc1e584270a1a172c1df87850f1227bc365837d8cea146c2f985f10036024c1be43bf909e172c0008839053221442c586510c7a19a43368b4b02ee0c541df8ca903690efe3348799106a338c19283bf0ed9109e328863d0cd2240c6718765133e2132203c69908360f1448b87f1096e0c441fec7ff00010f2e1e58a9c87e7152c1f943fb8c6a212a1f2c6270d09))) (q (q (ReplayFast.packedGroup 6 0x38c3a6871d0fe6182416d8804892300dc07787f10c6e20242aa81b7001e073c12182c10b8a034c18d8567167a1f1424843df8ace014c16d897f0df903be03c880f006e17b407788110d421ecc3fb40ef81de01e440783df0fee11a43488792899f13842dd43df80f20c0c407403780f2203c406846f0f9200dc0b787f0806f0f7c3fb800f101a159403c880f006e2044234868d05e61fd448e87b7143a15cc210885e806f10c401b43f98e9a034c16043df901a0a9c23787c908d20f5e34c83c3836e0d9a0bcc0e3161505be2d782b880f336dc0b7846f00f21f2431987f106a2003c218851305fe134c40883d708b611b440287fd0ace014c1ce8a1f07be1a920b7c0790f4e1fda03cc6330dea05ba007c179001e203c03c800f101e05e43fb846f0afa20443e4846908b611b43448805099e1ff20dfc0671129003e0bc87f7060611a46e58a8302f21fdc23787c908861fc41fc863f0ff21e4408787f309f61d943b389ef05e61fd418385990c3618dc6b8814b0ed617643a1850d1312003c3a682b5037e0f0a30dc4fb0eca267c26384dd17e220422ccc63f0c4a194440884dd0c361dac49884fb0eca258c3a18b3d0e9a03d432a853e87f305e43fb846f0f920c0c18386d90fe2160c6b880430582162c3a180d3101a1d3403381f8847f1a6426141798f7a1fc42ba87ab101e1f2c0bc84690b3203bc22d846d100a1ff40db87dd101a08fc18a8b3d07f20d723eec69908360d9c48b84b6847f152c32885cb047e2d2a2ccc0ef02f21eac40787cb0ca21ef43f88637101211a40db839b101a170414c804304da0c540fa83cf086631b2114c3150d962f4c1ae41798f7a1fc43d5880f02f220342c5857482f303bc2c187ab101e1ef43f88637101216643a183790fba034c3a6817904ae08a445d846907351f763de86b10fe11f2e40887c188d203bc3e0880d0d220aa43d747c18f56203c3e0832f0b7e1fd40dc82fb07351f0615383c501dd1ef63d5880f0f670c343d5880f0c3a27e407747a790421e9a3d5c7ab101a1a543d386f58f56203407782a70fea1a5401486330fe20bd40ef85b70ca6065c1b38b7309ea1bd412d81d915b11ebe00887f48f57208400887f50f4f0aa407747a384fe24c22d7c7a7061e0d442f68b83061a1e8c2d7809509f61d944cf89630eea011418a832f0596054c07a860915d22c0440247a799b21e8e5c1830d0f2b1c4c45d4793861a0fbc5c1471d86521c723c5c97302a6214a20bca0302a6105c499477586a20ab404a47738fd61da623789068c8f1f6423788d0880f101c1104473839e097a21ec01508e50a4621e802b18250796377859f02b204cc14881e4888b111448040ab86f602aa239c0130016291c3ba43178c8e0c5a000c473000116562ca800083cf079c00044cd899a0002150c2a1000113262648000865b0cb400041c98392000211ecdad000100f611e803c820f08f40834215842a0002144c289000113fe27f80008ebf1f8c0004759847a32022d8c5b100011d163b98000857b0af400041ef83de000218bc31700011bd637a800084bb097400043d787ae0002123c24700010fbe1f780008e872e9400043c18782000211bc23700011cf63d380008e6f2664000472b910e0002393c8c90001001600280008e43252c000403f807e000219ec33d00010a7e14f80008e3f2b0c000471b8fce000238bc23d153d1c4e4dc80008e0f24e400046f98df2000220cc41900011c1639580008def350c000416d82da00021a6c34d00011bbe66280008ddb2cbc00046e99a060002370cbf50001052e0a580008db7350400046d7847a2ad2366ccf900011b166998000869708f41a5425384a60002358cae500011aa659d80008043008400042bb85760002342cc7500010fc61f880008cf333a400046759982000229fc53f0001007e00f80008ce71ba400045c3847a170a331cc8f0001194e56e80008c971ef400046298f66000230fc793000118363d780008b83290c00045bb8e3600022dbccc9000116d652780008b5f291400041e183c200022d2cafb00010a4614880008b4708f45ce459f97220002292cae70001104652d800087c729c4000438d9442000202dc05b0001016602c8000849f093c000424b84960002114c229000109461288000851b0a34000406b847a01aa117c22f00010e1e2d2800086a7168c000429d847a1702030c061000108b6116800085330a64000425984b2000212dc25b0001018e031800080bf017c000429b8b6a0002147c5b70001095e12b800084bf097c00041e5929a00020f1c59f0001077e2d7800083b3079400041c183b200020bcc1df0001053e14d800080cf0a74000404383c6000200bc0b10921001e003892f0382001c4978631120a05e4003892f00ce1fa402188a310420aa2003c007101a005c0a7413f884a05ca00bc65d00ce1fa4021828f0002078c31b8ba5027e0b0416780d30782005a147c0070622203209fc04303c62e9416080d3002e08b41e08a3305d60a6c09f4067800e2034033892f071a053a0fcca33000101de18a81f90711019e31885ba8087019c03b804280cf019c42780779112001c17b880c80cf241461283e300ce01dc482828f01a6038c6b080170406285c6c6428f836e241459c8d8c80ef241423480771112019c003880d0d2e0d4a03bc905184a) (ReplayFast.packedGroup 6 0xd1e1538894852f12b44a14197868e1eb20c0c19703021054349811f054e225430b86130aca14a41c7827504e318c447341978d260a9c0c0889511ee18c423687ac830316b400a800b0026288c2d680150016004c1b98631125a11b409188f6823f1a4c1e68181023e16b40cb827109ba13644c0846504ea130c1ee4271832e0604349835713d61a020cbc11f0b5a0f3425080150016004c51181970301047e0c08693052e09c40c7850b052e1a4c0c08271031e047c31883cd0962250c1538895068f11b447b4297830210842df86930d0213845374271852e2e5a0c0c693068e18c41f384b1082a17d41df83b704e2060426e85cd1262022c1d18cc70c8e118c21f42718bba09c430943e7879a0f9c31883f90f590efe34983be87cf1a4c26c84a1077f14144e58a26868f16b41e6834707ce18c41df84a112860fe600a800b00260e021f3c4dd09b2260422d86310f590d1e2d683cd068e137426c898107bb118c47b4347879a1a4c31886bd08c611b44a1834711f90f3634985b2878b269444c43b78d2616b425886130bea09c421b43999136116c44c438186e6116c1518752848f0d4403d824703c10dee149835c86ef20e467788a486df051c1fd4255846e076412a4335846a214218bc1d90ded03b6076800e82630ac426a87330da61b24098857717a905b60b6831685df0e2417442e1896e0e3a164c30b024e0b24289843109a6228c1a5800f08d211b444984b514e50b5e029856f0f7e0e741ef8a1f129d0b560bf88568593001c1c0834b000e11a434c41ab8356003a135c39d0b8a14ea134c04d0162330a132c29906cd098e134821382ee0e9a0f3c4f30cc10736242849308820716070800e836b0c04007416f81d61c12093c127082e1fb20a9c4a10b8d00f617f803c82730c3430e412792e6214c09381531265049e093897310a604e4176816f111a0c0417f800f11d206ac4f486748273049c45389c3027105be4b9885305da223418082ff0283094c007413992e6214c154888d05ea0a6461982f7001d049e0938d30807b0c2c01e800e824f1e2c3188932816b12bc00740a9926204bc094804d14c101e622c86f080eb06c400740118fd6244c1d4888a801f003c40182e100ea203427d876512c601e400887f501521f2401487f3038a203c18683ef016617040db88bb09de08ac46040b3862a0e241ac87fb01ea2ac2054c075101a01e405480110fea20242aa800f100602cc18a832f065220443f98609100a2a4c10940b3816601d4406807900220b9c3fa40b380ea203403c80a900221fd440484fb0ece27bc059831b05ae329416a8299040a06d452080b5024d03be19383a68167046c24787f3001e200c23a80ef00ea203403c80a900221fd440484fb0ece27bc3b28965001e200c14c813910221824402844f08a2120422383970c1a02cc60c84ab0c621c34220880f06ea31441f38473135104e603a80790d22271c0f340ad84d617cc13182650fad01d603c800f100604e43fa81410cba073431c87130fe201d4056816f14f502b634c818f054101d603a8811028204e43fa863d00f20e241b784c7015a1a640dc88ea815b04e43fa80790712023427d876512c60ca43f980751022050431e836f079a1e44328899f062a19bc13586ab0d821fec2f687750cba02a4404876712da003c3fc83dd05de05bc32f87c9090e02b423541cd8282003c401830d05c104e60a0800f10060be4170407580ea14d403c868f001e200c09c83350c7e073416487fd171e1b44352837b010a01f443b4335827201e434785cd15960ddc1048a1d0fe6190c164c4fb0eca258c03c8315065e0cd43fa8bcb0fe507362388074827303d422780790d1e03d40e68b8f054e003c40184e309ce1a941bd82c90b9a159409c437b8ade259c2098a75076e014404542c981ea17a20e6c079054e1a3c27d876512c60c5419785bf066a1fd43f982b10c860b240fa844f09c619ec0e685e906ef01e4153856502721ee435241cd8ade107a03ac4fb0eca258c03c81cd0fe6190c03a8315065e0cdc2df87f5031e0ac416580f515621684295407580f20a9c1e287c900ea13743bc407580f21a3c054880909f61d944b2889d0d06063c2e285cd0a3601d440284350731073603c8377066a32440e64377854e01e203ac2a300ea0e821b7c4fb0eca267c03c8315065e2ba440841e78d220dbc4058490838b003c2724141801e28f4401405f85ca0b9c1158141027a022c306823700be097a077c631061a203a03cc0790fe2003c4018631057102a60078a9480f3003c0e240378532079a007c079006e17b400786a10fee1ebc05480ef00f200dc2f6800f0d4213ec3b686cb0ece25b44f787f1101e1fe416f837b0aea19442c8858b08d2198418984890e061ca43578be50b922de41bb85f101261032007c81101de02a423787c9099e1fd43f8800f0e86010c39583f8899f1f043fb807905e6203a248c32f0d22063c34084cf16210dee07787f1006e15542ba436f865e1a4438b40a988de01e440787c90152204418387f700f2203c17d87f5065e1c5c2348690815301e4407803709f61d9c4b682fb0fea164c3b686cb13de03bc3f885ed0f221a8432887f70b2211a43308637036e1224404855508da1ff424885210a3a0dec1b780a9167200dc03c85ed0d421fdc07787f1001e)) (q (ReplayFast.packedGroup 6 0x18fc01181c1051223440a6800f0772118c47e805700e2049c0e08067012e171429781f50432086c02686010116189c5994097845a01c40938097009a04820a6c6e904a6262a04bc0670382088c004800f012e03cc0a1860505e207e443f409780e2049c03382f110fe048404b867d0d0e053204bc12f09c6025c2d882588243022c27383e48047001c033875b008e07640e48219051214dc2f5820f11a201fc042827d04f6118c47e82a3161216c412c806100460592052c10f03de1d6c0ec828907fd00be0c387df027a06f4038812706a217b4052886303de1d6c01781b5108a0a2c31980e30a12119c09084c10cc507be0e082011536326c11b402f8eb62af402381d900c208540178a631436053c331883d075a1302052c2c3037a092c42282ed060221fc00782530eb62af402381d900c20c5c633802f041e08dc052413d830e1f7c480813d008e06f41d5413d827a080c0f7875b037b06f415e41ef827a081c0fa8071024e0ea44318743108a07bc0038d0f0eca258c1808a7f001e03d463f41ef80ce15940e4413d827a07bc1d5c75b0e5619920f7c071024e076410c82370e862114176830110fe003c1a1890e827b01c409383ab03de0a340de88450dd204f400783b985e221fa0dec071024e0bb418081bd10fd07be0f78218875701f40a786730d9a08643ad81ef80862114176887f060207bc00743a98412119c1ea807d009a19cc383875a857b2114125c6e9001e0c2425e41e583b200ba0c3c187120e01c409381e508ea1a24145824b0c4e0c04007869b07f20fc40d7805b19be1eb2125c071024e1a2443e827283df0eac09b81ee83cb241c038812706a213c41e24187830e11e432e830305160d44284884503ca0b941d48ccd0c5212cc3af41e58606211403881270c4e0d041a18309001e1d7c15e8253035e016c25184b30b2a18a412a875a830f0c0c1458071024e11d4346407180e20c0c0c3830700e1061e1a880710cba19a4145869d0bda1a7c0c38478830b0c0c3a340718e1601c40078623120d01c60f2887f120e0fdc25a875f108a092c0c280630e3e1bdc11b827900e106160f2887f120e0fdc1a884b50ebe21141fd82530c520ee41c3818487f70794254887e87f30a3c65343d988ea0652125c1c103b20f64180800f026e0bac115824b04f205821fbc8e3081d0f7655b808e830b0b941758185060208dc00786e1026e0f620f2c90705da05a20c3c00705161a34093863d011e241c328884503ca160c2fd86050abe24040b581870efa267432788e704e6152c3e241878cc20c24242818683cb001c047890705161a3409388450c6e05ac08d83a90ebe128c25981e508790cb6346812684cf1374093412d87ba034e1338639120223cc19680d30e96076c22d846d121a235c096838f00a614b2196c351137a18e448080bf967202fa133c351137a212c1338925061a0be4187861d110a003c480832d0999099e1a889bd0d2e099c1b3888505ea0a621ebc2a707ad0f9e23888d6825b159c029802906a20f9c06980e301be039c3a589010c66076c23489bd025a043422a821903fe17ac045841d014e009c544850312aa168c1f685b904ad0f9e029889707bb11a431c890083d3014c153856f0e2226b40f4830d109507a602981e90e96034c54843bf88d2023a1dbc45b120104f6313808b027a0b9a1dac3c105320b3c0fc41bd8e8a003a0b2c1bd025d04660b2800e80f31a6403c404f80fa107402783b5025a02c41ce8118868f15342d3892e84e3023c46e4247894e003a108c83f03621f6418682f910f20c3c00781a90df2094c1238389157a2c520d8c47511ce06c4257800f04e2237408d8639059106c608d88e7030209c446e821111ce11d41818893061e0be4186800f10f206c41968253067a1b14396421191ce147c108834711250ea6184800e8423239c08d847504e223740c084ab061e0be4186800f10f206c40318253042205921a3c11b11ce0c0c0c042c9861e026214ac2f9110100fe115818f007d088608d81818c7202620a9c6390515023e04782750c62239c0c084a10d26106c4ac8631011e09cc13a411f89b6263a047c6930302128408f8631036e130c0a981f3011d06ee18f83a8823f18c434981810c5e047c09386330bda0e8c14a8839113206ec16481df044106ee349811f024e06043178633052a226413a845d0c661a4c08f81270302128431782951072135c0dd8d5d0dda0bd4439429582d6134c4d2811b108a0c04232800f087e135c6ae427388de1dba110c6930302128433341bb8236060425084d709061a4c282817b139606ea0dfc5650836048c02986150a7208820c0c11f024e06042c38631023e049c0c081bf0d2609cc1dc8415052a159430b4295823e049c0c0827307721c8c3498295082a0fdc2fa4273823e049c0c086930c5e06fc1a383bf0baa17b431983b70e4106fe3178633023e06042f6863107ce09cc2ce8693037e0f72139c3dd0836047c09381810d260ee42d6856f04e50f9e1db889905fe21121dbc1270746134c1db883887bb047c093818107ba18c41df43dd8302047c09383cd8862134c58b43bf9132239c0b543b7859211bc13a43a3913e134c480435794aa156447b43478d260d5a0c0c34703010e3e26f8a8a868f1a4c2ce8631054e0d1c1e188e704e90d5e20d85630a45) (ReplayFast.packedGroup 6 0x1f7c47e80a3036e099c0b985fd08420834151429d871a2372093c267024d002e24f83eb053a078c25d800b002a004c47b834f14750a7604783eb053a15ec05a8311065a023c46e82b907420d3c1f2c46312250f5634c84f907aa063a1c6c46d120d054e1eb8699056e2d240a9436f809a0a42171c8e7163109f605e83050abd07ae23782be809b0fac2bd808f07ca013400e863904fa157c0f585fd0bfe15ec2fd85f907d6050c05e82ab836224c4236817308fa284447b427d809a07ac2bd85fb07d61c9423e849f0556050a0f5c08f0af617ec1f582e3093e0cf40a18b9903170c243b9404d8abe17fc2bd85fb0bf20fac047804d03d6062c13e83e905c611fc24f814317321dcc23780bd030e11b4179864706de1f42026c5ff0af617e41f5808f009a09f40c5c1eb0435013649885fd0bf617e41f5808f071a013404583f107ee062c09443f78bfa17ec0b943f181ce037c2658b5887d3063c1cd43e58c6e0a720f5c1eb053a010a1f0c07506cd083610681ef01150a462b7841b0d3226c210cc05316720a445184047808e2a3c10c42b98aca049c15c84f7031a21021eec63901450f560d882a285c710f439242ab88b62a12085c10b05560e74318808f08c23122155c10b0ac614ec2ed82ab11761a5466b42ab8c620f7210fc70d05c62852085c63102150806153816183520d9a085c08f12ba11c404740db81b60b0c2de8d2302c2042c4af41619a46080406d83d51126014c10f82190ade0a0c451873101ce20e406d863514f2227c17a81d3055605821eac2c305a7118c2de410b8402014c36682190216313431582d287a7099c28243c780b6003a1e2c05b02310ef622d850504ce226a1dcc0d901d61d821d6c1c5075702d422042138b961ddc3bf8965133e1b2c4a08b8904262d2a1d4c45105c7062c17142eb826e1d820a3c1370ddd029e09d815e8093012406e812e80a3014420e805b014d047e1c082e705d609dc08f861f00c60cfc0a3800e823f0cf4241811f1a0201f21c0c133026e04ec11b83c10ec2012c0308317011606bc20e80a686df0bac17382770bd6088c045823710f50d3e133844a869b03740688760868f037c358419f8a0a272c0cf808a86871e5c614416182f621ca0a3c1af080103ce0a380f280d7051c0354065828e0192007c161001d057e0af800e833f067c00741af835e003a1a0c4b5001d0cfe259800e867b128c007419b8336003a0cec19d001d016e02d800e80c3018400740dd81ba003a075c0eb001d03a6074800e835b06b400741a7834e003a0d4c1a9001d0346068800e81b3036400740d781ae003a06fc0df001d018e031800e867312e4007413b8276003a0acc159001d04ce099800e82a305440074137826e003a19bc66909dd0cbe334869e864719a41a742ed8cd21a72171c66909d50b363348570824f19f409342bd8d02049a15cc67f024d0a8e341812684f3138409342538d22049a125c341024d088e1a18126841b0ce409341ef866e049a0dec5e3024d06d619781268363177409341a18bae049a0c3c5cd024d061633d812682f70cfc093416f8d1e049a0b6c68b024d05ae26482b882d30f2427f41658c920b320b1c8bf057102762c7809c82bb1944337414d8c7e1ada065c327019504f60f5820c826b0a9c1e341218aca28aa089c029195903862898346819311dc0d840bd89a6008a051c0231131022604488a4814320d417f88568113023c003408784f2003a03ec4d9024d00be08984df089d007e00f802f0c6201c6011846f00ae09d2017c01f0602003c17682ff056e00bc03e805b014201c41178387046e096a038c01f0236022400f82b705fe0bb4180800f005e028418180a3010e038403840a38602003c00f80a300ae12d2051c023056e0bfc1768301001e007c01780a10e8a094c03880dd00ae0e02050c1a700b6046c0508c310a4a058406880e107d2015c317816b024e1a24282402f8236007c044801f05da0c04007802f056e0bfc05080a30c62015a051cc310d120fe4568813509b21cea050c3870c62008c02b808f096a0ef4333809b8d12049a017c301001e007c08d82ff013604cc045802f0111026e00f811b05ce189c044c57d024d007e180800f06060bfc1a8834504a6007c4b58089013602841a6808700ae0dba050c253026e04cc3bd808b00c208ac12a409b84a625ac02d804d0a4a069c0a7815d014e04ec1f08bbe81130d441a28301001e0c0c17f825307920f4c11786ef0d8a04cc04d401f8602003c17f8351068a094c1818773086203240b6877b00c2007c044822f0142021403e813314d60ba40ae86271a3d028617f8351068a0c0c3b984310602007c044822f001e094c064816d01371dec0308254803f0bfc180800f06a20d1412983030ee603240b6877b00c20cf40b1817b0242026c05180a104aa094c064816d0ef6018439c822f05c62efc05e801f02dd04861298773019205b43bd806102c60cf40bd83170115032607580d90ef502f620c859f08bd029606480bd0e1d025e22a81a11b0d00ce019803514fe1e72038c02f0a4a01c202cc07d046e01640ec825e80e3022c313890e80af11a4011c0230c5e061448340238046015c183890680af008c17f8168805f08ac19140239202061c3ef813d005e0d44003854b00e2049c0de80a510c631043b289650a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x322040c023109602fc492830d0101069e58a820c8103093c040419b834e066c053c24b011502061b78081113e029c1ac835b035a067418b808a814f020412a838d05c202fc19b80a701b203ac0a0874a814f0e3444f8063053e091c053429f86f2295411781e30782096c163805b05dd020644f82e101020a7a18bc22b05d204dc0a883170b4a1d2a14fc29f06dd095644f82e104aa02060d4808084ab02fc492802310962aa41c6889f036a14fc1be889f071a018c0da853f06aa091c12a438d93ce0b86011884b003e227c03a82e10b810d561aa837d81b203ac3a542e186fa240405a80bf124a227c03a802310962aa4170838886fb227c03a837c86ab057c08c813706a9095652a860d045e1d2c174806102660952026c0b5038a01321b7c36f11090df605f892500461874425436f817e249401182f910950b8602d83c7023204ec09b80eb07821d2a14fc29f113d02fe05f889f049f008c00f884a80fb01f42824125862a2dc409241e98352057c0998602825b04ec1e3800f0712093c17440d38276034c0d687a881a71c4c09d83c7068502fe318844513ce023c069402385c202fc3f281e9004604b444f4357854e0f820f4c1e9121a18e41db41e98046227c05f87e506ae102c0f488d70c7212fa1abc0bf0fca0d5c0a583e686af008c44f80bf0fca1184238890d03d2235a0c2c1850a0d018e19c806302310d56030874a86871ea4099808a80ab0c8c2b3805485b7192c0ce81ad0b760d5208dc1ad011502fe08d80be84df06e46044239854a0832011c0230c6608e2017c02f1275008e01180bf8c721112011c63900460b6c23481ab017d07fe11181fe8497092c13742e5873a0d3a170c2b70a290b6e06f80ed08890b1e09d813714aa1d2c117806104b507fe09982e680d7016c045402584b6095c0128064804f06dc0298b3d05b6043431b845504da07fc045841d007601ac01383ed1512140a15cc3050557037c16040dd80c2037408c426f84560b92004c0090aa209bc3a842a3924a237415189130c6a116c48342a3924a033c151427d8aaa249413e82a38fd618d43b4427d8ab623742aa89250c6a241c2a780cf1ac908c623489068257134445d4117822e0a4c45d8b391aad045e4838639038a214408b830b0531045e483835d025607bc06a8117036622ec118897483df11d43f5412b86ba063c03a830b0e250116022864f0ece27bc3b8897d0eca258c014886f141a02e409588dd03de06a413e85c106ba0d8466c82f508aa24bc19b888b0266155c0af80b5120d09f6022864f0eca258c3b8897d005221bc50680b9055a0c545b482ca83df0114327876512c61dc44be812b11ba00a443782f70616222c14c83ef08e207ba095c02910de283405c8053112e04bc09581a901ea0bdc1858a7f111607d41f7864d066d07ee02d8061071214fc3bd81370f5107be0db80b306b906c6389808a832f02d403a8107858e0462070c0e1020e061e00f8850809b01341d641078c6202f2070c639017902160648194809b314408c4015802604d400a81b70d320a9c1b2804d031a0624227404d805206dc34c82a706ca004c09a804d09ee1084045827f0c1e23bc2b2404d85c212dc0db8699002605cc309826704fe022c191810707f9005604783e511b9004e009808f002a013434285ed01c2021445280bd060a02d2042c085011e0134009868511ba0a7405a818708ee0f5c3f54187811e0c1445241578c722142090c5650f71004e1f5804d002a160c24286510cc21df44ce8a7d0242004c05a815706ae0c440f14157802602d4188855e8243004c05a80150b06121432886610efa267453e804d07d618d404281210a960c2444f4153803e18e41e541218e320c24392889b03c6119415f830d046a014c2e981211261021620d804d0d322332009c0150b06121432886610efa267453e804d07d6004c34c81fb07d600540268583090a1944330877d133a29f40098153032e166c0f1830d0415004e051846d08b6004c44988f70b3602f2009c5470836004c05e83a30e4a226c2a587be8027166c009404d802a160c242808f093e0cf413e804d0d32182c05188a506ee07ac328866108da116c3be8893113626740ab8a7d0a9604f41d1404d867a127c042804d061e0a2a042c187002a127c19e827d08fa023c48388a5036206dc21a404d830e06c423e841b02e606dc1be8085067a127c047830906ee01341a141b1867a06c4236830f107e054c18488928363127c047829c830f127c0c3818b85c60eea0c3c33d093e023c0c3828b061e241a0c3c015093e061c04781eb08de1fac03d836f0f99061e0ca807388de008a00ac08f065a002c03981b1030e11f424f833d06fa062c19680730016061c23e849f011e013420d8377002a05ca0c3c0730bfe17e4005841b065a2842039c0730016106c196861508360cb41a1827909da0a8a039c56f001500560c781ef07a9004e2d484bb002a004c1b883ae80170aac1f5800b0b360e340c384bb00e5061e1f5800b0b360e340c3832d093e049c25241878016166c1f585fd0362061c1d082ab05720e36468849f11ed0ae62cd83eb057201ce1a7807285730cb423e849f0146063c0b942ab886211b4155400b80160ae4155c3eb11a20cb422d82e311a6049c2fc857b0bfe17f415542b980160cb4064846308da) (ReplayFast.packedGroup 6 0x4be02c812f02c318cc31c8230825f016423a812f0c6205843f541a78ace2c120b0c12f0c622144035816101c60bdc0cdc217036a17040b6c24b11750586097863102c2066c3f540bb81761a8a0b0c0e300d604bc0e281a9034e1702097c059046204bc55b8058825f038c035816d04ca194c0d9820c822f0a640b040fb85320aca071c11700b2038c09340e781ea03ec386891281c701ac097811700b2118423482ef0256039c07183df11f90bbe2388968822f045c04c8059022e04bc238846108d220fc42385e510890b3e014809884eb03d407d870d108d08e62348471108a0df441f411b833a046a08bc30b022e08e413a8058822f01ac0d4823900b20c343ac888b036a0d74234811684730c2c11c42558052218a11cc0590c6208e455b412b80a6159c59c8c4b08aa04aa097c059025e049c12a42b386be0d9c0d6820c84ab04bc02c8255013209d618681ee84ab04bc1598058825f01642388255025e0164234896884ab04bc02c82551ab611c418688dc84ab04bc02c847108d218c44684239847201aa097c059004601ac097825508d21eea12ac02300b209540038cf300d604bc13a82bd8622214215cc75d0212275213ac02300b209540038cf304df11a44df425580d6014c01482a702de15bc111c14f06bd04be02980290352088c003837d04aa037c097425599e627b211cc1a902da0d8411c816084470a9c0b7856f06ca053e534840680d7053c0354221861a08d210cc4610b7901ae02c806b04320bfc0ac83348433229423483ad0145079610388ac82af17945ff406b80d6053e0bd846900b101ae02c8475029e01ac0f2801f02ad079602c8057029d069645485e5116d068631c806880d7053c0358058824f18e455b406b80d6049c02b406b803e01aa0acc46907b901ae02b847106120d1c0e2883f05e6014c41b806b02820ce41238af50876051c37786fb02b207920a7c02300b2053c0cdc47500b1053e23480a30c72229441c830f029e20e43e984690146066c1a24199935a06620cdc00700d60ce412387250c3e078c0d0858080d70714035414f88d2028c452822310721f4c0e2858b0aaa0d544ef876713de25b417c8873033609540358063029e016c24282470c3e308c33c406b833601aa078c3c701e204620c3c381004504fe14c813e80b3061c02c82530432069422a835e8433061c02c825306c105ce129813f08aa09e40b94217942620da0fcc30d013107ce45c80c8830f0164106825304dd05fe18687cc82fb016c1e3817d023105ce12982bc828b06e4134413f80ea0d8a04dc4ab0be901f60a282cf04bd016602c863100fa026c02c801f0441049e00f89ce8137026c02c8127139d026e04d863900b1026e03e86d701362144093c01f00f9026e03e830900b201f40d5821703fe013202cc07d014611bc0c3827500b207cc1778305068101660c380a308de09d40bf8187011e001c03e8023014611bc13a81f3003e01646878d4480b3026c1338127057a09fc4988173080a171404780070aaa1db436585f10b060c5c04d8267024e0af413f893102e60bbc25884a10ed6023c09f84250c660f0402c875c83e701f40518187003e36a20c3c07d0146061c0f9846f060e0b820f9c187014601f40f982670ed607e417f833502020ae20fcc30700f907ce6b2807d05fe0cd418481ab01be2ce40f94187830e01f4051846f05c20c2417982e3077a1f420c3c07d076e028c1ea8219065a061c180885104ce1dac03e82f103f21d0c44582cf07821dea10cc267030e11b446e892104320bc444541f985e21d0c445838f0ef608dc0fc4187868e061a1eac0a308da0c241a3801f05e620fc0ff8836876f0edc21f845b01450ef612a81af029e01421dbc0a31aca0c241a3801f143107fe0d581ff049608dc045805b083a2c72111c30f107101f603e8222875b0c341d1422384461f4c1c6c46f0145088e111807d80fa0e341d1c63910710e36318830d11490e062aa800686fb071459c413f811e026c13382ef024e0af4258827f09d2256c09f431792420c5c10cc267024e086415e42c786220ca2111c0a300fa088c45282c706160d263198838862f099c09382bd04fe13a41a481891679088e03e831108da224c194830d107105ee31880a280fb05ec452863101462e640bd88a5013618cc41c807d08b6226c1338127057a09fc23688931242022c111833080fb026c1a081ab0cce01f44e4417b862e18e441c830f062e20e41be87d310720be4439817b08ee047c449417b828202d4208817b03fe0b9c045813700b606bc3b080eb02310df618b80b50cba0dbe0d5816286b711b40514359955a09621aac6410c8616f218bc0a31732028c1ac832d000e11b444980230aaa162c1aa883900860c5c24c845b113616f432189df0eca1d9c4b687430cc20e3c1ef86250c4208dc13681f508510d66051831708da2e64449845b1136099c49082fd10e60e3c0534355861e0c5e051846d1126028c18b8b99065306ac06f8b38862f028c32e883906ee0be4439814107022e640d5834d02bd0bbe04d8267024e14143d182bc85c309d43f542c78356026c1a083bc853f050409b875c84ab092c0ff808a80d707fc125806b0231086613f8223011502fe19485c11952063a040c219047d008e05f89250046212c1878080834703d40d1424f8de2)) (q (ReplayFast.packedGroup 6 0x194c13281b309ea0092001c03d0c72016405385ed003200f40558003004e11dc23684630fbe23f40db83110fbe03b41558129021232c201ec003003211dc0bf800308e200f41d2802700320c440db804c807b000c00c846d0079000e05b8639016e000c0138059014e17b40c38019015602e446887df01be0c4417d8a7d10fe1d944cf80750ace18f413980c70445037e05c8059014e17b400c80ab0ca2087c4cf831105f62d2c03a887f018f0c54063835c8173016405385ed003202ac171801906220bec03a80b90ace01d42378b9b0fa20e74063835d0aa60e22063c2a505260d0a05cc0590032194405385ed030e008c2c785cb0a1a087c4cf8b4b062a0d7414183f317fa1d5c2198c7a816f000c0fc80188007000c31c802700b2029c2f68019000602ac0db802901720c4417d82ab11e6037c43c81db0e5a04dc05b87a9021209a205cc2c7003102ae32e8469066e050a001c027003202e4055800281730c3441f40ab80320c440b04003803200f40138019015606dc108800306220122001c0270052006410880ab036e116c59e80b90ace014c4f183df03e2000c43240b980b2006432880a70bda0c3410f8847133e04341248890815711a401ec30d1089009e013835b0c7200f2013c03d004e18e402c809d871a0afa013c03d0c7200f40138059003202f41638892807b088400c402780320c340ac82348033009c00c803d08da26d201ac6b90d561a9c37281fd1a19009e00c803d136a00f446e8035013a006405380c1086217b40db832900a605e459c80b11b6a04040138d648143159c2a0409d80b2038404e803d114a21bc01481ee813b00d401e88dd03de01642308913014e17b419b802b0552090c44581cf049d013e23a87d4807b18cc00c403580b2006407089f68033006401a885108da26fa01ac471006a11dc1704035806a00f4014803508da00f42ef8254807b016407082d2806b11c401180a700b2074c23683a501c217b40c386f301720c2c01e88a5032e241a00cc0191382006402c80e1107204ac00c805901c22144055809910721a5c41f883b055220dc01a802b143100660558019009e008c0e980a70b1e178404e898905ea00f418d888a813b0164070817b1149013e055801900b2038423782e1009e08cc449404f80b211bc17080e1009e00a402c82d503d5013e050886f013a013c060c46f05c1013e2b38697036e013c2ae8b3c813b008c0e989a1014d006601181d3014e01642f681870c7a1bcc05c864f0ece27bc185809d06ea000c01e83ab120d000e01180a70bda061c0e9858f00b218f4327876713de147428886f3013a00643b289630eda1b2c0568d99055a2a8c67980c70182116c00186ad0dce1b3c0fe8102815708e40558115107e237442e802912a200f208ac0ab04720454095c2cf1069045605380230b1e074c4c4846908c2178401e8903122502ae08a883f0156237208ac23908d204ac08a81ca849f016405385cb0bda061c31e80230b1e196c18f85ab15e207d4141826c8487029c4d08022822b016423082c3014e17b40c380230b1e074c4c482f5007a244c4458045022904ae483803d108900ae35a83df005604aa11cc05901c220e402c80e1114a02ae234803c806b008c0538059063e16ac01a80aa84471944135866e8157008c05385490a1a0ac402c865b0c92163c5b885ab079e1e143c481f70c5a1b1c055421f8046029c2a480590b961cfc3aa824318e505860d4837c824f171433589f50a85029e003812702c2029a0dfc69906ad029e05383dd08de06fa0b0c21f02c106fe0b081bf024e087e34c82a706220f820dfc059057e029c0df83dd079a01620dfc0a702c2049c1634161800e029c4db846f014e26dc02c812701c20224170808f002a08fc6bd4127824e0c440b080a6824f11d4053812708d218e407682c10fbe32c40d484610bde23f2076c0df01da1f7a093c46907ba029e05381bf024e213c04782bc837f029c18881270132049c02c80e11072213c4288d5b054e00a408586950ade014c11141278616029e0df8127014e213c04c830707ae20e20dfc0a7037e026210bcca9023508062e886c2837f029c0938235035208e20b6c5e719b1049e053884f10a209bc04740a7861a029a035c21f00d6285208ac39d043e170c08a40a7814e001c02c80e1024e023c17088a50d3201d4047846f120e02d41274127814e11a401e81ee81c711d415f40a7800e016407080e3024e06ac04788a50d320a9c00a81bf11ba118c285850512261084053412781c6001c09381a9021611844898469120e0714097c7811159049e02c80e108c2226c16b8bfe81c7001c07181270d320802093c0230a9601640e98469007a0112071c05901c222941df817a814f137c52b406b848e12040af405980b211d40538059024e016407180a708d201ac10b812f05fa18e4178816d10fd085e02c80e3014e11a40cdc3470fbe03b4358416f8232057c030829e814f016423a80a681f7054417440e581aa03943ae40a7825e029c07d830f0f9903ee071806b03360bf409740a7825e038c0358059042e03ec0b782b30f9a0a645b781b5014e0d72159c2ef05f206a417881a905650bc643f81b50b810bbe0d48845056717040e2837d041a018c211805b0075029e0ce81ad014d092e17c8170842f10c4097865d0c75) (ReplayFast.packedGroup 6 0x14342e583d1128200d421682b5015e195c07e82c501fe1b245d38618806b008c28681d1000601640ea870f0dd601bc32b8225040100c602c800d017a0b54051402f80060adc021803d08da224c1448007030e01645628022805b0164006809c8043000c02c80230a1a172c4a083a6802b0e24150401184e2236a006c01500420034016802f006a0044011858b00b219442aa80030c7220e40348953061215fc24281c503561cac0184035805e19740168345005a00bc1818053000600d406d85b5187a02a43b081d9042900d6016802f0606000c187811e805f016406a802d836e2ce4029809102c217b40018059004615540428651061e039401283e303ea0f443a487870b820c54448400d801a0602008c63917b220da006c0150046004432e800d0042000c18189710f4a0be462e8765133a011c43980b5133e027c08f401180b20354006c00d005a004431c8099002a008c2c5855506a2000c02c82f912a60c3c3d08485008e00ba008c02d001a008400a80110046016431e835113be1d9431c89630f9a20dc3cc8835132e011c13a4011805a0054011800d00b218f41a8802108620abc4ef82f90eca1f443d0885512c6011c00885670b8a1f1429e8164805b060400180bf05be0054011800d0b16155402c863d06a2008421889df12a61d94187848512c601d401980470ace1cac0188171005a171404d80118046016431e89df0eda1b2c3b289630b16155400180ad01de0042018c1190882057c030813706e100b606c80eb06e614ea008c2ad0046162c2aa80590c7a277c3b389ef1b321d944cf8963061e254c1658ae9049a119407b80f908f6135424e873503aa0f6a006c015004601640018299004218e40e589710eca267c318800d00220cc4445812500ea0d72006c003017e0032008c059004625c43b289630c6221bc445831f0cb62c0c008400d85c20054011855500b20d4401083a50862000c31886390f86231c437885114fa0ab43b287710eda258c4b2897d0d960034016850d0b9630641e8894100ee0e5c0fb8031064e0e9c2c1858d006a073c0a680bb0de500d6318829904ae08b401f803500be1dec0258385076213f422040358d52232c3bd403188ca060c489402d802a0164011855514fa1dc435d897d0eca258c01086310c72214446387c3000618f414c856701ce1cac3fd8327064a00b405a80750062031a016ca7f03ea0ab400680c3141a073c0e8821d006a01040c9811c804300b4010863900f2037c040883880f3037c15b830300f1037e02c80d581c2013631888a48043005401685ed13c2013431c8085036e000c18782fd0b82008441b83890e5603944334085810a072a059c69704c9021602c8029036e000c14c8a7d0eca258c17b85c10786284c34b80b310dd00b602c8085005a032417040c783f60462018c0d901d61dea016c639002a008c2aa80590b1619740018953090a026418780310f4a0d14023872b077202e404381af051a081c220802d06e204dc20040b98232057c03082ea813f082432e834500b217b4176830f0046155431e858b0006075c2e28411123215140cf8449098e33944a2403180b20054011830f0b1615544a98485000601d4018809f0232057c02d81330361027e17c830f000603240b8409b81b203ac3b140478046016431e89df0eda1b2c3b2899f12ca15542c58651000614342e5879b04c62e22018c2f9185d00be03a85c104121b5402d867302fa046428180d9013e0f8c4e24021907e008c02c863d13be1d943288463064100560038047004200c404d801f004200c4003805314620e1400180670ade008c00a8059008e18f4091839706ea00bc04d814b01721cdc1b8837f05e620dc393810515ea1d043c08d0105cd02e6286854b029a193c0e78765180e087204dc05314620e14001814b011e05ac41c40318042005401880818612013203cc839061e01360d5804c8063011c0108015000e023c31c8839061e02d41b7402f8042000c0038067005e15bc0298289187a0664518402f8042043c2218007073e00c43cf4021802a011c00380810042016415f808f02a60e8c001830f05f2047c43940218042007c0c04021800e00540238059010200844a482be8043000c0108043005d008602c82bf011e008400f83ca8043008c38c854b0a1a15bc20d80590c7a000c0338839061e193c05a876505f225944cf887300f20c542cf809b072e14c40fa82dd004204440a0837280f3016431e86510006057433885c5098e140c043820500f1026e22583af09ae259a040c059008e032415f4079867608ac1404047800e0f5c0234065836e0202023c0070d32000c02c8047026a0a4400981e300f20b3413f8652808f011c31c80c90f99011e00a80070d320324001830f05f202d409f80750fa205c41e28388802b001c047800300b2038404483790d3202e40db8015022e026c28283650a1608fc0c68421011609ec13b804700ca0e4c22080d50ef6070410d860704b102e604787eb13b2023c0018699083604d400986850a02135c3da40b7800e000c23480ab016e21140a58bcc816f2f34051800306f215bc02981c9135a1d6c18781a9016102ae003800308d2241c0518019156d029e5a083a9089500661bc81df003100f61a488a4804f022c11582e8804b080c1f140198b6e1a542628169022e))) (q (q (ReplayFast.packedGroup 6 0x16423080251226045c0978336804b00042308021004a058449f4025800606a40e28063000201640358107090a091c05384bb004a001c0f28120804b0164011855519d90086000800300b202dc00ec1170bda0cda00ac13b150d004e19c8247150d0046423802b107d00362348000800b1c4c1a14001801a004400080a300ea000c0118059000a09541a383d7016621144828187120e162c53e89530eca1dc451c848512c625f40f489d7007d001600680110146000400180230fbe00740108005004a15640c388d1002a004c09a4025802200343ef801d0042001400180a3017e00c402c8907000201d43d880bd12a6121400a8905008e1cac01280c90f0609ca012c11902be018409b875a802b0a6403a8699002a108402d883d01e10016001800d0022028c00081bf0d62035c07480050eb5008600680110fbe0074483887f00420be44224021801a00443ef8031003a241c05180030532000403a87b100b202f40df86b1008624140c380d701d20d7402389530eb6080c242802518ae086c010805480630044006801d120e028c2c18709026a239a00ec001001a00440518075000601640478697068208ec2178905030e0a2c09f8863051e0e1c53e87ad0eca034c2328b3712c6267c43f88fd064624f445e874f09ae01fc09384250a0d006e030875c8023004402c800d017a006c41c803100f6197400e846f02c60afa018c01b006a11bc01882e0806b016400680bd00360224011855514fa1d944cf8963000222941a080111072000c00e846f05c200d4439893d0e9e22f4236845b1126049c44d403582820d3405c401d80b2006c00081ab03d5006e00d8035003a001a01ac01b00b2008c2aa8a7d0eca267c01a8059000201d400180110b8202fc30e8837024a2caa00dc00100ea000c00d839b000d006e01e8023006a162c2aa805914fa1d9c4f78953092a12243b289630ca2000403a8011001a02f4001861d0f9a20d400d846d062620fc56d8b3c807b008c01a858b0aaa01644a984950912000403a801100061874011858b0aaa016453e876713de36643b2899f0dfe258c3288001001a02f40018835003601041894035800600d400383790d320f0c060403580b2008c2aa8a7d0eca267c0008075000600d4014823b0b8202fc170888b024a276201ac0590046155453e876512c6000403a8003002218f4060803d0b8200d415680b3062a0b2c07a8b3d1af500460008059000600441a381ea808318f40204011800200440df80068043000c14c86b10086170406b86d50666016c03e83c68023000c000834700b2003405e8011004211b4237878d0fb2011c0ad402180b2003405e8011004600042aa858b0042254a020c1bb063a265c3a788bd01ee04c2010c2b700b2194401180030aaa162c53e8765091212543b389ef00360c4c16f80210715006e0118d990006016438087030dbe1abc2878b7b17ca17242bc801b03850086011855500b2000c236846f0f1a1f443ec82990086011c4bc856716a5004600880c0800b000c1da400180020034002890700420c3c422402180b200040068005120e0084001829911661ec431e80bd02861a644828709030e29f4023895305fa1d9424d848d10fe258c4cf80bf0e26218c0c7808306ba023418a815d15d209342e78c1f0d9205d46cf40058042000c00680010532023c34b823b030e0a2c1e1886318be1f7c37982f7039e21fc36d82970e26063c0f98244800300840018001000a1264025846f0082000c14c80590ca218f4011858b08b619843f08777133e017c18a835d031e06e438987d1063e0fd43e7405f8ca22d2c2b382228097003400082e28083001c017c2d107d209fc14840058182000602c80050042000c2058007036e008c00886510932116c2c5866108da1ddc4cf80010006016414c80430b822ea40d3400180061d0c0db805911a6000401480430b821cb418a8b4b071e1cac62b83228023000c008840b036e016401486b1008617046da8c5708da237459e8189076a0c8a008c1b70165001601081b700b2003405e802f00220014020804b000e0194595404b805220d43cc80590ca2008c001858b08da198441f845b108e00ac28682128083000c30e4005836e000c0c3800500ca082a008c0210006008c01e80410aaa15640c38065002101060018021005200d406681b700b218f432786f30eca0bdc0e78963142600fe14c85c1062a0e2416c87d6805f00840018485093200f40148035005e008c2aa8559030e08fc008402f80b218f4327802f004100f60db80b310a100d60db80b310dd00be3b2896300060bdc50981b70b820c541c481a30ff500b614c81a6804300b402c800d017a1e9444780a30c7a008c0178839019a0c3c044855514fa1d943b887670eda25944cf897d0e5e27bc3658031055a283417b8c03007e116c38a889b009600f42168041087200d428c80cb0041012e02c863d00461964215851708a50106216843908da0dd435a8892807f016400680bd0046028c016802f10720c3c044855514fa1dc44be80cd00620bdc1568c03141a1db436587670eca267c3d2888f0c7a122c24b8149006a00f421680af01ea03fc44d846d0e1a224a01ec02303a201640ea86a70e1e01bc2e4824d16f217c404986dc806b0ab44cf89650046155402c800d017a1e9444780a30c7a) (ReplayFast.packedGroup 6 0xae006818a804f01d41a8800d0532020c018803d004e01b40458080802302241d280110056019c046808f00fe000c00680a308b60a52047c00d0ee60034051846f1a4e1f4a046c06700f60d2c0ff407b801a028c1728b9a80cf0034051805b88de1f3403f8a18805702240088055010e0e941a88253011a000c0098017013200ac028c07b07a62e6a015c00d0fb5005e1298299027e01441064011801a02240088017003e00ac03f83988057003404e4017801a028c02c8839066a11bc0ca86a100ee00ac029841b0246019c308821c802300340448075011a005c008805b19a1023603a805900a602c402486fd007621a202dc05900b60e9409c800280b70034483887f0fbe194418f846511fa0e743e34011801a21141d2809908b6004200bc089074a016c001830d011201d404c805300fe005c59e405b80ea0d44006805b053200c401e8003004e01b4045c1e10f59009e19e8026811311a40444055837a0152044c00d11f20034042807f1799017e006805900ee0a64037805f04360a1c1e483588107003403b8299010601ba02fc037001a016414c806f00be0e42042c00d156d016e03b829904be016c0024027827604b40d6819d0712009a041c28704bd01561038054810300c401e8bbe804b0094003400984fa29f2000c009000101fe06780008007000c151407d8806000203cc0c5000101de2138000806f00dc000406f8e7a0002036c23d000101ae22b800080d304f4000406593760002031c25d0001017e3a8800080bb113400040598ac2000202ac9930001013e5008000809b1e3c000404b8e360002023c1910001011615d8000808720b40004041986e000201ec353000100ee0ee8000806b15a4000403185360002016c527000100ae2af8000804b15ac00040238c6e0002010c62f000100761c18000803315b40004015906e004e0da8172801b18d400040038a2600060018001111e00740068003000222cc447836b00b218f4011885900321f5431c883b055a004c2a5864f0eca2594036836d183213144614013805a000e02c80e10612004a000c00d002a00840518255001a00843d880a3002a000402c863d0046004c0018461004a00ac016854b0c9e1d943b68965133e1b2c05583d10bda172c130829903ea07dc120840904da16142c681cf014a1bca016c021001a000423088fd002a2f3400680a30006014c016839d0ace34ba012c00d108a18cc006828b00b2000419b85ed016d008600a800100420b0c10c802100520052010c021004a0134015c30f0025009600a80210c62000411380590c7a008c0098003004a152c327876512c60c3c17b80451116073c3ca803e804b00042308013004a0c3c48940258002179423882b704222372010c3a3000218e423081cb002a18e4423800100b2008c00986510926008401280070b16079a012c001000611c441f80530c9a0a240e381d90571008600080150c7211c4008401580022adc00a86310026006418787ea802b000455b8019139d004e0108015004a003400980a300560b0c0d0402b80b200041ec80248043007c00a801300020b0c02c84610b7a038a00ac00d0026028c318802b004600842a5850d0026005400080590c7a003405180190c9e254c15f81cd182e1d9a015c013002a008c2c580210a960164000832f0c7a001c015864f0eca25944cf801f08e2008c2cb85890b06016431e80010006224c02e85c50a362eb464b402b80b2004c00c82bf002a008c2c580070b060084000832f0c7a000c012834700ce274441a87650632267c0ae85c50c1e15bc6ad4025802600341d180a28043004c0008059001a028c00c82bf0042007c2308157113500860098001001a028c001834708c2211c2f28d5a802b016407088a48027003400988b30c62004c4638013002a00760008029009d005602c8023002600742a580151b3227bc0f640158046004c02c801d00060a64000863d06d2160c2c58007002a01b439f8a0b08ea11c40e787d50e2222a200ac013001a22cc001801500321f540e2816c803b0004230800d116611d423881a50fa9004e009801988ea000200ac19d035a16ec1c4808b045603ec12d4013802a00c400a80590006003400080190fbe18e416d83370d661f440b8802b042e004a00cc029002b003400e8a65002a008c00e854b00020164322800306a200340d486310f62218c0128461108a193c3b28965016e0f4400c85c1127a09840fa887f074a0e24260805b02aa00ea00ec059002a1914011850d00060d440068021003a1e343f5854b03361f3414c864f008e0be43b387e90fa205c44f7802b002606740d6808b071208ac17481510cf100ae14c81e3045e096c02d8974803b005401080590c8a000c0068001004606a40e2854b03360074230802b055a193c2e08765062a1afc094402b838a06a40008059108e05841d080a7020d007600183510002007402c4021801a00843ef401580560054018c029072900ae00a8631002a042c0c3800100b218f4001800d0fbe218c0d4846111fa0094422864f0eca17044b183150fae07d405088d108e20002012c00d0cba26da00ac003001a066c01287df0fd61f34125800108c21f8400687df005622ba009c01300c600540af402b800201640358567033a06b43718540803b007404a4025804207140d480030002)) (q (ReplayFast.packedGroup 5 0xd3c0a2400f800a0024000800307420d3c45a400b854e094c000820d084201e430a800b03090026002800f002a004c004830d000200840364009800606dc0108017005221bc03b893d0012222c3b28963007d005e0db80030c7e170418a879a802b001400983d7000d004e000802a801f000401e400588d200040068bcc800300840028001001e003448380151ac90006000800f802e0016011801d000300340148003002606dc002801900a62ce4000800e803b008c16480048027004c00682308027004c042401580a6025c0344013800a0c4401b400580620014194802d0062005400e80130eb2222a016c003002a214431f8031000a01d4014801900a621bc02480b1055a1bf401d89ad00d60a9c4b1892f0eca002200ec037000900560188005006e007417d830d0029007601b801d00ea000c00385cb0b26153c31f8a090f3608a43b6401d847e106c34c833d119900160118005002f1fac0068768800b00c404c830d00720c340018075005e001c50487650eda258c4cf86cb0c3a000c0198075005e001c2a7863f06a2005c32885cb0f3619b40bb80050b060eca002c077003200b400e8005145100c60428469006200344834031806e00c4161800d04a900c60d48035000e0104001854f0b2628243b3876d12da1b2c006801900a6019c45987b1080e0a0c22a8167006100d60d48003006a014c66c82a7029d00e600c829900ee086c65e82050daa046c2e040318072000a002c00300320a6403b8713000a0504107887a8007000c018807d00a60192018c031009600c4021808500f5010e006809d0063000c018820900b2013c089839f103a01740218c608063056c001c0210005003e05880f28007008c006800300620c3c0074031801a2114595800d00b62112013c14102de0374068875c80230cf419f8af4801f0224008800f004e00c4026834b009a011400f88a4808b003402680a3008a11b45874045801a1cac03b80a300aa021c02c846d001a028c22d88d304ce1dac3968061008a0374031833d11ed01360068b2b0145012e00682e30145009e044800f001a094c0098027022e010400140278112003c02a80870022003429980270007241c2368002804f094c1a880510775003e008800d0112009c051804d0356003c19a801f162d003e00680a3001e2a7458b400f801a028c02586a1114a20e41bb800e809b0034013809c801f00340f082370266003c143825100dd009e008800d0112009c018803d053a0c3403a805900be0a6403b81170b8219dc02682070a760c8c1c7839e804f02240088027007a0c34036c00d0539019e195837a807b003429940318022) (q (ReplayFast.packedGroup 2 0x5040088063028e006a002c021001a00041bb8839000a00040018c5d06dd0016234800d0002028a001c003001a01c40398046800700043e9800d07190006011800f005200140078009000e000c00083a100260052003c1b704a60094003800b160d00562f68001036e094c54c836508aa09e42fb4013841a) (ReplayFast.packedGroup 1 0x460084002801f001a00040018851000a015c19a828500ee2f640d58837004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h84 h92 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z945 84),(R u101 (R u71 Z1999 71) 101),Z2890⟩,⟨⟨(R u71 Z322 71),Z4057,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,(R u101 Z2317 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u30 Z1512 30),(R Z2482 u108 108),Z3601⟩,⟨(R u71 Z740 71),Z1751,(R (R Z2748 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1021 84) u92 92),Z2057,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),Z4074,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,Z2358,(R Z3316 u124 124)⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,Z1568,(R Z2567 u58 58),Z3666⟩,⟨Z790,Z1814,Z2784,Z3907⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u30 Z1091 30),(R (R Z2165 u105 105) u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z450,Z4094,Z450,Z450⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2378,Z3384⟩,⟨Z644,Z1594,(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z2804,Z3932⟩⟩,⟨⟨⟨Z290,Z4040,Z290,Z290⟩,Z1129,(R u60 (R u44 Z2229 44) 60),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,Z1473,Z2418,Z3495⟩,⟨(R Z702 u94 94),(R (R Z1655 u92 92) u94 94),(R u84 Z2677 84),Z3835⟩,⟨Z897,(R u101 Z1933 101),Z2845,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),Z2028,Z2899⟩,⟨⟨(R u71 Z332 71),Z4061,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2335,Z3293⟩,⟨⟨Z523,Z4139,Z523,Z523⟩,(R u30 Z1516 30),(R Z2486 u108 108),Z3616⟩,⟨(R u71 Z748 71),Z1756,Z2758,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z387,Z4079,Z387,Z387⟩,(R u84 Z1227 84),Z2365,Z3321⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4158,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1580,Z2594,Z3692⟩,⟨Z796,Z1841,Z2791,Z3916⟩⟩,⟨⟨⟨Z182,Z4027,Z182,Z182⟩,Z1106,Z2214,(R u57 Z3012 57)⟩,⟨⟨Z457,Z4100,Z457,Z457⟩,(R Z1363 u28 28),Z2385,Z3390⟩,⟨(R u30 Z662 30),Z1600,Z2648,Z3787⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),Z2808,Z3939⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4044,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2235 44) 60),Z3211⟩,⟨⟨Z483,Z4119,Z483,Z483⟩,(R (R Z1497 u94 94) u125 125),Z2430,Z3506⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2685,Z3860⟩,⟨(R u84 Z904 84),(R u101 Z1938 101),Z2856,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1000 84),Z2048,Z2908⟩,⟨⟨(R u7 Z343 7),Z4066,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,Z2343,Z3300⟩,⟨⟨Z535,Z4143,Z535,Z535⟩,(R u30 Z1520 30),(R u57 Z2497 57),Z3635⟩,⟨Z761,Z1760,Z2767,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,Z2117,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2369,Z3325⟩,⟨⟨(R Z621 u5 5),Z4164,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1584,Z2618,Z3746⟩,⟨Z800,(R Z1866 u108 108),Z2795,Z3921⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4032,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1118,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z467,Z4105,Z467,Z467⟩,Z1384,Z2398,Z3439⟩,⟨Z680,Z1606,Z2653,Z3820⟩,⟨Z873,(R u101 Z1899 101),Z2817,Z3944⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4049,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2240 44) 60),(R Z3234 u64 64)⟩,⟨⟨Z490,Z4124,Z490,Z490⟩,(R u30 Z1503 30),(R u44 Z2436 44),Z3563⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R Z2694 u124 124),Z3864⟩,⟨Z909,Z1957,(R Z2880 u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1017 84) u92 92),Z2053,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),Z4070,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),Z2348,Z3310⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,Z1560,Z2560,Z3658⟩,⟨Z780,Z1773,Z2771,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4019,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1073 u69 69),(R Z2142 u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,(R u30 Z1293 30),Z2373,Z3333⟩,⟨Z632,Z1589,Z2639,Z3757⟩,⟨Z804,(R u37 Z1873 37),Z2800,Z3926⟩⟩,⟨⟨⟨Z285,Z4036,Z285,Z285⟩,Z1125,(R u44 Z2225 44),(R u57 Z3117 57)⟩,⟨⟨Z473,Z4109,Z473,Z473⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2411,Z3470⟩,⟨Z687,Z1642,(R u60 Z2661 60),Z3828⟩,⟨(R u84 Z891 84),(R u37 Z1908 37),Z2837,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2276,Z3247⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,(R u30 Z1507 30),Z2465,Z3574⟩,⟨Z728,Z1729,Z2722,Z3874⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z2886,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),(R u101 (R u71 Z2000 71) 101),Z2892⟩,⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,(R (R Z2325 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,(R u30 Z1513 30),(R Z2483 u108 108),Z3602⟩,⟨(R u71 Z742 71),Z1752,Z2753,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u84 Z1022 84) u92 92),Z2058,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z4075,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2359,Z3317⟩,⟨⟨Z583,Z4154,Z583,Z583⟩,Z1569,(R u122 Z2584 122),Z3670⟩,⟨Z791,Z1817,Z2786,Z3908⟩⟩,⟨⟨⟨Z178,Z4024,Z178,Z178⟩,(R u30 Z1094 30),Z2170,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z452,Z4095,Z452,Z452⟩,Z1341,Z2380,Z3385⟩,⟨(R Z647 u69 69),Z1595,(R Z2645 u123 123),Z3778⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),Z2805,Z3935⟩⟩,⟨⟨⟨Z293,Z4041,Z293,Z293⟩,(R u7 Z1135 7),(R u60 (R u44 Z2231 44) 60),(R u122 Z3196 122)⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,Z1487,Z2420,Z3500⟩,⟨(R Z703 u94 94),(R Z1656 u94 94),Z2679,Z3854⟩,⟨(R u84 Z901 84),(R u101 Z1934 101),Z2850,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,Z2031,Z2900⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4063,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u20 20),Z2336,Z3294⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,(R u30 Z1517 30),(R Z2487 u108 108),Z3619⟩,⟨(R u71 Z749 71),Z1757,Z2764,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1228,Z2366,Z3322⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4160,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1581,Z2607,Z3696⟩,⟨Z797,Z1851,Z2792,Z3918⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4028,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1108,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z458,Z4102,Z458,Z458⟩,(R Z1364 u28 28),Z2388,Z3403⟩,⟨(R u30 Z664 30),Z1603,(R u60 Z2649 60),Z3789⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),Z2811,Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1148 7),(R u44 Z2236 44),Z3231⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2432,Z3521⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R u84 Z2686 84),Z3861⟩,⟨(R u84 Z905 84),(R u101 Z1939 101),Z2858,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1002 84),Z2049,Z2909⟩,⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),Z2345,Z3304⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,(R u30 Z1521 30),Z2541,Z3645⟩,⟨Z769,Z1761,Z2768,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,(R u44 Z2128 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u65 Z418 65),Z4085,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1250 57),Z2370,Z3327⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,Z1585,Z2620,Z3752⟩,⟨Z801,(R Z1868 u108 108),Z2796,Z3922⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4033,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1121,(R (R Z2221 u108 108) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z469,Z4106,Z469,Z469⟩,(R (R Z1388 u89 89) u92 92),Z2401,Z3443⟩,⟨Z682,(R u30 Z1620 30),(R u60 Z2655 60),Z3823⟩,⟨Z882,(R u101 Z1901 101),Z2829,Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4050,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R u44 Z2241 44),(R Z3235 u64 64)⟩,⟨⟨Z491,Z4125,Z491,Z491⟩,(R u30 Z1504 30),(R u44 Z2440 44),Z3564⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3866⟩,⟨Z915,Z1958,(R Z2881 u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1018 84) u92 92),Z2054,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),Z4071,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),Z2349,(R Z3311 u124 124)⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,Z1562,(R Z2562 u58 58),Z3661⟩,⟨Z785,Z1787,Z2780,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4020,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R u122 Z2160 122),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z443,Z4090,Z443,Z443⟩,(R u30 Z1294 30),Z2374,Z3339⟩,⟨Z635,Z1590,(R (R Z2641 u113 113) u123 123),Z3762⟩,⟨Z805,(R u37 Z1879 37),Z2801,Z3927⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,(R Z1126 u94 94),(R u60 (R u44 Z2226 44) 60),(R u57 Z3118 57)⟩,⟨⟨Z476,Z4110,Z476,Z476⟩,(R (R Z1392 u92 92) u123 123),Z2412,Z3472⟩,⟨Z696,Z1652,(R u60 Z2664 60),Z3829⟩,⟨(R u84 Z892 84),(R u37 Z1910 37),Z2839,Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3257⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u30 Z1509 30),Z2471,Z3575⟩,⟨(R u71 Z733 71),Z1732,(R u101 Z2729 101),Z3875⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1974 7) 37),Z2887,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),Z2011,Z2896⟩,⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z520,Z4136,Z520,Z520⟩,(R u30 Z1514 30),(R Z2484 u108 108),Z3613⟩,⟨(R u71 Z745 71),Z1753,Z2754,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1044 u5 5),Z2060,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),Z4077,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1225 84),Z2361,Z3318⟩,⟨⟨(R Z593 u92 92),Z4156,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1571,Z2586,Z3689⟩,⟨Z794,Z1818,Z2788,Z3909⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4025,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1103,(R u44 Z2175 44),(R u57 Z3010 57)⟩,⟨⟨Z454,Z4096,Z454,Z454⟩,Z1358,Z2381,Z3386⟩,⟨(R Z651 u69 69),Z1597,(R (R Z2646 u113 113) u123 123),Z3783⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),Z2806,Z3936⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4042,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),(R u60 (R u44 Z2233 44) 60),(R u122 Z3201 122)⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2424,Z3501⟩,⟨(R Z704 u94 94),(R Z1657 u92 92),(R u84 Z2680 84),Z3858⟩,⟨(R u84 Z902 84),(R u101 Z1936 101),Z2853,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z2033,Z2906⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,(R u84 Z1209 84),Z2339,Z3298⟩,⟨⟨Z526,Z4141,Z526,Z526⟩,(R u30 Z1518 30),(R u57 Z2490 57),Z3620⟩,⟨(R u71 Z751 71),Z1758,Z2765,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z402 1),Z4082,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1239 57),Z2367,Z3323⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4161,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1582,Z2615,Z3701⟩,⟨Z798,Z1856,Z2793,Z3919⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4029,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1109,(R (R Z2218 u105 105) u108 108),(R u57 Z3015 57)⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R Z1365 u28 28),Z2392,Z3424⟩,⟨(R u30 Z668 30),Z1604,Z2650,Z3801⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1896 101),Z2813,Z3942⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4046,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2237 44) 60),(R Z3232 u64 64)⟩,⟨⟨Z485,Z4121,Z485,Z485⟩,(R u30 Z1501 30),Z2434,Z3545⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u84 Z2689 84),Z3862⟩,⟨(R u84 Z906 84),(R u101 Z1940 101),Z2859,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4000,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1009 84),Z2051,Z2910⟩,⟨⟨(R u71 Z361 71),Z4068,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1215 84),Z2346,Z3305⟩,⟨⟨Z540,Z4146,Z540,Z540⟩,Z1553,Z2547,Z3649⟩,⟨Z772,Z1763,Z2769,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4017,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,(R u44 Z2132 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),Z2371,Z3328⟩,⟨Z629,Z1586,Z2626,Z3753⟩,⟨Z802,(R Z1869 u108 108),Z2798,Z3923⟩⟩,⟨⟨⟨Z189,Z4034,Z189,Z189⟩,(R Z1123 u94 94),(R (R Z2222 u105 105) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2404,Z3460⟩,⟨Z683,(R (R Z1631 u28 28) u64 64),(R u60 Z2658 60),Z3826⟩,⟨Z884,(R u101 (R Z1904 u69 69) 101),Z2833,Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4051,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2242 44) 60),(R Z3236 u64 64)⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,(R u30 Z1505 30),(R Z2459 u64 64),Z3570⟩,⟨(R u7 Z723 7),Z1712,(R u37 Z2712 37),Z3868⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1019 84),Z2055,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z366 71),Z4072,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1221 84),Z2351,(R Z3312 u124 124)⟩,⟨⟨(R Z567 u28 28),Z4151,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1565,(R Z2563 u58 58),Z3663⟩,⟨Z787,Z1799,Z2781,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4021,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z2161,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z446,Z4091,Z446,Z446⟩,(R u30 Z1305 30),Z2375,Z3341⟩,⟨Z637,Z1591,(R (R Z2642 u113 113) u123 123),Z3763⟩,⟨Z808,(R u37 Z1880 37),Z2802,Z3928⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,(R Z1127 u94 94),(R u44 Z2227 44),Z3158⟩,⟨⟨Z477,Z4112,Z477,Z477⟩,(R (R Z1393 u89 89) u123 123),Z2414,Z3475⟩,⟨(R Z699 u94 94),(R (R Z1653 u92 92) u94 94),Z2674,Z3830⟩,⟨(R u84 Z894 84),(R u37 Z1913 37),Z2841,Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u101 Z2304 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,(R u30 Z1510 30),Z2475,Z3577⟩,⟨(R u71 Z736 71),Z1734,(R u101 Z2736 101),Z3876⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1988 71) 101),Z2888,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),Z2025,Z2897⟩,⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,Z2332,Z3292⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,(R u30 Z1515 30),Z2485,Z3614⟩,⟨(R u71 Z746 71),Z1754,Z2757,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4009,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),Z2061,(R u57 Z2926 57)⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R u84 Z1226 84),Z2362,Z3319⟩,⟨⟨(R Z594 u108 108),Z4157,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1572,(R Z2590 u113 113),Z3691⟩,⟨Z795,(R u44 Z1820 44),Z2790,Z3910⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4026,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1105,Z2188,(R u57 Z3011 57)⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,(R Z1362 u28 28),Z2382,Z3388⟩,⟨Z652,Z1598,Z2647,Z3784⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),Z2807,Z3938⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),(R u44 Z2234 44),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z482,Z4117,Z482,Z482⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2427,Z3505⟩,⟨Z705,(R (R Z1658 u92 92) u94 94),(R u84 Z2683 84),Z3859⟩,⟨(R u84 Z903 84),(R u101 Z1937 101),Z2855,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z2034,Z2907⟩,⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,Z2341,Z3299⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,(R u30 Z1519 30),(R u57 Z2493 57),Z3632⟩,⟨Z758,Z1759,Z2766,Z3896⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,Z1058,Z2086,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z410,Z4083,Z410,Z410⟩,(R u57 Z1242 57),Z2368,Z3324⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4163,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1583,Z2616,Z3708⟩,⟨Z799,(R Z1865 u108 108),Z2794,Z3920⟩⟩,⟨⟨⟨Z185,Z4030,Z185,Z185⟩,Z1112,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R Z1366 u28 28),Z2394,Z3427⟩,⟨Z679,Z1605,(R u60 Z2652 60),Z3803⟩,⟨Z864,(R u101 Z1898 101),Z2815,Z3943⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4048,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2239 44) 60),(R Z3233 u64 64)⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,(R u30 Z1502 30),Z2435,Z3551⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),(R u84 Z2692 84),Z3863⟩,⟨Z907,(R u101 Z1941 101),Z2863,Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1012 84),Z2052,Z2911⟩,⟨⟨(R u71 Z362 71),Z4069,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,Z2347,Z3306⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,Z1557,Z2551,Z3651⟩,⟨Z777,Z1765,Z2770,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2135,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4087,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1288,Z2372,Z3331⟩,⟨Z631,Z1588,Z2630,Z3756⟩,⟨Z803,(R Z1870 u108 108),Z2799,Z3924⟩⟩,⟨⟨⟨Z284,Z4035,Z284,Z284⟩,(R Z1124 u94 94),(R u44 Z2224 44),(R u57 Z3116 57)⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,Z3469⟩,⟨Z685,Z1641,Z2659,Z3827⟩,⟨(R Z885 u20 20),(R u37 Z1906 37),Z2834,Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4052,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2243 44) 60),Z3246⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,(R u30 Z1506 30),Z2463,Z3572⟩,⟨(R u7 Z725 7),Z1726,(R u37 Z2716 37),Z3873⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1020 84) u92 92),Z2056,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z367 71),Z4073,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,Z2356,(R Z3313 u124 124)⟩,⟨⟨Z574,Z4152,Z574,Z574⟩,Z1566,(R Z2565 u58 58),Z3665⟩,⟨Z788,Z1813,Z2783,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1087 30),(R u122 Z2162 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z447,Z4092,Z447,Z447⟩,(R (R Z1312 u28 28) u58 58),Z2376,Z3382⟩,⟨Z641,Z1592,(R Z2643 u113 113),Z3775⟩,⟨Z811,(R u37 Z1882 37),Z2803,Z3930⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,(R Z1128 u94 94),(R u44 Z2228 44),(R u30 Z3178 30)⟩,⟨⟨Z478,Z4113,Z478,Z478⟩,Z1447,Z2415,Z3491⟩,⟨(R Z701 u94 94),(R (R Z1654 u92 92) u94 94),Z2676,Z3833⟩,⟨Z895,(R u101 Z1932 101),Z2843,Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R u101 Z2311 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z509,Z4133,Z509,Z509⟩,(R u30 Z1511 30),Z2477,Z3589⟩,⟨(R u71 Z739 71),Z1749,(R u101 Z2742 101),Z3877⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1997 71) 101),Z2889,Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
