import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2188754 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318121808009) (lf 1761367) (lf 3490133)) (node (lf 14026940557) (lf 106114751783085) (lf 141302345474209) (lf 14026940557)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 16040943847) (lf 7969822190145161576596)) (node (lf 106113677893777) (lf 14362935495) (lf 3358995) (lf 106113677893777))) (node (node (lf 13221568645) (lf 59926672416811) (lf 123709622395033) (lf 3539297)) (node (lf 1677893651) (lf 8855234388183685070992) (lf 13208364209916567142438) (lf 1677893651)) (node (lf 85837127663781805736230924) (lf 1432179319744348190) (lf 141303419347177) (lf 85837127663781805736230924)) (node (lf 93469629776035) (lf 128106595147913) (lf 3424547) (lf 93469629776035))) (node (node (lf 92919001391241) (lf 8707709974640019669132) (lf 6241755165) (lf 3408241)) (node (lf 47832446984211) (lf 11437260579666835849238) (lf 132506789404873) (lf 47832446984211)) (node (lf 6375858207) (lf 12819292319) (lf 17181819070) (lf 6375858207)) (node (lf 1368103) (lf 7315497029) (lf 3424567) (lf 1368103))) (node (node (lf 95118293049477) (lf 12819226791) (lf 1843297) (lf 3383707)) (node (lf 18143619751945) (lf 12416639129) (lf 893005) (lf 18143619751945)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 3350935) (lf 53328528777241)) (node (lf 819750800968704162) (lf 12396716465226405969936) (lf 3375433) (lf 819750800968704162)))) (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 188022327394326) (lf 3424599)) (node (lf 11879587985) (lf 132504104607919) (lf 9445746396616225063072) (lf 11879587985)) (node (lf 1269787) (lf 1581245) (lf 1974385) (lf 1269787)) (node (lf 123705863905425) (lf 40136939708425) (lf 3408153) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 90673421238059478307651620) (lf 14967087323) (lf 3457381)) (node (lf 86321931657363) (lf 1515685) (lf 127558852591782) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 1581247) (lf 9445818464107210014928) (lf 6936696433977169445004)) (node (lf 3020202019) (lf 8560226109437932765320) (lf 3408169) (lf 3020202019))) (node (node (lf 900803498022609028) (lf 4228243499) (lf 121510666272924) (lf 3539313)) (node (lf 100615985504407) (lf 104465954168998) (lf 131957033582792) (lf 100615985504407)) (node (lf 14966595743) (lf 96716463925156082222497824) (lf 17248952545) (lf 14966595743)) (node (lf 56628540153895) (lf 15906513101) (lf 3277119) (lf 56628540153895))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 1585320401323032608) (lf 123155772080156)) (node (lf 10330428900450345598996) (lf 12953526441) (lf 132507057873069) (lf 10330428900450345598996)) (node (lf 53330676293657) (lf 5167980613) (lf 3178761) (lf 53330676293657)) (node (lf 1384489) (lf 123709085556881) (lf 3195211) (lf 1384489)))) (node (node (node (lf 1409392645) (lf 163830319906859) (lf 122060287959238) (lf 3277151)) (node (lf 1204243) (lf 106114751766673) (lf 195720318353476) (lf 1204243)) (node (lf 14698127515) (lf 1548445) (lf 13577312605488510795824) (lf 14698127515)) (node (lf 8265006124671624773776) (lf 57729259970569) (lf 3326235) (lf 8265006124671624773776))) (node (node (lf 40134926082057) (lf 90673421238059478307602444) (lf 794717) (lf 3408231)) (node (lf 10537345173) (lf 103366442385556) (lf 7047274569) (lf 10537345173)) (node (lf 8117414157133615890572) (lf 12953575599) (lf 9445818464106941382832) (lf 8117414157133615890572)) (node (lf 95119098552483) (lf 2703436) (lf 3309867) (lf 95119098552483))) (node (node (lf 24740957921293) (lf 7449600047) (lf 192420910907422) (lf 3219847)) (node (lf 118209782210711) (lf 104465886920854) (lf 15906726059) (lf 118209782210711)) (node (lf 12819095703) (lf 11806208975238511067168) (lf 141303352131776) (lf 12819095703)) (node (lf 100616656707747) (lf 14832738445) (lf 3408193) (lf 100616656707747))) (node (node (lf 11678236816) (lf 62125695672361) (lf 123710025212065) (lf 1409068)) (node (lf 119307280507029) (lf 864792845495894168) (lf 1957999) (lf 119307280507029)) (node (lf 106113677910173) (lf 565253) (lf 3195149) (lf 106113677910173)) (node (lf 31339370061833) (lf 132505178546321) (lf 3178833) (lf 31339370061833)))) (node (node (node (lf 4630683653) (lf 11745452195) (lf 122060220711062) (lf 3408225)) (node (lf 10403094675) (lf 132504104607913) (lf 1892455) (lf 10403094675)) (node (lf 981871590655615122) (lf 12684992669) (lf 132507192107217) (lf 981871590655615122)) (node (lf 1306066984232058915) (lf 114912455614661) (lf 3178785) (lf 1306066984232058915))) (node (node (lf 92918464454789) (lf 130303739125901) (lf 6510321693) (lf 3162479)) (node (lf 1237015) (lf 11437260579666835849238) (lf 7584161865) (lf 1237015)) (node (lf 6375612447) (lf 1564855) (lf 17248936127) (lf 6375612447)) (node (lf 95119098552453) (lf 15705260236) (lf 3440941) (lf 95119098552453))) (node (node (lf 95117487743109) (lf 16040468655) (lf 14967070935) (lf 3441021)) (node (lf 1253401) (lf 31339772715033) (lf 925805) (lf 1253401)) (node (lf 35736342749213) (lf 141300197744817) (lf 3227907) (lf 35736342749213)) (node (lf 127005875314855) (lf 62128917192777) (lf 3522881) (lf 127005875314855))) (node (node (lf 2214731785) (lf 35737416572945) (lf 123709890961617) (lf 1753174)) (node (lf 88520954912905) (lf 104466222497946) (lf 132507192090855) (lf 88520954912905)) (node (lf 123708011454623) (lf 56630687899719) (lf 3244303) (lf 123708011454623)) (node (lf 89464347826477860678582280) (lf 22817767444) (lf 3375445) (lf 89464347826477860678582280))))) (node (node (node (node (lf 141839281831940) (lf 6789194545579406164104) (lf 188022797295686) (lf 3539285)) (node (lf 10805715081) (lf 132503030849709) (lf 8302034753247350751392) (lf 10805715081)) (node (lf 7969822186296669536392) (lf 4362575917) (lf 16040943791) (lf 7969822186296669536392)) (node (lf 123705863938193) (lf 15436677319) (lf 3424531) (lf 123705863938193))) (node (node (lf 10000375941) (lf 59926672416805) (lf 123159866687688) (lf 3375461)) (node (lf 1946329107) (lf 8855301943827497320592) (lf 130857454854342) (lf 1946329107)) (node (lf 88521223397525) (lf 12953575607) (lf 132507057856721) (lf 88521223397525)) (node (lf 1351717) (lf 128107668906181) (lf 3522851) (lf 1351717))) (node (node (lf 110511187435657) (lf 8707709976289488437388) (lf 123709890977949) (lf 3441009)) (node (lf 87421443301523) (lf 105015777091735) (lf 132506789404841) (lf 87421443301523)) (node (lf 10805829787) (lf 1581121) (lf 17181687998) (lf 10805829787)) (node (lf 30239321546787) (lf 5167947789) (lf 3473719) (lf 30239321546787))) (node (node (lf 112711552835717) (lf 16040452263) (lf 53332690051153) (lf 1245208)) (node (lf 31337759285257) (lf 106115288719529) (lf 892973) (lf 31337759285257)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 3449251) (lf 35736342732817)) (node (lf 1035923583082487970) (lf 132505178579145) (lf 3408201) (lf 1035923583082487970)))) (node (node (node (lf 10872832132) (lf 8560118009301034123400) (lf 1540282755446259734) (lf 3490135)) (node (lf 14027071633) (lf 106114751766697) (lf 7315726405) (lf 14027071633)) (node (lf 155033153003538) (lf 12953559213) (lf 62129856946257) (lf 155033153003538)) (node (lf 123708011454617) (lf 57729796874311) (lf 3424537) (lf 123708011454617))) (node (node (lf 1122313) (lf 90673421184014633310388236) (lf 14832853147) (lf 3506533)) (node (lf 10268876947) (lf 1515669) (lf 130857387475110) (lf 10268876947)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 9445818464107210014896) (lf 8117288054694580748428)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 3424553) (lf 24741763391493))) (node (node (lf 900812294115631236) (lf 7449468971) (lf 1826911) (lf 3252619)) (node (lf 118208171548823) (lf 104465954168982) (lf 131957033582760) (lf 118208171548823)) (node (lf 10671579287) (lf 11806208975238779568176) (lf 17248952513) (lf 10671579287)) (node (lf 56628540137507) (lf 14832738501) (lf 3326271) (lf 56628540137507))) (node (node (lf 1302673) (lf 62126769446959) (lf 123710025212121) (lf 131951865233436)) (node (lf 10330428896601853558792) (lf 12953526425) (lf 132507057627309) (lf 10330428896601853558792)) (node (lf 53330676293649) (lf 598085) (lf 3227913) (lf 53330676293649)) (node (lf 26940786663433) (lf 132505178579089) (lf 3244363) (lf 26940786663433)))) (node (node (node (lf 2483134469) (lf 11745468587) (lf 999917878962077846) (lf 3318163)) (node (lf 1543675923) (lf 132504104607917) (lf 195720318353444) (lf 1543675923)) (node (lf 10671579283) (lf 12684992669) (lf 13577312604388730732592) (lf 10671579283)) (node (lf 8265006124671624741008) (lf 12101532530700077023300) (lf 3391773) (lf 8265006124671624741008))) (node (node (lf 9740205143287027277828) (lf 103915728511147) (lf 6510321693) (lf 3457383)) (node (lf 10268876933) (lf 1499191) (lf 7047274537) (lf 10268876933)) (node (lf 1302559) (lf 12953575583) (lf 9445818463007429755056) (lf 1302559)) (node (lf 11342749859) (lf 1794253) (lf 3326251) (lf 11342749859))) (node (node (lf 24740957888517) (lf 11879702699) (lf 15101321435) (lf 3375485)) (node (lf 963857191877664914) (lf 1515577) (lf 16040943787) (lf 963857191877664914)) (node (lf 14966579351) (lf 11806208974138999439392) (lf 3162371) (lf 14966579351)) (node (lf 127004935774371) (lf 8707854109071898083468) (lf 3440961) (lf 127004935774371))) (node (node (lf 1187857) (lf 35737416605713) (lf 141302345490649) (lf 1490998)) (node (lf 88520954929289) (lf 12819194011) (lf 62129856897071) (lf 88520954929289)) (node (lf 123705863954589) (lf 112713432342661) (lf 3326221) (lf 123705863954589)) (node (lf 89462576903014139050622984) (lf 132506252353681) (lf 3211601) (lf 89462576903014139050622984)))) (node (node (node (lf 4630814725) (lf 15771984035) (lf 123709622509769) (lf 3440993)) (node (lf 10403111059) (lf 132503030800529) (lf 1612349146718330950) (lf 10403111059)) (node (lf 1286173) (lf 1564735) (lf 132507192107185) (lf 1286173)) (node (lf 11208532131) (lf 128106595147973) (lf 3244321) (lf 11208532131))) (node (node (lf 110510650499205) (lf 6936768500368374268044) (lf 761933) (lf 3211631)) (node (lf 30238247673875) (lf 1396149973103861798) (lf 7584161833) (lf 30238247673875)) (node (lf 6375596059) (lf 1564847) (lf 17248805055) (lf 6375596059)) (node (lf 11342749829) (lf 5436448837) (lf 3522861) (lf 11342749829))) (node (node (lf 95118293082253) (lf 11745452199) (lf 14967070879) (lf 3473789)) (node (lf 18143619768341) (lf 35737953443865) (lf 7584194605) (lf 18143619768341)) (node (lf 35736342749209) (lf 7121298999747529801888) (lf 3252619) (lf 35736342749209)) (node (lf 127005338427555) (lf 62127843385361) (lf 3547567) (lf 127005338427555))) (node (node (lf 5435957257) (lf 62126769446953) (lf 141302345474265) (lf 1835104)) (node (lf 119309428007049) (lf 12617859226) (lf 16175194347) (lf 119309428007049)) (node (lf 88521223381137) (lf 179226167279687) (lf 3260687) (lf 88521223381137)) (node (lf 89464347826477860678565896) (lf 22817570836) (lf 3391829) (lf 89464347826477860678565896))))) (node (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 1540282755446259734) (lf 3359063)) (node (lf 11879456905) (lf 106114751783081) (lf 9445746397716005126304) (lf 11879456905)) (node (lf 7969822190145161576584) (lf 4362575901) (lf 16040911023) (lf 7969822190145161576584)) (node (lf 123708011454621) (lf 15436792007) (lf 3490067) (lf 123708011454621))) (node (node (lf 13221666949) (lf 59926672416781) (lf 123159866687640) (lf 3391845)) (node (lf 1946361877) (lf 8855301943827497287824) (lf 130857454854310) (lf 1946361877)) (node (lf 86322065875085) (lf 12953575599) (lf 132507057856689) (lf 86322065875085)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 3326247) (lf 24741763391523))) (node (node (lf 110512261177481) (lf 4228259887) (lf 123709890863261) (lf 3457393)) (node (lf 100615582834835) (lf 105015642742935) (lf 128108608430249) (lf 100615582834835)) (node (lf 10805829783) (lf 35738356228129) (lf 140753462083774) (lf 10805829783)) (node (lf 56627600613411) (lf 14027432133) (lf 3506487) (lf 56627600613411))) (node (node (lf 253969) (lf 1450033) (lf 12986944728738600452128) (lf 94568469331996)) (node (lf 84626873552489231146975240) (lf 106115288719513) (lf 7315497005) (lf 84626873552489231146975240)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 3514795) (lf 53330676293661)) (node (lf 1035927981531660455) (lf 114912724066449) (lf 3490121) (lf 1035927981531660455)))) (node (node (node (lf 872488965) (lf 8560118009301034107016) (lf 122610110881943) (lf 3162463)) (node (lf 14027202705) (lf 97318390276241) (lf 7046996005) (lf 14027202705)) (node (lf 10671595675) (lf 12953559197) (lf 62129856913489) (lf 10671595675)) (node (lf 123708011454609) (lf 44535120453641) (lf 3473689) (lf 123708011454609))) (node (node (lf 22541666164741) (lf 90673421238059478307651596) (lf 14967070875) (lf 3539301)) (node (lf 10537312403) (lf 12684927125) (lf 1908841) (lf 10537312403)) (node (lf 8117414157133615939732) (lf 106115691372703) (lf 8892402629997261095088) (lf 8117414157133615939732)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 3457321) (lf 3020234789))) (node (node (lf 1155085) (lf 4228243495) (lf 53332690001951) (lf 3449251)) (node (lf 118209782161559) (lf 101167352037526) (lf 131957033337000) (lf 118209782161559)) (node (lf 12819095707) (lf 11806208975238779568160) (lf 17248821441) (lf 12819095707)) (node (lf 56628540203047) (lf 15906480325) (lf 3350935) (lf 56628540203047))) (node (node (lf 1433745) (lf 35737416605737) (lf 123710025212113) (lf 1277980)) (node (lf 10330428900450345598984) (lf 12416524441) (lf 131957302051020) (lf 10330428900450345598984)) (node (lf 87046200935750735069642768) (lf 630853) (lf 3326217) (lf 87046200935750735069642768)) (node (lf 26940786647049) (lf 132506252353737) (lf 3260747) (lf 26940786647049)))) (node (node (node (lf 4630618117) (lf 11611234467) (lf 122060287959190) (lf 3342687)) (node (lf 1234000593027235859) (lf 132503030833297) (lf 195720049623076) (lf 1234000593027235859)) (node (lf 14698143899) (lf 12953559213) (lf 132507192107241) (lf 14698143899)) (node (lf 1335331) (lf 12101532526851584983048) (lf 3440925) (lf 1335331))) (node (node (lf 9740205152083120300036) (lf 97318390292621) (lf 6510321741) (lf 3506535)) (node (lf 10537312389) (lf 34638441930775) (lf 62129454243881) (lf 10537312389)) (node (lf 2214846487) (lf 12819292335) (lf 208914457788476) (lf 2214846487)) (node (lf 11611185315) (lf 1925325) (lf 3375405) (lf 11611185315))) (node (node (lf 9887797112474236461060) (lf 11879702695) (lf 15101321431) (lf 3391869)) (node (lf 963870386419859607) (lf 35737953558569) (lf 130857723322538) (lf 963870386419859607)) (node (lf 14966841503) (lf 106115691421873) (lf 3187075) (lf 14966841503)) (node (lf 100617059377319) (lf 1712209) (lf 3473729) (lf 100617059377319))) (node (node (lf 1140957193) (lf 62126769446957) (lf 123710025113761) (lf 1572928)) (node (lf 119307817394327) (lf 12752224426) (lf 201218144985134) (lf 119307817394327)) (node (lf 106113677910169) (lf 13691822212) (lf 3162383) (lf 106113677910169)) (node (lf 89464347826477860678582308) (lf 6241689621) (lf 3244369) (lf 89464347826477860678582308)))) (node (node (node (lf 10000343173) (lf 1053937981860438178) (lf 123709622509721) (lf 3490145)) (node (lf 84672462880915) (lf 132504104607889) (lf 1612349146718330918) (lf 84672462880915)) (node (lf 85837127663781805736280084) (lf 35738356211759) (lf 141303419363561) (lf 85837127663781805736280084)) (node (lf 11476967587) (lf 119311039013063) (lf 3326241) (lf 11476967587))) (node (node (lf 92919001325701) (lf 8707709976289488486564) (lf 6241755165) (lf 3285391)) (node (lf 30238650343447) (lf 1396149973103861782) (lf 7047028777) (lf 30238650343447)) (node (lf 4228112407) (lf 1564831) (lf 16040845503) (lf 4228112407)) (node (lf 11611185285) (lf 7315529805) (lf 3359031) (lf 11611185285))) (node (node (lf 112710479126669) (lf 12819226795) (lf 14967038111) (lf 3506557)) (node (lf 31337759301653) (lf 12953526455) (lf 7584194637) (lf 31337759301653)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 3285391) (lf 53330676293663)) (node (lf 127005875298467) (lf 62128917192721) (lf 3162439) (lf 127005875298467))) (node (node (lf 10805715085) (lf 62126769446929) (lf 123709890961569) (lf 1884262)) (node (lf 6789122479188201341064) (lf 12752076954) (lf 16175194343) (lf 6789122479188201341064)) (node (lf 106113677893785) (lf 179227241136199) (lf 3293455) (lf 106113677893785)) (node (lf 97318121824421) (lf 186923151294484) (lf 3424597) (lf 97318121824421))))) (node (node (node (node (lf 1335429) (lf 8560081976655523119240) (lf 188022797295638) (lf 3408215)) (node (lf 14026940553) (lf 132503030849705) (lf 9445746397715736690848) (lf 14026940553)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 1080995317913796782) (lf 7969822190145161560200)) (node (lf 106113677861009) (lf 1646665) (lf 3375385) (lf 106113677861009))) (node (node (lf 13221798021) (lf 90671650296583557193433100) (lf 123159866572952) (lf 3424613)) (node (lf 1677893637) (lf 1548473) (lf 1071984270166769830) (lf 1677893637)) (node (lf 121506572230805) (lf 12953575583) (lf 141303419117745) (lf 121506572230805)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 3375401) (lf 2751766563))) (node (node (lf 110512261243017) (lf 3154468903) (lf 123160135155916) (lf 3482023)) (node (lf 118207768879251) (lf 855785096552431766) (lf 132506789159081) (lf 118207768879251)) (node (lf 12819112095) (lf 35738356162593) (lf 15973728446) (lf 12819112095)) (node (lf 30239724216359) (lf 14832771277) (lf 3522871) (lf 30239724216359))) (node (node (lf 385041) (lf 35737416622125) (lf 1585320401457348640) (lf 117658213859356)) (node (lf 10330320810210796666888) (lf 101717107875993) (lf 7315497005) (lf 10330320810210796666888)) (node (lf 35736342700049) (lf 1613893) (lf 3547567) (lf 35736342700049)) (node (lf 1035927981531652258) (lf 132506252353741) (lf 3162443) (lf 1035927981531652258)))) (node (node (node (lf 2483101701) (lf 1400875) (lf 122609976533143) (lf 3211615)) (node (lf 7674638256168252833928) (lf 132503030833321) (lf 7315431461) (lf 7674638256168252833928)) (node (lf 10537361555) (lf 1548461) (lf 13577312605488510992432) (lf 10537361555)) (node (lf 8264866511433774596240) (lf 57729796874309) (lf 3522841) (lf 8264866511433774596240))) (node (node (lf 22541666230281) (lf 90673421238057828838834188) (lf 1810525) (lf 3359079)) (node (lf 86321931657349) (lf 1548453) (lf 7584161895) (lf 86321931657349)) (node (lf 8117414155484147122316) (lf 12953575607) (lf 9445818464107209818288) (lf 8117414155484147122316)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 3522857) (lf 2751766533))) (node (node (lf 24740152582149) (lf 7449468967) (lf 192420978090014) (lf 3187075)) (node (lf 118209782145171) (lf 855785096552431766) (lf 16040960235) (lf 118209782145171)) (node (lf 14966579355) (lf 11806208975238779502624) (lf 141303419248833) (lf 14966579355)) (node (lf 10847144912193109426215) (lf 15906611405) (lf 3375425) (lf 10847144912193109426215))) (node (node (lf 1433759) (lf 26941055115281) (lf 141302345490653) (lf 1376296)) (node (lf 10330428900450345582600) (lf 106115288604825) (lf 130307833036972) (lf 10330428900450345582600)) (node (lf 88521357631641) (lf 5167947781) (lf 3178765) (lf 88521357631641)) (node (lf 57728185999397) (lf 123709085524113) (lf 3342667) (lf 57728185999397)))) (node (node (node (lf 2483200005) (lf 15772000427) (lf 118761685827734) (lf 3375457)) (node (lf 10134659219) (lf 106114751733905) (lf 1603340847951675428) (lf 10134659219)) (node (lf 14698111123) (lf 12953559197) (lf 141303419363565) (lf 14698111123)) (node (lf 2617548835) (lf 12101532530700077006856) (lf 3522845) (lf 2617548835))) (node (node (lf 84122371432581) (lf 130303739125925) (lf 53332555702301) (lf 3539303)) (node (lf 702645114753925252) (lf 34638307581975) (lf 57731273269289) (lf 702645114753925252)) (node (lf 4228128799) (lf 12819292319) (lf 17248936159) (lf 4228128799)) (node (lf 11611218085) (lf 1925339) (lf 3391789) (lf 11611218085))) (node (node (lf 86321394720901) (lf 12819243183) (lf 15101321375) (lf 3416479)) (node (lf 963870386419851410) (lf 35737953558553) (lf 1941613) (lf 963870386419851410)) (node (lf 1318945) (lf 141300197744825) (lf 3195139) (lf 1318945)) (node (lf 127005338443943) (lf 62128917192781) (lf 3506497) (lf 127005338443943))) (node (node (lf 5435957261) (lf 62125695672337) (lf 141302345490593) (lf 1638472)) (node (lf 119309428007063) (lf 12752224410) (lf 201218077802542) (lf 119309428007063)) (node (lf 123705863954585) (lf 1630279) (lf 3211535) (lf 123705863954585)) (node (lf 89464347790445215167578120) (lf 22817767492) (lf 3342673) (lf 89464347790445215167578120)))) (node (node (node (lf 11074084997) (lf 1417261) (lf 119311441666201) (lf 3514795)) (node (lf 1220629) (lf 7084346957107568115856) (lf 1612345848116068390) (lf 1220629)) (node (lf 85837127663780156267462668) (lf 35738356211743) (lf 141303419363505) (lf 85837127663780156267462668)) (node (lf 11476983971) (lf 114912455614601) (lf 3359011) (lf 11476983971))) (node (node (lf 110511187370117) (lf 8707709976289488486540) (lf 761885) (lf 3375473)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 62129453998121) (lf 47832447000599)) (node (lf 6375596055) (lf 12819292335) (lf 17181819102) (lf 6375596055)) (node (lf 774711505958748292) (lf 5436448781) (lf 3408183) (lf 774711505958748292))) (node (node (lf 112711552868493) (lf 16040452267) (lf 1008928926708973726) (lf 3539325)) (node (lf 18143619768329) (lf 12416639145) (lf 7584194605) (lf 18143619768329)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 3326211) (lf 35736342732825)) (node (lf 127005875364007) (lf 12396644407632368042000) (lf 3342663) (lf 127005875364007))) (node (node (lf 11879456909) (lf 97318524526761) (lf 123709890896033) (lf 1966192)) (node (lf 7969714099905612644488) (lf 1548349) (lf 16175194287) (lf 7969714099905612644488)) (node (lf 123705863938201) (lf 127008023060679) (lf 3326223) (lf 123705863938201)) (node (lf 97318121824393) (lf 186923151294484) (lf 3473749) (lf 97318121824393))))))
set_option maxRecDepth 524288 in
private def p2188754 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12923c7c6250f1b0dc40d784948f1709e40b383528eef0b741b2877706bd1e263c485590bdb00b42f64789834a070c0fa478782ce157a3c2c2dd0f070cbc16446a78a1e144c12786a707bd1e060d384928eff00bc0b380ee8efb07d400781f88ef704841ff804d06ce00a23bcc1bd05611dde196870487a70d9c1e9477583ea070425247738aaa15ba3b8c3e10aaa17c23b7c6250bc51db60d684928e57025c06947298d0a0ffa366c6cd0a1d1a46052843307f11a061b584948cc30724259849e8ca313c4348426f81760252028c26f00a208c2327c0b5015a002a326c4db0e5515fe138851286fb15fc1be4647835a1ca2150c06b054119160d681fa8947140425146398296026c06b46338626016c11d461f84d61ae22efc3130bbd184e34083b88c1b0ce417e4237847208dc014460b8b9a0bda17cc33905e90a06185828105220c9c038810d05f1173608b800a866b0c4c19a40038b9a000a2e5c5cd0b9516ce2e685b28b4b17342d2459d8b9a16722c8c5cd0b2115ce2e685728adb17342b640698c2601a22f4c6510bd1155e32885568ae319442b845758c9e15d22f2c64f0c711776327860c8bb7193c2ee41998bb606622d7c5db0b5d16ee2ed85ba8b0319342c0457d8c9a15f22bcc61f0af1168e30f860a8b43187c2f2459f8c8e19122c2c6470c65160e3308582812b198404a41998b4606622c1c59f033116062d08198812b160404a457d8b0602522bcc585012901a62be80688aeb15d4034455f8af201a2001c55f00051b9e17386e68d2312cc348464b898e192a3a7c3390a8d1a7e12d869e8e2b097c3a74127824e1c5239fc0bf080d1ade1bf873e8af715ec03443b187621adc30745578aae000a3b5c03904051b4e04486d28ed3033c1654283852a0a0c0384767842a0bd2350c0430d411d9606882ca87a30f3c1e8823e8ec711542a34413819a104a3b0c047020d1d7e1898681842e0bd22ccc0690aea193c2cc463d8cc21a022bdc63d0af51d761e784468d430fc4350475b80b604a23acc4eb0a5d1d5e26084fd0a611d5608d84488ea70dfc2084751818e1052373c2cb0592032437346d582a201c2195c32d065601c2367c2970d9d0d0619f834100e1180630086d50a691d3e269821c8e9b06c410a823a8e9708540d04749821e04b2325c29b008a082a304c4fd098212922a9c64f0aa6000a2b5c0b90811158e325856a858f13f425140f988ce158c304404985c60b1a00ec083003a03e4024474785d20ac22f7c5ef07611d16076871d06a51c5e25987170e5a124a368c2cd059609843684743862e0ac23a0c6d709211cfe02383aa8e7b10c41fc468b8d161cca39dc0bd0176156a39cc1c105991cde1b584908e6b1ab428946b583a21ad2399c0bf05791b661bc849e8c530a4414080708b1f1b64314458b8c9a162a2b3c5670b1d15de2bb80688e63174c2e087188e5f0f84353c0690be2193c2ba468983b20b222d5c64d0b5517ae1a886890b5516b62f583b08b1b16b4323858c8bf71a9c2fd472d8c4a16a2395c36b0972125a394c4db09251c9e1b583fa8e4b0dac1ff4723819a0b2a079c0f304051c8626385328e3f074416445ed835607ea2aec3b10aba17b238ec6890b151c6e06682cc8e33072415d4717896607240fa46058cc2181238ac09908560462389c187052e0bbc1b145c980d20c842bd863d0b911c4604480708e1f13e4251470d819201c2385c28700e11c2627e870786fe128a382c29d051201c22f3c3f100e115562aa85e707611c0e1ee85128e030e1426283808dff0bdc216854684b3098c12c820a8bfb1a641a743378c9a17f219ac33500e2043419b82f6866b084c19a46fd84c2082a37dc37f083117a62f483b08df30c3c17b4335866a0bd237bc33b0deb0cf403846f388aa150a378c21505f51bbe0a186ed85ee0bec34dc1470d3509fe13f80708dd70ce4165432786620c9a35ec20b03360832317c6bd0c5d1ba619182ca8dcf075403846e5842a08f2371c28704151a6e12e80708caf1a6c09045938cae164a370c1b7051e083236fc34105951b76347849e8db70c6c17e46d98c8e196a193c32700e11b5e31486470bfd0b1e0ea82c68dab187c32e46d384ae1b460a38070858f0cac16345978ace165a367c28500e11b3632086258cae1892365c32905ed1b1e27182310d8e125a1e2c3ad07560f141ba45638ac6186a2dbc6570b6d1b2614581b705d2080a34dc69b0b251b1e2dc86278c9a189a362c2ed0cdd1b0e20f86788d830a6429846bf829e046235ec6610c7d1aee27986b980d20ec42bb86b78ca217a235ac2c9059a054406946b38d320d4a358c4670bae187630f861c8cab195432b86188d5f17441a946ad8d2e19022e3c5670b8d1aae219816508cd1aa616d83508b8319342e046a78cae1622352c069006a15d432785688bbf016c121457f8bbe158603485610afd1a8e21c84668d43016c047469f833e079a34ec29b0082082a2b2c5650c011a6e32b85d08d33174434bc6570ca91a561f984848d270ba41ae4691835a0724249849d0d1f188c346c6610c5d1a2e2e785bd8cc216f20dfc005001206fa344c64d0ba5156e00180690aae19442bb45598006156c2ac46878c8e18a22ecc5670bb11a1632b85fa8d07000c1d885590c9617aa340c5bd057905ce0c1817300e110de1eb843708d1) (q (ReplayFast.packedGroup 6 0x3ae04f80ea8de313f43ee46dd88361d4a354c4fd098214a2324c4c1058d18fe26087088bfb0d042a1854108ba17d627f80708bcb0e0c20845c789fa1292046c087011a082a2d3c4bb092516762f285f08b3717f429a44dd89ba14d20cbc197057d163613d834a8883137422085348afb067c0f04579818a0b322b4c1c90581158e0db87468aa7087c27744f986f21b7441342f184f20d3a140c2730d7108fe181843107b100ce1898215107e0a0417a833d047e19fc189821505e2191442482f50cde0c6c019867489d312ec33f423f850613ac11f42b9816204c2140c313042a20fc425883f042a0c4c0da823b050219d437883b909d219fc189883f042a0bec08688470cde0ae4178c313107e085417d810d108e1d9c10a8313036a06843f582f903c90ae61898767063600ce26c827b0976142442688490c8a0c4c3788215107e06d411d82410342213c04480850382214417a82fb05aa042401982b909f20ac409882f1079e0ee4267855301fe210c05c845508220b041bf85bf0cee189439b455388d611ec29f44f985aa027c0588663106217442df85a906a20b0406f81f8857319ec3ae8131013e02c433186a902db20c42e8403383820654217843b006604c404f82d504f612ec0588663006216340fc80bb0b521e3c3414033885e01cc0ca811b0382066c11d80890262027c218843b05aa136413d84bb0066188c31686270b7a16bc32181f90efa144c15c83de806710c421d82d509b209ec25d81af006613e40fc85a70b5616f432182c10a2604d41ef86830bee09bc2ce816c835f12ec0d78371107900ce2a986490a260f7c2fa82b90ac615642e28033017615e22a9c5d90b8e0d4415c83df0a2618fc321857d0aa615a401980df058115f6137857d006604d42b1859b02d90ae62fa85630ab200cc05d82b890a32134339484f8476068412a82a48b1b00c40fc858d01d5213610a81dd036a0682425c1b5048121261898215107e0a040da823a907f0c4c41f87668c8b074c32248478e9a09fe146827e908b136433f4843829a1b4c12b8071010a03fc08382c30c7121061c084aa907f016c37b483d89b2125a41dc67b0a9219fa378c31302221bc241cc0a107f114ae19482f4879314c41e4852a906f13ac27483b8906b0d941af8833853a0c9a418c68507f120be0da800a905b044417b482b89a20bd236ac36506be095c04286d4886b138421a85348b3316640b6464583621d2a2f5c4bd0c8913e62f581f889ab085c27484f909a920a6177804101f91eae05287aa872f12e41cb426f814209ba30fc27d0c3d1e2616c8788901f12c44074655860a195235ac0090d691e2e16d878a8eff0b6c3bf41b9851a06e2413c4b10e6d200e2a588028ddf01ac37747e389821f8a412c19f03c5208e25a827b03e91eae21f87aa9043084c17a47c186f20dac24f87c107f516861bc84b106d61254311862b0c0a16842b28409072a0fec05c802b013e040a40cc21705f51ea605f87a88c1701ac02080d702090976207840d074d045e08b8009000a0edc305825d05f51dae02280390706206400541b983721daa14bc297103f00e4106481d83a6129240dc4b1093d20660678418902f0c4c087812e8db312c436c4815859a0544164481386721502408c5a30c55203e218880f0e6d195621c81650ca9203e2c785348cab11a432a8534901b1804306480b83aa0cfc1644809840a007c105462f8c5e143a3fac1d90599180604d87f488cf029421f860107f103760b4843108ce185c30c86050d0a101c06e83f8861b0f341ba4171861a05c41ad425d84ba0872403c6170c0a101a402c32306b9200e19887d8900313643ffc4af09251ff618c82b08ff712bc24e47f9808e08323fbc04504191fd60a580d28fe7077416647f1887e0fe23f7c205010a08223f6c1430e211fae12e826103411fa60e082028fcf0bbc14b8285065601c4167c0c9059d1f960838145020505c60c081708fc713e438347e189f212923efc3770805176e2ed85f082e305c403845e78eae1f6c2f347dd88aa152429f47db89fa14fc0aa85408dbf032436f47d989fe15023ebc68507ed1f561c486a48fa715743e8c61108a1156e342873c838f071c0e1855a8f9f05a43e6c43108cd0b9626c82e48edf02840538556872712443b783928f97144c39a8649086a17640b547c982ae0d6a0b5c34b06a6057418e816b0d711f1e13c816b06a51f160a980d68f87113435c47c18b0a17fa3dfc14505951cd639a85348f7b150c20682ca8043008401382088f77058435147b9874e1ede1b384908f6b0c0c1a547b387960dd22bac5750ade01523d8c107012e035a3d7c4db0a1d1aa60b486a88d6709b435947ad8dae0fda3d5c15f07f217ec07446b585be1ad23d4c16101d11e9e2d186348f4b06ec0d9800a82bb0c7c0ae834c8e17096c38547a3821e0bda3ccc7330f321cfa385c19f04391b3614d870a85cb1b3424841df85ca0cac16482cb03be1c323acc1ad04e2136c38b46b3835a1c5a1f5c29507d61d6207cc0f90e7d0f663598534872f0f6401884d906d612443b783968f43140c2a0479f85260c541b2479d89c61db23cdc36b097a12422c8c5910bdd1e662d185c48d7702d400543dd8a26143c1ee83d70d751e5e17882b0827f04d409f84668f2b13ec29f479383820b223c8c4c103ba) (ReplayFast.packedGroup 6 0xd427a83910712126c11081cf046d02de32e861d0efa1f3204ac8b30636036433d82f705ea17240ce8133027a027c09380990c9e001c10c821b016e01c4088812502460ee41f4808f005603942c486850d2e14d426b83d307f900564598245043e0c6c218843b0b9204f40ce82f7013e0bd4107810901d2161c2c485b70d0a138c04f809507f6199c00a801b045d199e34181950c9d067645982f50b62067443b82b08b6322cc2d882f48bbf224c336400f80d209b4122827304ea0c7c33386690ca6197c32c86050ace0cdc00780bf07f210241fb80ed014e1f52007c5df001d19a6140861589ce14d22efc65d0c3a1f342b0861508a116560ca87150a8d0dbe00785611161003e2b087f50636165417a8659066e197c00785df014e0dba2efc6530636165417b810904de0bd42bb821f0bbe155a007c20f0aee16ec2b3800f014e1dbc2ba81a9045d199e18f806908760a0203ac561087617ba007c20f043e03a40778075045e003c39d85df832a16c638a883b0a81165618886670cd622543344069863601a4338843f014a1be4084811d0b2a0cdc1fc42b7887e164c452811c82db05b41a94069863601a416d81ed807219ba034c31b00d20934122824906a6173c2e885d30bae162c30e80390cde066634b8685034e10c4234802d0fae20e429a83bd091e08da034c31b033201a40a081a703d7156c30c87cc80d30c6c01c866f033207ac2e48199063600e433781eb00d216c41e086530cbe17642b380e901de00b415b873b06a607b410885828783177c35c403990ea00e20f5c77f0e3a1e2a0ccc6650636027c05080a7007219bc0cc813d0282069c3e686210bb20d4c3e686190d2e10c429a86210ace185c3eb82f501da083c0f681eb078208de2c18682834f22bc33d41999176172445d831b013e00e433782370cbe15dc3b780a70142071c03485b1034e08440cc4237846e177e21d84e10a6908de45d86b88073199442888670ce219b414687a3055200cc41682f50016177c10b8039046e0f341dc48bb863601cc428489b8d2e14d43eb83c10ab92146332867110a219b244ac5490de5137621d84dc904b0114047481785be2252376c0ad102e1bb444d41bd80c206f441248b785da131c45b48b9898e14c245bc0470dc1199e1888666839b0b8439141cb85760af40e681cb0e7522d60e8800a91670c44336466586220c3c33248b18a6a1fd627385ee81a30b7c0f487f503b2130c06780d1110a1fba44ec89d0c6522be338866d10ea21ba399c5bd0e6509e613c88a8804f009c00548ad88860ee243fc89b105d21f61708671061e21fc43e468985be1a223fac2df0fe922ae16f82ca9147106c1c148979086228a1b7c36f07fd0a0613382808d6f131435b486f8626225a03ac07510dd1d6e189875a90af054442b44f9896213e244dc313113521f6170887c90470b54411449d8966127235bc41f0d6d20d62a5883490330c4c40c4847808a211a372c30f0dc920a60c388288ac70c542b1457d84b615f2068c0d100e122a60b18352914f057c05280e884fb059c13e835087eb0fd40744897806620b417a87a30426085c00581730772018444b48678cda0c44338887510cd229608488818df219c2322c1b705da0c3c3228880914704c4030800a8e731c9c2fc856b86f218142b5873891430dac44fc4b9092121ee0ad887a913b0bcc094478782b61e1a44dc10f103204b244cc3df0a211bb602d86ec9033110c2228818912f11140984895898e1b343fb81d504091fde26386cd0fee01c2449c7a311091da638f876891230c0c338488f86862182446c041020d206e13a87ae8e731a3439c881a8fe71fcc33e488b835a08a221ec43d06da0fda444c30102c609cc1a742f182c60bc2443c43b0bd11f0625887c08f4f0de420487a7094122163d2866e8edb12cc3b64883861e19c2440c855056120be0de882e90fb21f415880b305920bd40cf800a90ff19c40de81b5001621f606282ca90f7059c2bb4193821e064c04e47298e52162243cc2db0cc5193e327866c90ef19cc16f866e90eb19c4438866c805b029c0164873902a1b3410148718066193a437c00d0ae91ff613685ea805b00b407740b181621ff2411c1c9104521b61b9802890d7130c33e4869866e0fda433c1b705612196058866c829b0bd40a682fa90c70594182834c829b053408c477981661de240cc10f10320ee224ec1c909391b960da86e490c319bc42fc67510bb0b5433944b7896e19da423c4c707e20eb23f9c2e1019a211c3f9885490b712cc3ce4847819a1b46081810101061b42049c093081106c60d8827f04051eb61d481bb061905be0b78846892b1eb424a48258506090a2ccc2f505920b4612d882480f301e42cc41e385a2078a3adc10f0eb601c2168c2d1033e0bd20f1c2d105ea096c0f1485986d61f5a42bc06b028e03f4025c01f0095215605580b30015214e087809c90a30bd417b8213021a01c23f3c1d90fcd0f261e483b8909f002c0ee82c8909b061c0ba8070906f20dc338484b88b214fa065c101020e032c020807090930c74135834a908f05ec0384843815e02a400546a1852a05ec350476580e20d043b2483f86821b9a41ec04300e11da63b4800a8f1f1404255477d828217223a9c4f110251cde19c82d0832704b4097814500fa064a384c41b090d))) (q (ReplayFast.packedGroup 6 0x19ec0528003023a1744431410b80e20d042828540817b048420c40bb82be000c339843f069a173c2e885bd0b261a5c15e810d09ba02f405d8591021504864518414801b003433c80ef817e1eaa006c43f0cfe02940af80030de61bc437b867d00e60fe42fc86030b7a159c2cb80ef024200340e541f9808a0ea20cbc54907da1154384407b868201ea0b6c19702d907ce25a864683db043c40c86ec839f0ce416441bd84ea1a2c1a5419f90e221ba0cec34d0696056c0934197800605a4345834c82db000c0b48431069a173c2e885d70b7a226c30e82bd0c221f3c05e8450825705cc34a8443014213ec1dc412789ba187a092c013050104762ad867a821b057c052811c81bf134c12f850681b712ec0d681f4816b10cc08e40ad8d1e1242050c173088a1a5203dc5490a86150422b85f480ef01c406c80b90c021cac3d5866d02e6111402e812a80eb19f416f8069059619e42128385017210241fb837906ce0e9433b406985be1da43b281bb103d019618c811b0cde014c0db82df015a0ac2029c66f110a1ad416f864f056100d63378035009f033c45540358cde221416f82b1016a1da2016c42d0d7d000e001802d005f0c14336402d805a000c181830505fe0c6c017803500770bd410b876705ee04343d1882d03da1aec0058673105e0ee40308335009e19fc1cb8677007621b2027c4eb037900d606c831b00060bfc159802f0f460c0c1828343007221c44178796805f2244001402d8636000c1818305034d00563a786ff0d7d004e21d861480070c6c001815f002605a40d3401380060d141a3816902ce056c0af8013006a22cc00a84e30b920924126802d0a6a10ec2f480650c1e16d42dc844f0c0a16ac19b840701b6037c1fd81f9091a07ca016c65f0b76222a00ac5c90492094418d867b005a137c00a84dd0bd217bc2f9857300d216dc320850f097e01da00ac65b0b3e197c2dd822d024a143c28884bf077e0f7c03485730bed004e10f8003068e05a40b3815b02be0c6c06c8035009e137c00a85c90026137412482510bde15542ae85730be21844034844f0b6a16dc302864108061444287838b00ed004e124825109be194c32f86590cb618142dd83370b3e08b411485110a1e004c1df80550ade15c42ee85f3005e01dc1fd838b089e036c202401581b20c6c10f804f09be22cc2e482f50492014c26e85e90aaa17cc2b780690b7216dc19b8641005e0fec05080a7002a1a0a034c22d0452004c02a40538492094426f865f0cb2196c2dd86270b3e08b4114851100260efc02a85710be6228403b40358636000c1a38345063a014c05f815f11660bdc17a8109041e138c0b3815b006a01d429a40358ca6197c2de85bb04521e1c0cb803480a7057c0b4816702b61e1c43d856100d2137c10f88b305ee0bd4084820f00a600560ca8715002901a610f88b305ee0bd42d88109041e06543fa8053806a221c29a40358ca6197c13785bb0ab208b4009822880070c6c034800305a60b6c072800f014a049c0f58141059602e421f80a50ab61864234858901ce01ec30381eb02da0fe423386030fea165c204856d02420e34029803482db119c27387d2824f0c6c034800305b6039400782d3087e029410f831b01b2049c20083f908ce180c26f8597023a042417e866f10761ad409ec7150a81049e21f80a50236087c18d812709be14d432f8597023a042417e80150cde1c7c38a41278dd60b2400a812705fa052c04d8119085a20ec2a1412789a61c2a007c2d311660bd400782c9033e193a072c2d70ce501de0338251113100be03382510a22143c1c783de801f177c1584003800610fc052816d00d2000c21f800f0cd204f43d5400f887e029432f859702420894233400380d2003c1a985cf0ba218142db81270006137c11f802f00ee22cc032c31b05ea083c11682290bde004c0324077863e1cfc1d8844e805f0d4c2e885b7063622cc17a820f045a08a4009802f0bde01962b985cb00ca0152017c3530ba216dc18d88b30baa167c18e831f05ea083c1168229002615d403b851109e2005633d87630cf1000e034800f0006138c11f400381ca000c034800f024e0d4c2e885d30b1616dc017866d06220052093c43b09ce0f6200ac31b05ea083c2f780150b96019603380650641005600a85ee805f0d4c2e78605063a0c7c39f80bf089e1d14308802f0af5039600783530ba2175c30e80e50636049633d802d9076006e3798678802b15cc016805509c608b2001c069001e0d4c2e885d70c3a1a142e78605043e0c6c459801b002a10c411f855b0f9a20e43fa80a70896000c2ca82f4802b100418d80d9002a0c7c39f844f0c1e18442f4843b1135006e00783530ba2175c30e8069043e0c6c06c801b009e039621887cd113605043e8404f8cf6005441d86f28037003c1a985d10bae187418f801b08621f3444d87d080370c7c18e88b300d2003c1a985d10d0a16dc2e7821f06360bdc17a8109041e09bc2d8819501ca0f641b784e70d06029c02783fd0036089a072c31b11660bd410f85b104320bdc03a8073016f01c404ac10d0cd9005645982f705ea18040ce864f033e1cdc339400f801e01a4136824504e609d4132821f002a025405b85350cd2139c111813d02821f3c0f586170c42186405080a70d1a159c3eb80ed0fea17a42b685a50c76) (q (ReplayFast.packedGroup 6 0x37617b823305f9036e088812881ab1bdc0708543029e0bda041c1250105026604c82f681a3163c42d40cf89be0c1c29a40bd85ea037c2a040a787e214c2050c325104102361a5834d02b2187a041c0a50f5101ee1d983b709dd01de06180ab01f901d636b872680d309c406d404583a206c201dc4bd04da06b427185eb00731cb424b403185ba0b22007c13d0c1900361b687c28007003400182db01ca0c1419c800e803713f426184a48007003417f80030686036418283030cda19c44388031003600e43cb882f021e1e8c04e833d01a900e633c86730cda19c4438803301b206dc01c833d0dee035402d828d0c660bcc097809d025210bc005808300520d9c1fb87330bf1006e1a1800d05fe0c14181866d0ce200c433988710006036420080450cde1e5c0d1882f0036043c3d181ed10a6064c17d86f70cf602e4217857d00e605a401d867f108a09ec25d83510ba201963128492807719dc28486090cfa07242b484b30b7e170c2e286250b0a1874249849f08d213841bd85db07c100c615983390076069a00dc03110e2003417f834301b220bc0f68853032619ec05c842f02d2006a022c00d060a19b4181867110e20bfc00180d9036e00e419c833b0dee19cc02d828d0c66090c10b82f3025204bc0b98083085e1d741e7845909da011426382070c7e1a7a022c677084e01dc1b5841509fa130c05c84a503820b043eb85be806b116420a401b90b21624076400d801a039419c800d00360b6c072884508ce003a00dc00d01ca0b6c00180d90a12006c33d8169086200d433c804500ea19b4032867109c614d432f86590cba176419b861d069e0fdc3e7846904ce09cc1b6836b089a1cba022c00d006a19e400d867b01ca0ce42a1844b01b900d6006801b0cf60b6c07282d30cde202c3b280d1053619f402280750cda0ce43378069006a131c18c86770ce2138c4074045801a039419c804480ef109c2f24045801a039416982db0cde202c3b2801b0cf610c445585430f7a103c22588470f9e19dc42c86188037039416982db0cde202c2a4807b00d60fcc00d80450cfa0764046404588020b4c24c8385008a19dc1bc84b106d61ce42b580e30bc20e52022c29b00d61fdc02281cb098e1eb200dc66f00f60a6c2a4880b003619e422a86f1017a1e5405080b9019e0b1433688850c96057c052843f040619dc015836b0e52039a00dc5490035014e30287de801b01dc075846100ee19fc422811d08ce014c00683390d1219bc25d8493035a069a006c66d001a19e40018673116606f405f8671032e21c40cf86f70696060c02d826510fe2272029c077108a0034233866d0cfe047406c867d014e0ce418888af0f46216c02940a7823a209c33b87ff034612bc248800d0cf2119c33680030686036433988b3037a02fc338812110e221bc37b81570f2e0fbc146805b104901de03b800d0006036433d810d02d210c40b6866d069a07ac2e785d10ba6175c22586850d2e156c3eb858b0c3a1d3c19c831105f220e429a80a706da13f43d1820f0d06138c33e8053038a066203bc54901de19cc03b84fd102501de07786730a9201dc19c854280ef0034077867300f601ac0368453025613ec29e83b900ee0b2c15382df03c504ae07786730a92204a093c67d09fa182442040ef801a19e400180ef0cda049c2258798824f15243ca853f0a8613fc05086f681c301c437b87d8801b038400680eb8006211433d816908620d3434c8534801b115407088450cfe0474006867d0dba228433b400d81c219fc08e884508aa118400688270cee106c208841506ee02e4257811d09220dc41b687ff0346209c090815b02ce03ac2e785d10baa1a3434b859f024e1a9c24f40eb8f5619b4001834b0b1a09d413581270cde1a94338865f05be0c642b380eb05610486001834d0ba2174c34b858b07ea14d208ec0030c5a189c2ec865903390386070800d000619ec0868169086219b40f5834d0896173c2e886850d2e04743eb83390e9e0c4441c8535014e0db424782f509fa00d4341820f0cfa07142c140e1801a152422a87950fba13fc2fe80a10cda10fc378867d09e21bcc070841b082210541bb80b905860b14453864b0b0e19bc34684b30935038605283830cee10641b580b902420ffa050c173014222b434a400d82da19ec22a800d080204ac24c86dd108a19cc33f867700060dac25c821b0ba2178c1a6884904fa056c1be83c1072a1964070833707f5086e31288a08257003422a8003108a19cc33f812b0836105405c8197069a0d2c0ad81270c7a194a0cbc63d0b9d04ae33e83830cee106441380b90c7a188a006c1970de204ac2a48509001a19ca0cbc67b02db05b4339412b8a921f7437984ff0256065c0b9866c825713fc22a8549070610640a88071025619b210cc4d907b107ae358834c824b162434280bb814a1fc203ac67b086602ec10c82db0cde02940af80030686154408e81eb0ba2181c2c4861908960d3c23483d506721d3c344851d04ca19ec052815f03d610cc16d866f05a6202c06c82cb00ea01a405c83370cf2039c32c844d00560494370867084330294001815f069a174410c867f0d2e02ec21f853509be0ce415b40bb814a057c00180e5069a174410c80bb0cfd08662a4811c811b13f426186cd011a14c20e5c3f10e4104862fd88a6821b) (ReplayFast.packedGroup 6 0xb9c0598106824306243378045001e19dc01e850905ce02cc07e80b9019a211416f400f807a033420082e70242069c0078405107e06242278057804a041a007c83f001a19d40668121007a19c413a82e709b612bc167830f01660b3c01e8007000a142400682e701fa00a402b807f04060b14213800e861f0d9c012849101fa188c3158627017218142b28643080e0fdc2318512859f12bc0068675007a001c33882750a1201f442a8029084e0d9c3a982e4808b19bc1878045059d0c3e1c1866e808b0b9c1be8044859f002c173830f0ef1011600481d10089056e162826100e220f40ad429785c21b42142c2e10dbd09a60a1809c83bf16843e081a30fd106e6023840508bd061e22586aa819b033433c415b83120412066c2e7019a1baa022c83f102a06e4022800a801b07a40068269110903c642680fc81930de42048811009312c4340400d85ce0324024800d01fa03c40e88854801b03c4024800d05ce01040ff832481eb011c2028104819303c40ea800d019103c6006804902b60b9c24286cf06aa0b3a064c0c9058a1c4c0384049850a0122006c00d01e207440ea8855109a0b9c0c3870d020103c617383110406010419586e6801b0b9c1ac8047001a0c44101400d86b21b0c0ef8405008e03d417381c103aa074424380b9018a0324078800b0fee01c414b867f00e60e8c014805700b219b4338843301de194c32c86050d1a0cdc20387fb07ee13cc006448783a20b9c42a80fc86b30b9c243832b06b2010410181d1058a2154414448787160b9c3918422856f10a421241df85ce076415b8487040601040ef448784d21e92242c2e7040601240208324890706240bb807089031bdc2a1447f83120fbc21040a9862602a43d186f706760cf40bd875a8363074c0d8447d87da106223dc4050ec111e61f68528850b0a14426447785c607643c142bb866a044c03842118422092415d434d8f0212443c6836d0d05065e0cb834c88eb138c29a4473871e1e7a1b7c3d50a161ee218ec4c707da0eba0ebc1d70dc506a60d4868284d302ac062836e82bb05743e3855f04d20c741a5444585ba0c243bb8805088a1c12238c3c3068111be1a08233084911b63b8846888d70ba41ae835f0dde1b3a224c3cb0891119e16a87310b191186121823d00fa1a6a1d9c3b3076e13b20c6c179031a01c222fc3ed0759115e1f9842088ab14cc29c852c84ff1b3429840dd84fe0cf42a3814f01b9114e0c6829d06c10ec61d8841888a3063419542a180de0a82227c3ef074d111e1e0853e811b0c14046416d89b205b200ac339002901261778048888b051c3df418785de061a1a2c41f0689056e171815a88471184211418f88c2063a0c8c4610321110e2308446884f11842a8442588c2117a210c4870cf51076241867a8837121433d4419891219ea0c4c1890cf506360c6867a82ef05dc33d417982f219ea20bc4430cf51056240867a882311f433d418b831619ea207c41d0cf51016210867a87ff11fc33d43fd88f219ea1f9c3f30cf50fee23a867a87df0fbc33d43ed87da19ea1fac4710cf50fa6236867a87cf11dc33d43d388ae19ea1e1c4530cf50f0622a867a877f11bc33d43b187ce19ea1d2c4450cf50e5e2a4867a82ff05fc33d439588d619ea1c8c4730cf50e3e2a7867a871b11ec33d438b8a9a19ea0c2c1850cf506c611281b087130f8c153422f85d61de2079c65f0b5e08ba075c29305d6152c0754049909a07540798048824b17fc3438124870b0a2c18a869287070b9c1bfc0c50dd50df6020883e86f7131c3fc401b83a6006a1b8c0df0a8d061e0c3888c81d703ac41a4251900608cc382825086df0b84414832b05950d460d58540869b0b542c64347835a19320bac1750e090d16112810c868306ac29f4335864e0bda192c32b06c50c461778359059e1b3a090c2e703b2048217cc1d700e10b7e1bc84091022209a0a2c35f04aa051438842d780120854019814c83f3131c1f881f8833312e426c819881bf126406f40bd893202f2090c1210cf9006e00d867c85a3171c33e410b821619f2163c70f0cf90b0e322867c8583207433e42bd8932166215bc7e70cf90a9e354867c851b213c33e42818f1e19f213ec6490cf909ce35b867c84df1264168426b89aa19f212fc6fb0cf9097624c876a84a3179c33e424d8e0e19f2122c2c70cf908fe3f1867c846f1f8433e42338fb619f20efc1df0cf908c63c8867c845f1dd433e422d894619f2113c7570cf9076e0ed867c83af075c33e41d383a619f20eec1dd0cf908961bf867c8447141433e42218a0219f20ecc1d90cf9086e262867c840f130433e41ed89321a7a0f2c49903c9079e24c850683c712640f341cb895619f20e2c4a70cf906f6252867c836312a433e41ab89fa19f20d3c4990709069624c84ca833f1264264419d89320e0a0ccc36b0862064e3a083f683070c2436541738a96150a0b6c62b0b4d03d642680f5009105a626f857e82cf09c42f6401f803e023a03ac0750c99057e1b8855882b70d941af832d0d9d003e007802d0a8504f618482f4825f16bc2ec834b03ea07ec09b824d00f104ae312879c824b136444f4121808e1314104411d834a06ac341410d818e105a077c439019d03b61b280eb86ba061c19340e388821ae430f88a881c3139411883c3092d034e0a9825d01a5)))) (q (q (ReplayFast.packedGroup 6 0x19d4126812108e208cc1a8834102ca042c18d844b10ba07aa090c67903561424256883b03a2112c09d853b08b61aac03886170c0a100c17e837704b60712009c1ab0a120e1c1b382270cea057400981211076059421f83f70fae0cdc30c86590d5611a429a844b077a08c2090c675087e11c41d183408027089c33a83670356046c1c38449077208fc1168399002604841a885310da61062009c43f0356142441d816507ee1f5c19b86190cb21aac234826b0026112c118c3830ee10576113867506ce21540d5850907c60f341b9800b071214b441d826502ba223c0628296814713a40518195844e19d2051c4e9035608c442e8307095a0b440ed80a309ae138c24582c504ca0a0c0ae839702bf10141be415d887e05943eb86ae814706ac118885d087e19cc0ca85350cbe19642ec833708460994027815d10d2028c0af4423836200541a5430785fe0c14183867501d613a2076c2eb01d9103616e838f0eee11440644409861220aa1f8c4bd0ced0b3e175830906bd05fe167817f0649005618d8014872719e433b83790725032e241840f01950e4e258836b07250fae20b83a507710f4608380fd081a1f121dfc06d07a20efc37b87a087a3140c0e843c5872e10821d1c44b0fae1864355404f87da013a1cdc17f0cd90c7e36a810081c718e417d408d8ba61964424844101c60c7c0464185830a19b2053c4c7014d0e161818474870701cc0e8437f80920d1400540b3816600f4083401785c20a140e680170e350c9601988430e920c921b1c26106c505d621a85ac81db0c240ba883301d905d61af817501d90df61e981d486e3010c23f83ad0782069a0ecc1d9041504861db8120804b00943d940a381460fe21acc1650872195c4314357858a01fc120421984f608620fcc1f90ce1008e0118670837306e433840dd81ba19c2054c0a90ce10a862308670843f087c15043558ef219c2117c22f0ce10b5e16b867081d703ac338434d870a19c2196c75f0ce109ae135867081430284338407b843e01ea0dfc21f037d0cae45b8670864b225c3384323905e19c2058c0b10ce10c663508670806700cc33843158ac619c2189c7670ce1045e10f81168623087c385430f8c2619c2186c6290ce10c2e1e8867085cf1d343384283850619c2171c6c90ce1016e02d867080b301643384239847219c211ac2350ce10a5614a8670842f085c338406180c219c210ac2150ce10a2e1458670853f087c14f42a3843e0a8a10ec21f04390906120867080c7018c338405f80be19c211ec23d0ce1090e1218670836b06d4338428f851e19c20dbc1b70ce10a461488670859f0c6433842cd86461e0c374830901990b16372867085870b0c3384213842619c20cfc203040a011c0cf423b847619c204bc105012e041a15cc3150ce10a4e239867084ef09c43d7425d87d619c212bc73110c509461f88043075d07561f681d4844f152c12841f98e96002a011c6e5061620bc121823d0046002c10982b100c601641ab83b900e2045437c4023905e1b9412180230015077e0e484ad038212ec168867e830712ec0c141d98d7a078a09cc4df02d21ab429a4135827204d420341d5890610820e8c6f70a8d06ee1498670824b0dac09283f683730c4c0b7805b057106c621c81b080af0eb41e283ab0116015a079c27b0976136419d81b9035a1d64181822301e614d20dcc67104260bd417f8665036305941ec40ad875a0ebc1bb822506ce02b433041a989760cec2a084f10446060e317849c82f313fc29882570a81028618580a082e710c4342862510720d32090c4fb02421e520b8c39b0999056e13b87028297003c3394145880a062c083413b885a053c21241218a82055421240c9871e0d7c064835c819b05141ae40c982f21c12027c397044d012610d81b0802f10140ad4015872e0d42007c66f019a075402482e301920cbc0908017001e013c09d8537061205c400a818282770cbc171830906b9003e024866f05c61ba4007860103050486024866f05c603340ea86e900e2052c0c1401780920cbc0b98049002e19bc19780c905c603340ea812103a2003c331837103521004027876904ba221409d82ff0a5504ee218867f05c604ec4228534827710c432f865d0b2e18740dc809f0c9e05843dd80b5086e04ec3e941b98cb20cdc32f85970e8619b405281610ef506a6024866f05c6003c40686ea82430e2c0c68362819b1e1402440c9801e198c02080170cde1b3c17182990dd20cb40a9814b06e21832024c00f008b01043314017801e198c00b8041800619d200bc4770cdd003e337800f0cfe005c0ec886b0241005e337800f0cfe005c33b84c7024207540668401034e0b9c36f88170d9a01c444281bb07e207e4062830d08aa0b2a00bc66f008a003c024867f019a100433882e7070e0de406481c103aa1b6431886350c4a168c36f86cd00e2010421181df002e13e2064c66f05ce15e4007867f107e01044428872809319fc0668401034e0b9c0498677009220fc1668041017221cc0d180c882430b9c34e883e8127131c0dc40498382033433883790db218c431a86850c4a168c27c8727002f01242728093002e06a2007c66f05ce003c1bf8884801f19bc00782e706fe22d40e7400f8cde20fc337800f03b20b9c0e7400f8cde03342008045001e048421182cf007a) (q (ReplayFast.packedGroup 6 0x6c2035c4bb02d1018e25d827680c310140ea405f8536029a02bc2ed0165014e16e82cc809f0c24235404990d6075a01cc0e50ce900de16e8031019a0b2a019c66f110a1d1a017c67707e20dac01c81f4805b0e3c22940218cf20124112821b10aa011c17686c304e61f9402b837f05f20082014c26d025617443da401b80360024441802d0cfe20dc014883b01aa0f0c14a818907e60f1420d80fb0856023c11c82fa8053006c016867f106e00a444184d700120bac33a86c505a6028c339802f0a2e1bfc18d833b0dee095c336887500b605bc06d402f80fe035401784f1093a18c43128697104e14d433b830500a500be035806d0dfe212c29f831b056e095c0dc866c805b00243628029096601fc17588830036135c33a82ed05a6028c339850904f60ecc0d2818309e200b40cc842701e619dc05e853f06360cf437b842504ae20f420f80ad0cda0f9422181b8805b220c00486c5005212cc01782eb003614241d982d710aa19d426b80a30ce609ec0c184f105da069403f82d3005a00cc44082f50a8e084c11c83d307ce027441e81250ced00ce33a84b309ae0c6c37b846701420c14005866d00c200dc04085bf0e3100b628480bd0dee049433b840507de0dc2014c01b006600b40178028805b19fc41d8471106d00a6019800905d601fc441801b09ae19d417686c505a6028c339850904f612ec1d982d710aa00a43368305011a14d410c86270cbe196c0b181590f0206bc2ec859f06962124287831b0aee13c444085470aae02440164029815205fc00583eb00c2133c19683bf0dee078401b8281037a05c4014403380120bac441801b09ae19d436282d3014619cc02f80a1060a19b443a803300160184031867f0766109c13d81a902de013c1924063835620dc37f8111067605bc094405f8cea01fc26b85350cbe19642ec862700c619fc02f879b0ced018e13d84bb0f960f5c0b5405f835620dc37f831b0dee218c029c3190cd9006e44180090552006a009c4b300260fc2017c2a90011006e00482eb05da1b14029801b0426017c1218063052a021433f84bb108a022401740638dee018c440402f90aa01fc132821300120bac33a82ed05a6028c04085d1005e220404e829500c5027603f80810c8219fc28784f1013a1502017c31b05e60d2c094802e80ff10c403f409d8cfe109c03f80810c82143c278854707220f0431c80fe8103189434b8535092202841b38029001501fe217843f02fe19b2031c2a500e203540a7851f0a8d017e051800905da0bac00d857d042e084c02988550d8a19cc03f888100be01c408981150016018c1dc405f80b2017c2e6830e80ff006c11a82170cea0b4c18d86f705420bcc02c805b0102017c005866d0772027405080b901ee031c03f8127032e19fa03fc25708ce20ec1e1842080370bd4120801b0479014e10a8313058a090400dc07f0ded00264418009003219fc0518673003602ac15881a3036e2004337862d0b5e208c029867480370d54051800900320c8c005821505ae0c4c0d083b707661fac0f382c501ba0792004c00910aa006c17f82b10646014c050c675060a0572029c2b100a60c8a00dc00900360ae4117800b00a7028415d884d05220ca41ad401b8012215400d82c30cdd006e00c86750cfe028c339885f04f612ec44182b103460c8c04880a90cda10fc04682190b56189c0ac816303ea06bc0e34009803206d40038009110608540fc81db05ae0bec08a83b306ae01c200cc141003206d4058866d00a610fc04f830501d619bc195828f003619dc4418215058a0b9c17d84d7009a0424413811f0b2e18b2075c019036a02c433683050686014c04f8009014607a442f8883042a053417d82f5022a0c6c3f581a10506079411d8131009a0d62029c019036a042a00cc855024200640218053072e0abc06a405390aa042a01ac3c109010066090885511060ac400c83230cf21b0c0638101021a040c01a809d028620f41d0839f106e0a0c27f852c8033028c33980eb02420cac43086750cde0e1c42a85090562068c1918091086202a4336830502f205d421a85ef0bd216cc2e585f300a6170419b83f707f200642ac81c3042216020bcc1650cbe196432e85d9066e187413c843d08d90576054866c828319d4075c2b901d5048633b8855024219bc1f881410cda02c405483228283220c158843f06d6068c24a413184d606ac1cb80d508e209741dc412190aa06dc085c8830561028e19c887c808710140214073826219b2033c36f0e69010e0218189020d014e30d85d302ca1aac234844d07c2019c3e382f105aa0c82027c3cf0885004e274827d0026101420f843f014613a40d58307070e12b40f4839d00a6152c33a80730242013a039c54b0cea10fc0d58509095a01cc085852d09ae14d432a8659066e0fdc1dd8770821701cc2a5867504ca0a542718165087e14d41ec865f0cba0b540f785d90b7618741a782290d56050412485c880a706ac29882a704ca135c029829d0a8219d418d81650b35014e119817900e1004e05184e9060e12b40f4801300a608941a283ab007e002a029c4e9035612b40f483070146004c128810b009f074433c81ab0a12112c027883b0a96109433a806f050a1aac0f0861700a60712027c195068611bc02783ed07a60a0c0bc829e821710fc0d584ad044e) (ReplayFast.packedGroup 6 0x12b43db402f808e10143d880f4803714241cd886508f619dc02c8011085e006645982b1015e02243d24009801219d200bc18908ad004e00d86628013006c014400590d60912001c66f0cea000c3318005005e217c14280430cfe20ec00980090782103c00b8413033a1fca004c43f05a6002442f80110cee10141f680190786013427d84ff03560ee4241883d034e0ec41e583a6809b204c42f40438cea001401782d30012136c25d830104da06b421f812b0272190440d83850cbe19642dd862700a208a4070834703e6092c1ef859d09ed00be33a800500860e5c33f802f0035010e33a8005003609b4017867f0026006c0d6843f025616a40fa81fb038200ac0088677080a010c0e48078808706ac10380fb046e03741e68552805f138c13681ad087e0c1425d8219019e04ac0b181590cbe19642d486410b76189c0fa80e1068e1a9a00cc06109fe00ba008c4e306d6064a003c06f02bd00163378675000a21e403486750606001413682d307362194430828500220e5c0038019080a11f200cc1ad07e219dc1b586c7009a22cc0394007872e0e6c05480ad077213ec2a0853f000e0e541f48071020e021400c401190ca19d433f84bb0256190403583d50b520e6c181826d035a010c217843b002219dc202810708321074015853b0f2607da008c36b00ea0f6c36380110ee60152021c67f073604941c286770cb2101401f80430c4e0404038885b018a0cfc1464069800a00ee33a801b10f100be19f8544800b001402240298006198a00ac665007201ec0384005803619d4337801501b200a41cb826d035a0c0c1cd840507da106405480ad000a0ee427d80dd10b612cc034862c802b036400d86750cde00a413681ad0606138c33b802f07e20dac0e0803b092e188c31686050bb216ec1148247002a01e633982e1039d00561cb867501b21c5c00a81ab069201e409a84470cf101a62ec812f06a500a613681ad0606138c33f84bb025600a42e885a90c820d4c03481fb0a1e04dc127807881630cec3ec408d830a0e2c194808f06bd016e194808f05e9007e02d80730162023404484430616007c10a800a8097021402540c98316101418f81448033006420c40c1830a00b41b08289014d02de1e985428157023c01c807b061a01c40508360814f02dc19a4037865e00da03dc33d00f500e619d803880f7199404a82f6807b0c9c01e40598cfe12e433b401f80b20f3c1e3801f048500f60d5854b0a8100e610982f4803b022417b4019800a108429e852e800f0cfc2a04005800a0f3c1cb8019106e0ee426784d1003a204c00386770a7e0fd41ca83c10cea10bc3aa836b008a22cc43287d701c616a408080ff0d8a00ac3fe400787da0e5c1e780190772133c4098673003a19d441b800509ae14fc1e980cd0cde1acc1f682070a6214fc2a081bd04aa0e5406d829f000e02141ba80fa803b00641e783b90652102200cc4290216133c1e783b90a2e006421483290a85006600c804505c21464267851709e200141e7842f0d8a0ee400d86750ce609b421484ff0356120c03081c9084219dc25b840f0cf21e9c1bc80c1094218dc31885af0fae07d41b4811c8033133c1e78553003213fc0868044800b001416985150a3601ec1e784cf003a081413180c90aa60b4c00d810d007100762a981b6800b007400283cf0aa6006a00ec005019201ec16983cf00720e3c14c803d031a0ffc298801d0aa609841a6403d8aa60a4a002c0c900f60b4c1e783b7000a00e41c782990eaa00960c2808f06c900161e783b701ee0b4c03d83b70192009408780050a42148c0538421079e135c33b83c1007a19e408080b905bd00161cb800507d214fa01ec75510c9001603d8111000a134429886cd007a029e1ca853e807b0b4c21081530202041405581ff04020684005402585a6131c01e80390226009201ec4c707da0e3c3604025880a011c23d80250639001608a8521000a0edc064807b05a60f3c0818039007a046c08f8395081e1d542a280a701fa054406b411f80ae00e208dc0f70071040e08a85250a420edc1e781030eaa0612081c2d302060d9208cc10701fa103c06b4115800e043c064807b05a604541c782990a6220241ff836303c504561db80c900f60b4c1e78039007a045420883fd072a0e3429885450eaa1b34053815101f900e601c8662822b0e5c02b811182ee0442089c177082a04461ff827e821f0e5c03d886b0a7e15041f4815504fd04360c6829282170e5c29f4103879e0edc3aa808e8193032403d40f78eaa0e6a064c1e9001d01ee08183cf072e0324430801b00f60ee4267881281930e5c08182d30216062c04780c906ca0a2407b870482170f3c3aa807b0035040e08186630cde0b6c16c86750ce6103403d82b882070f3c3aa86630cde0b6c16c86750ce6023c20640fb87da081c1d7401d898e154c18a801d05c503de0aa806110ca215c15840f38356152c075c3290a81039620f81a681bb081c23c40db86760ce40f0403f807e029c08340d58552090a066c6cd1171031e08d818e817b046c0c840b382360462058c1290cd902be096866c815b0e9433640a9882e19b202dc05b0cd9029e057866c8147048c33640a1830219b204ec17b0cd902460be866c811f0c5c336405d80ba19b2046c1110cd90226087866c810314341b7407f860a))) (q (q (ReplayFast.packedGroup 6 0x12ec003812b0c8200940cc8677011e14240f482eb0122219415881bf0016005c197800e802f0d6c2a3821f02760adc057400f86660cc441e80d701f9002e112841f039600fc0cd800a801b19fc00080f3000d0026001800f0cfe002400d8009001e19fc337800301de196419b8007001a0ba400081990cee0084023832906120bdc200863902761cf42a3809f044603c2004c00f000e000400180090cc619bc33f814b011e10c40cc86770652086c17480170582151c327844b0e8e09340de867903fa1f2407c40178cde19fc0cc86770652086c1118221011e0ba409e801d0622029c3d287ee8013001c33780090005003e003866f05d200042a581ab10d60a64298803d0116021c1b282af0419000600780070006005c00c81e9035a12cc33188450cfe216c01482710c5a189c2dd85af0c86056c28983d7065204f42f785ad041e09bc2b9822b00aa00040b3878905a60b24339402981a203ba00cc67f0032006e33180ef0cb20cdc34840198cde0ba4047832905ee025404486cf0066028c1ad4017800e152c27180170652111433986510a81005e003854b0cde0ca4027400f8006001c00780170cfe066433b400f803212bc26d800705d6003c001866f035a09c440086270cb2190c07780630122023c43283dd09e20ac40998329027a06fc1ad82bd0a8e094c41e83d08033001c33f80178a9603b2007c00f0cfe136c001800700120bbc00680ef0cb2189c3ff81a3065204f418480df03da0bdc0cf85470d9e117409d400f800e011c177800d0532131c01a80070a960a64177835d055e0dea004c08f0031001e33a802d0012000c003867709c6006c32c843906d621a2003c0450012003c13a800309b61424016830102ca109c00d865f0cba176430e834f0636001a007c0030012005c271802d0036197430e8659066e197c2cb85d90ca6181421c867f098e011c1c3830102ca0104017800f035600843558655005210f4225854706360d3c44482670e5d003e33f84c7008e003c293803906ce0fda007c1e9001e19fc263804705da0dec10581d9006a1e940f6806d00de0bf405e809b01f900be004802d0006005c0f484e30036197c2cb80470cfe131c2ec8041001e0bb401b802f05621e9405881d90d9a1bbc03b403783560d44024805f0de900be004802d0006059400b81e909c6006c32f8597008e19fc26385d90082003c1768037050e1b34017803b0fca07b420f82fd0c721fb407e403783d2003c33f84c7008e0bb401a8036808307a400782ed0602059404f8855016a06cc35e8109041209940e981ed0db60d3a01dc151028e03f201cc3af01ca0ea2017c017098e011c176802f0412030c3d240378866131c02381e9001e0bb41bd81d9055a1e94036806f09fe02f40668545012e03f41ea844b0d8602e44038464806b1bf40ec402f802e0bb402384c70416082436682ad0f4a09a403b402d808a000c0048017116600660f486c510ca0ac43d281b3022e022417b82fb067a0cec10e8071076a02742218018805304fc2268406803710e41828534802f010400d800f002e006c33a803b0cc6000c21883850cb6167c27186590c4e1db401281ad060609b432f85bb0452083c19c874f05fa073409d402589e206ac031867e803719d444780178cea19bc0018431002609b40d684e3070a0c0c03f865f0bb216ec3da82290636083c45982f4800f061c2a14003802e001c001838b009d005e194800280230ae401b40078022000c1c5866f002e001c00d80530ce5006e27181ad014a10fc1c582d906120ca400d802d006a19e405d80bf106217fc2df8687057e077c249401b8cfe150c25d844b0782019433c86070e7d001e00182b907160ca401c818d000d005e001838b0cc6062c19482ce8023000c1c58011011e005a008c01100060e2c159866f0036198c012867f011e0e2c19480c0804b0b643ac808f030a0e2c194808d0a86016c075836107a60f0c1298221077201c4056805d055601ca00dc08f030a219417582b1004a03241af81bf10ae012c08c4017806e19ca008c00307160012003c361016e0c32002c3290155000e33a80290012001420783c10006100433a82ed000e19dc0108047002e004421f830309c609d425780cf0e6a194c32f86590cb61a342ec86270b3e124440d836d09e202042a383770636127c1a7888902b21a9a00bc39b10ca11ea003c40f0782001c008c67f1076005c01a40078782103c1b5875104ea12e4003804d05c9001e18d82750f4a0c0c2078011087e033c32f86590bb20cdc1a7872502ae027c00340118f4a103c1cd8865000f015c06587eb0015001600181e9001e000c00d867f10760bb4002843f002219dc1f68007012603340d381aa80230e1c0088043070212b425883d3078606ac16386cd0791001633c84e30736219423d8677070200140178043085e106c1ea83930681010e00884b1068100be1ca8018800b040405c82df0009006e33a830309c6000c13a82ed0cf219cc00d843f070a0494329865f0cb219dc302868d0bb2189c0238043005e055c241834f0636014425682590a8d01461c2865b0b3e206c026c4f10a8d00be02384050a12138c23d8097005e215430587a500de0a8c101820d0382074c256870100ce1fea021c047080a112c1e9802f02ae0fec1ec834f056a102c1bb83ad074e) (ReplayFast.packedGroup 3 0x6ec06c82b90006020c33c832906ba0d8400688370026031c03e80d4802705242a1400d88b2150a002c0010cfe001c2a580048013001c00082b90cde0ba414583150012152c0098329027a220404c800d042e008c37783b30165004e433866e801f0004009400d86b60a2c337400b8522028400f400986520d32000c009001a136c0d68003000203bc32c86270b4d0006003808f001a000c0048271097606b40f4800108620664095816d0cee16a4320856502d200941ea83d70016198c41c800f0ce60cbc16e803103ba0b2c0e0864f03ee0ac401581bf004e034c2a3400f825616a43c485ac8017003400180090002)) (q (ReplayFast.packedGroup 2 0xb2c05c84bb09b2027c0b985890c32190407380e90f9a07c4225804d0a1d0036001800f00160014004800705b2058425d84d90a1202940cc808302e619dc33c85890c3203a435180b908960ca409e854701be097a005c0070002000c15c887500160052002c0050012003c00380010cfe152c008867305b2) (ReplayFast.packedGroup 1 0x12003c00380010572000c002800b02c2003433982dd00220ac40d1816d0aca02ea008c32f05ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2188754 : (runProg 6 (evenMask 217) (s2188754,get4 s2188754 0) p2188754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h59 h60 h61 h64 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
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
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u93 := (R (R (R Z4062 u29 29) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have good : Claims4 f s2188754 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1008,Z2170,Z3713⟩,⟨(R u71 Z364 71),Z1210,Z2477,(R u71 Z364 71)⟩,⟨Z595,Z1514,(R u127 Z2843 127),Z595⟩,⟨Z798,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3401,Z798⟩⟩,⟨⟨(R u65 Z65 65),Z1080,Z2267,Z3764⟩,⟨(R u42 Z444 42),Z1231,(R Z2619 u59 59),(R u42 Z444 42)⟩,⟨Z678,(R (R Z1579 u29 29) u63 63),Z2896,Z678⟩,⟨(R (R Z859 u89 89) u113 113),Z1854,Z3481,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z184,Z1127,(R u62 Z2349 62),Z3827⟩,⟨Z509,(R Z1366 u59 59),Z2679,Z509⟩,⟨(R u7 Z725 7),(R u127 Z1598 127),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u7 Z725 7)⟩,⟨Z917,(R u37 Z1911 37),Z3575,Z917⟩⟩,⟨⟨Z290,(R u71 Z1172 71),Z2435,Z3881⟩,⟨Z557,(R u90 Z1423 90),(R u62 (R u50 Z2770 50) 62),Z557⟩,⟨Z771,Z1656,Z3328,Z771⟩,⟨(R Z964 u67 67),(R Z2034 u39 39),Z3652,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1020,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3719⟩,⟨(R u71 Z368 71),Z1217,Z2487,(R u71 Z368 71)⟩,⟨Z599,(R u93 (R u90 Z1527 90) 93),Z2859,Z599⟩,⟨Z802,Z1822,Z3433,Z802⟩⟩,⟨⟨Z87,Z1098,(R u101 Z2304 101),Z3780⟩,⟨Z467,(R u122 (R u90 Z1329 90) 122),(R (R Z2644 u113 113) u123 123),Z467⟩,⟨Z699,(R u127 (R u93 Z1583 93) 127),Z2906,Z699⟩,⟨(R u50 Z871 50),Z1867,Z3509,(R u50 Z871 50)⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1143 7),(R (R Z2380 u106 106) u126 126),Z3832⟩,⟨Z525,(R (R Z1389 u89 89) u123 123),(R (R Z2694 u114 114) u124 124),Z525⟩,⟨(R u71 Z740 71),Z1627,(R u127 Z3298 127),(R u71 Z740 71)⟩,⟨Z926,(R u101 Z1934 101),Z3610,Z926⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,(R (R Z2461 u44 44) u64 64),Z3973⟩,⟨(R Z569 u44 44),(R u90 Z1431 90),Z2783,(R Z569 u44 44)⟩,⟨Z777,(R u42 Z1723 42),Z3351,Z777⟩,⟨Z970,Z2052,Z3663,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1047 u5 5) u29 29) u53 53),(R (R Z2217 u105 105) u123 123),Z3754⟩,⟨Z387,Z1222,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z387⟩,⟨(R u93 Z635 93),(R u93 (R u90 Z1532 90) 93),(R Z2883 u64 64),(R u93 Z635 93)⟩,⟨Z808,Z1834,Z3449,Z808⟩⟩,⟨⟨Z161,Z1102,(R u62 (R u42 Z2341 42) 62),Z3786⟩,⟨(R u90 Z478 90),(R u90 (R Z1335 u89 89) 90),(R u50 Z2650 50),(R u90 Z478 90)⟩,⟨Z704,(R u127 Z1588 127),Z2910,Z704⟩,⟨Z891,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3524,Z891⟩⟩,⟨⟨Z261,(R u7 Z1149 7),(R (R (R Z2408 u39 39) u45 45) u63 63),Z3868⟩,⟨Z538,(R (R Z1393 u89 89) u123 123),(R u101 Z2736 101),Z538⟩,⟨(R u71 Z748 71),(R Z1631 u64 64),(R (R Z3316 u124 124) u126 126),(R u71 Z748 71)⟩,⟨Z945,(R u101 Z1940 101),Z3615,Z945⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1195,Z2465,(R (R Z4014 u60 60) u124 124)⟩,⟨Z576,(R Z1445 u124 124),Z2806,Z576⟩,⟨Z787,(R u50 (R u42 Z1732 42) 50),Z3373,Z787⟩,⟨Z987,Z2056,Z3689,Z987⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1060 93),(R (R Z2222 u105 105) u123 123),Z3759⟩,⟨(R u65 Z418 65),Z1226,Z2594,(R u65 Z418 65)⟩,⟨(R Z647 u69 69),(R u90 Z1543 90),Z2888,(R Z647 u69 69)⟩,⟨(R (R Z833 u25 25) u49 49),Z1845,Z3469,(R (R Z833 u25 25) u49 49)⟩⟩,⟨⟨Z179,Z1112,(R u62 Z2345 62),Z3818⟩,⟨Z493,(R Z1362 u25 25),(R u50 Z2659 50),Z493⟩,⟨(R u7 Z714 7),(R u127 (R u93 Z1592 93) 127),(R u127 Z3246 127),(R u7 Z714 7)⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3530,Z902⟩⟩,⟨⟨Z285,(R u71 Z1165 71),(R u127 Z2420 127),Z3876⟩,⟨Z546,Z1402,(R u62 (R u50 Z2764 50) 62),Z546⟩,⟨Z761,Z1641,Z3321,Z761⟩,⟨Z952,Z2028,Z3619,Z952⟩⟩,⟨⟨(R u7 Z339 7),Z1199,Z2472,(R (R Z4144 u60 60) u124 124)⟩,⟨Z583,(R (R u93 Z1497 93) u125 125),Z2833,Z583⟩,⟨Z794,Z1773,Z3385,Z794⟩,⟨Z995,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3707,Z995⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1017,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3715⟩,⟨(R u71 Z365 71),Z1212,Z2483,(R u71 Z365 71)⟩,⟨Z596,(R u62 Z1515 62),(R u127 Z2847 127),Z596⟩,⟨Z799,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3405,Z799⟩⟩,⟨⟨(R u65 Z66 65),Z1089,(R (R Z2270 u106 106) u124 124),Z3775⟩,⟨(R u42 Z447 42),Z1232,(R (R Z2641 u113 113) u123 123),(R u42 Z447 42)⟩,⟨Z679,(R u93 Z1580 93),Z2897,Z679⟩,⟨Z864,Z1858,Z3486,Z864⟩⟩,⟨⟨Z185,Z1128,Z2359,Z3828⟩,⟨Z520,Z1373,Z2680,Z520⟩,⟨(R u71 Z733 71),Z1606,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u71 Z733 71)⟩,⟨Z919,(R u37 Z1912 37),Z3577,Z919⟩⟩,⟨⟨Z292,(R u71 Z1174 71),Z2437,(R (R Z3957 u60 60) u124 124)⟩,⟨Z560,Z1425,(R u62 (R u50 Z2771 50) 62),Z560⟩,⟨Z772,Z1657,Z3333,Z772⟩,⟨(R Z966 u67 67),Z2049,Z3653,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1021,(R (R Z2196 u41 41) u59 59),Z3722⟩,⟨(R u71 Z369 71),Z1219,(R u50 Z2553 50),(R u71 Z369 71)⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R u93 Z1528 93),Z2862,(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨Z803,Z1824,Z3434,Z803⟩⟩,⟨⟨Z141,Z1099,(R u101 Z2311 101),Z3782⟩,⟨(R u90 Z469 90),(R u122 (R u90 Z1330 90) 122),(R (R Z2646 u113 113) u123 123),(R u90 Z469 90)⟩,⟨Z700,Z1584,Z2907,Z700⟩,⟨Z876,Z1868,Z3510,Z876⟩⟩,⟨⟨(R Z190 u67 67),(R u7 Z1145 7),Z2382,Z3854⟩,⟨Z526,(R (R Z1390 u89 89) u123 123),(R (R Z2695 u114 114) u124 124),Z526⟩,⟨(R u71 Z742 71),(R Z1628 u64 64),(R u127 Z3299 127),(R u71 Z742 71)⟩,⟨Z932,(R u101 Z1936 101),Z3612,Z932⟩⟩,⟨⟨(R u71 Z320 71),Z1191,Z2462,Z3976⟩,⟨(R Z570 u44 44),(R u90 Z1432 90),Z2795,(R Z570 u44 44)⟩,⟨Z778,(R u50 (R u42 Z1726 42) 50),Z3353,Z778⟩,⟨Z976,Z2053,Z3665,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1051 93),(R Z2218 u105 105),Z3756⟩,⟨(R u1 Z389 1),Z1223,(R (R u50 (R Z2563 u49 49) 50) u58 58),(R u1 Z389 1)⟩,⟨(R u93 Z637 93),(R u93 Z1534 93),(R Z2885 u64 64),(R u93 Z637 93)⟩,⟨Z809,(R Z1839 u44 44),Z3452,Z809⟩⟩,⟨⟨(R Z163 u3 3),Z1104,(R u42 Z2342 42),Z3789⟩,⟨(R u90 Z480 90),Z1341,(R u50 Z2651 50),(R u90 Z480 90)⟩,⟨Z705,(R u127 Z1589 127),Z2911,Z705⟩,⟨(R u90 Z892 90),(R u101 Z1891 101),Z3525,(R u90 Z892 90)⟩⟩,⟨⟨Z264,(R u71 Z1158 71),(R u127 Z2411 127),Z3873⟩,⟨(R Z541 u67 67),Z1394,(R u101 Z2742 101),(R Z541 u67 67)⟩,⟨(R u71 Z749 71),(R Z1632 u64 64),Z3317,(R u71 Z749 71)⟩,⟨Z947,Z1957,Z3616,Z947⟩⟩,⟨⟨Z334,Z1196,Z2467,(R (R Z4047 u60 60) u124 124)⟩,⟨Z577,(R u93 Z1487 93),Z2813,Z577⟩,⟨Z788,Z1751,Z3380,Z788⟩,⟨Z991,Z2057,Z3690,Z991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1067 93),Z2254,Z3760⟩,⟨(R u65 Z424 65),Z1227,(R (R Z2615 u49 49) u59 59),(R u65 Z424 65)⟩,⟨Z652,Z1553,Z2889,Z652⟩,⟨(R u65 Z840 65),Z1847,Z3471,(R u65 Z840 65)⟩⟩,⟨⟨Z180,Z1123,(R u62 (R u42 Z2346 42) 62),Z3820⟩,⟨Z496,(R (R Z1363 u25 25) u59 59),(R u50 Z2660 50),Z496⟩,⟨(R u7 Z720 7),(R u127 (R u93 Z1594 93) 127),(R u127 Z3247 127),(R u7 Z720 7)⟩,⟨(R u90 Z904 90),(R u37 Z1906 37),Z3534,(R u90 Z904 90)⟩⟩,⟨⟨Z287,(R u71 Z1167 71),(R u127 Z2424 127),Z3877⟩,⟨Z547,Z1411,(R u50 Z2766 50),Z547⟩,⟨Z764,Z1653,Z3322,Z764⟩,⟨Z956,Z2030,Z3620,Z956⟩⟩,⟨⟨(R u7 Z341 7),Z1200,Z2473,(R (R Z4150 u60 60) u124 124)⟩,⟨Z592,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R u127 Z2834 127),Z592⟩,⟨Z795,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3386,Z795⟩,⟨Z996,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3708,Z996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1018,(R (R Z2192 u41 41) u44 44),Z3716⟩,⟨(R u71 Z366 71),Z1213,Z2485,(R u71 Z366 71)⟩,⟨Z597,(R u62 Z1516 62),(R u127 Z2850 127),Z597⟩,⟨Z800,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3408,Z800⟩⟩,⟨⟨(R u65 Z70 65),Z1092,(R (R Z2272 u106 106) u124 124),Z3776⟩,⟨(R u42 Z453 42),Z1233,(R (R Z2642 u113 113) u123 123),(R u42 Z453 42)⟩,⟨Z683,(R u93 Z1581 93),Z2898,Z683⟩,⟨Z865,Z1865,Z3506,Z865⟩⟩,⟨⟨Z186,(R u7 Z1137 7),Z2370,Z3829⟩,⟨Z522,Z1384,Z2683,Z522⟩,⟨(R u71 Z736 71),Z1612,(R u127 (R Z3262 u123 123) 127),(R u71 Z736 71)⟩,⟨Z921,(R u101 Z1932 101),Z3578,Z921⟩⟩,⟨⟨(R u7 Z304 7),Z1182,(R Z2457 u44 44),Z3961⟩,⟨Z567,Z1426,(R u50 Z2772 50),Z567⟩,⟨Z774,Z1658,Z3337,Z774⟩,⟨(R Z968 u67 67),Z2050,Z3658,(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1022,Z2203,Z3750⟩,⟨(R u71 Z370 71),Z1220,(R u50 Z2557 50),(R u71 Z370 71)⟩,⟨(R u93 Z628 93),(R u93 Z1529 93),Z2865,(R u93 Z628 93)⟩,⟨Z804,Z1825,Z3436,Z804⟩⟩,⟨⟨Z155,Z1100,(R u101 Z2317 101),Z3783⟩,⟨(R u90 Z472 90),(R u90 Z1331 90),Z2647,(R u90 Z472 90)⟩,⟨Z701,Z1585,Z2908,Z701⟩,⟨(R u50 Z877 50),Z1869,Z3512,(R u50 Z877 50)⟩⟩,⟨⟨Z247,(R u7 Z1146 7),Z2389,Z3861⟩,⟨Z529,(R (R Z1391 u89 89) u123 123),(R (R Z2699 u114 114) u124 124),Z529⟩,⟨(R u71 Z745 71),(R Z1629 u64 64),(R u127 Z3300 127),(R u71 Z745 71)⟩,⟨Z935,(R u101 Z1937 101),Z3613,Z935⟩⟩,⟨⟨(R u71 Z321 71),Z1193,Z2463,(R (R Z3977 u60 60) u124 124)⟩,⟨(R Z571 u44 44),(R u90 Z1434 90),(R (R Z2800 u114 114) u126 126),(R Z571 u44 44)⟩,⟨Z780,(R u50 (R u42 Z1729 42) 50),Z3359,Z780⟩,⟨Z982,Z2054,Z3666,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1054 93),(R (R Z2219 u105 105) u123 123),Z3757⟩,⟨(R (R Z410 u25 25) u41 41),Z1224,(R (R u50 (R Z2565 u49 49) 50) u58 58),(R (R Z410 u25 25) u41 41)⟩,⟨(R u93 Z641 93),(R u90 Z1537 90),Z2886,(R u93 Z641 93)⟩,⟨Z811,(R Z1842 u44 44),Z3454,Z811⟩⟩,⟨⟨(R Z164 u3 3),Z1105,(R u62 Z2343 62),Z3791⟩,⟨(R u90 Z483 90),Z1347,Z2654,(R u90 Z483 90)⟩,⟨(R u7 Z710 7),(R u93 Z1590 93),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u7 Z710 7)⟩,⟨(R u90 Z895 90),(R u101 Z1892 101),Z3527,(R u90 Z895 90)⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1161 71),(R u127 Z2414 127),Z3874⟩,⟨(R Z544 u67 67),Z1399,(R (R Z2748 u113 113) u125 125),(R Z544 u67 67)⟩,⟨(R u71 Z751 71),Z1634,Z3318,(R u71 Z751 71)⟩,⟨Z948,Z2011,Z3617,Z948⟩⟩,⟨⟨(R u7 Z335 7),Z1197,Z2470,(R (R Z4076 u60 60) u124 124)⟩,⟨Z579,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R (R Z2830 u39 39) u53 53) u63 63),Z579⟩,⟨Z790,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3382,Z790⟩,⟨Z992,(R u42 Z2135 42),Z3691,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2256,Z3762⟩,⟨(R (R Z436 u89 89) u105 105),Z1228,(R (R Z2616 u49 49) u59 59),(R (R Z436 u89 89) u105 105)⟩,⟨Z675,Z1558,Z2890,Z675⟩,⟨(R u65 Z843 65),Z1849,Z3475,(R u65 Z843 65)⟩⟩,⟨⟨Z181,Z1124,(R u42 Z2347 42),Z3823⟩,⟨Z499,(R (R Z1364 u25 25) u59 59),(R u50 Z2663 50),Z499⟩,⟨(R u7 Z722 7),(R u127 (R u93 Z1595 93) 127),(R u127 Z3257 127),(R u7 Z722 7)⟩,⟨(R u90 Z907 90),(R u37 Z1908 37),Z3572,(R u90 Z907 90)⟩⟩,⟨⟨Z288,(R u71 Z1169 71),(R u127 Z2427 127),Z3878⟩,⟨Z549,(R u90 Z1421 90),(R u62 Z2767 62),Z549⟩,⟨Z768,Z1654,Z3324,Z768⟩,⟨Z958,Z2031,Z3642,Z958⟩⟩,⟨⟨(R u71 Z362 71),Z1202,Z2474,(R (R Z4159 u60 60) u124 124)⟩,⟨Z593,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R u127 Z2837 127),Z593⟩,⟨Z796,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3388,Z796⟩,⟨Z997,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3710,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1019,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3718⟩,⟨(R u71 Z367 71),Z1215,Z2486,(R u71 Z367 71)⟩,⟨Z598,(R u62 Z1520 62),(R Z2855 u103 103),Z598⟩,⟨Z801,Z1818,Z3432,Z801⟩⟩,⟨⟨(R u65 Z71 65),Z1097,(R (R Z2275 u106 106) u124 124),Z3778⟩,⟨(R u42 Z455 42),(R u122 (R u90 Z1327 90) 122),(R Z2643 u113 113),(R u42 Z455 42)⟩,⟨Z685,(R u93 Z1582 93),Z2905,Z685⟩,⟨(R u50 Z868 50),Z1866,Z3508,(R u50 Z868 50)⟩⟩,⟨⟨Z187,(R u7 Z1141 7),(R (R Z2376 u106 106) u126 126),Z3830⟩,⟨Z523,(R Z1388 u89 89),Z2692,Z523⟩,⟨(R u71 Z739 71),Z1614,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u71 Z739 71)⟩,⟨Z922,(R u101 Z1933 101),Z3579,Z922⟩⟩,⟨⟨(R u7 Z305 7),Z1184,(R (R Z2458 u44 44) u64 64),Z3972⟩,⟨(R Z568 u44 44),Z1428,(R u62 Z2773 62),(R Z568 u44 44)⟩,⟨Z775,Z1712,Z3339,Z775⟩,⟨(R Z969 u67 67),Z2051,Z3661,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1023,Z2214,Z3752⟩,⟨Z386,Z1221,(R u50 Z2560 50),Z386⟩,⟨(R u93 Z631 93),(R u93 (R u90 Z1531 90) 93),(R Z2881 u64 64),(R u93 Z631 93)⟩,⟨Z806,Z1830,Z3439,Z806⟩⟩,⟨⟨Z158,Z1101,Z2329,Z3784⟩,⟨Z477,(R u122 (R u90 Z1332 90) 122),(R u50 Z2648 50),Z477⟩,⟨Z703,(R u127 Z1586 127),Z2909,Z703⟩,⟨(R u50 Z880 50),Z1870,Z3515,(R u50 Z880 50)⟩⟩,⟨⟨Z259,(R u7 Z1148 7),(R (R (R Z2406 u39 39) u45 45) u63 63),Z3866⟩,⟨Z535,(R Z1392 u123 123),(R u101 Z2729 101),Z535⟩,⟨(R u71 Z746 71),(R Z1630 u64 64),Z3310,(R u71 Z746 71)⟩,⟨(R Z942 u3 3),(R u101 Z1939 101),Z3614,(R Z942 u3 3)⟩⟩,⟨⟨(R u71 Z330 71),Z1194,Z2464,(R (R Z3996 u60 60) u124 124)⟩,⟨(R Z572 u44 44),Z1437,(R (R Z2804 u114 114) u126 126),(R Z572 u44 44)⟩,⟨Z785,(R u42 Z1730 42),Z3372,Z785⟩,⟨Z985,Z2055,Z3670,Z985⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1058 93),(R (R Z2220 u105 105) u123 123),Z3758⟩,⟨(R u65 Z415 65),Z1225,(R (R u50 Z2567 50) u58 58),(R u65 Z415 65)⟩,⟨(R u93 Z644 93),(R u90 Z1538 90),Z2887,(R u93 Z644 93)⟩,⟨(R u1 Z814 1),(R Z1844 u44 44),Z3458,(R u1 Z814 1)⟩⟩,⟨⟨Z178,Z1109,Z2344,Z3792⟩,⟨(R Z488 u106 106),Z1358,Z2657,(R Z488 u106 106)⟩,⟨(R u7 Z713 7),(R u93 Z1591 93),(R u127 Z3245 127),(R u7 Z713 7)⟩,⟨(R u90 Z901 90),(R u101 Z1901 101),Z3528,(R u90 Z901 90)⟩⟩,⟨⟨Z284,(R u71 Z1163 71),(R u127 Z2418 127),Z3875⟩,⟨(R Z545 u67 67),Z1400,Z2753,(R Z545 u67 67)⟩,⟨Z758,Z1639,Z3319,Z758⟩,⟨Z950,Z2025,Z3618,Z950⟩⟩,⟨⟨(R u7 Z338 7),Z1198,Z2471,(R (R Z4111 u60 60) u124 124)⟩,⟨Z582,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R (R Z2832 u39 39) u53 53) u63 63),Z582⟩,⟨Z791,Z1765,Z3384,Z791⟩,⟨Z993,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3696,Z993⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1076,Z2258,Z3763⟩,⟨Z440,Z1229,(R (R Z2618 u49 49) u59 59),Z440⟩,⟨Z677,Z1559,Z2894,Z677⟩,⟨(R u65 Z849 65),Z1851,Z3477,(R u65 Z849 65)⟩⟩,⟨⟨Z182,Z1126,(R u62 (R u42 Z2348 42) 62),Z3826⟩,⟨Z503,(R (R Z1365 u25 25) u59 59),Z2666,Z503⟩,⟨(R u7 Z723 7),(R u127 Z1597 127),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u7 Z723 7)⟩,⟨(R Z913 u114 114),(R u37 Z1909 37),Z3574,(R Z913 u114 114)⟩⟩,⟨⟨Z289,(R u71 Z1171 71),(R Z2430 u103 103),Z3879⟩,⟨Z551,(R u90 Z1422 90),(R u62 Z2768 62),Z551⟩,⟨Z770,Z1655,Z3327,Z770⟩,⟨Z961,(R Z2033 u39 39),Z3651,Z961⟩⟩,⟨⟨(R u71 Z363 71),Z1209,Z2476,(R (R Z4162 u60 60) u124 124)⟩,⟨Z594,Z1500,(R u127 Z2841 127),Z594⟩,⟨Z797,Z1799,Z3390,Z797⟩,⟨Z1002,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3712,Z1002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2188754 ok2188754)
