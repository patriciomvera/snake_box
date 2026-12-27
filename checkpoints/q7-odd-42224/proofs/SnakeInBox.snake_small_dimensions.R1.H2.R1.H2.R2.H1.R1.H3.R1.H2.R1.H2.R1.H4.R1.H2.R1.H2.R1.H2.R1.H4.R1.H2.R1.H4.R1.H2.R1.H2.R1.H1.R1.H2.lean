import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 11068532865974057410602) (lf 114912724066449) (lf 68727060930605)) (node (node (lf 14027071633) (lf 14227767303) (lf 14027071633) (lf 14027071633)) (lf 135802505322647) (lf 53332287348761) (lf 2056419)) (node (node (lf 88520954929301) (lf 16107044908) (lf 88520954929301) (lf 88520954929301)) (lf 106115691372703) (lf 123709890928845) (lf 115457101795695841518534718)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 99135754527523827993837576) (lf 59930430972003) (lf 3424537))) (node (node (node (lf 1122439) (lf 3359083) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 102157552558725185994768402) (lf 110621361578709332567638062)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124558541550665770) (lf 119311441764505) (lf 974935)) (node (node (lf 87421711769747) (lf 139650191573046) (lf 87421711769747) (lf 87421711769747)) (lf 4362575929) (lf 53332690034719) (lf 1040497)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 8560226109437932765320) (lf 131407143526567) (lf 3359031))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 121510599237843) (lf 111225344864161882050265136)) (node (node (lf 954848893111279762) (lf 138548666662936) (lf 954848893111279762) (lf 954848893111279762)) (lf 33539064438813) (lf 6376087579) (lf 8389615707)) (node (node (lf 85837127663781805736280076) (lf 109964048269376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 811075) (lf 8265145767599913156766) (lf 3195139)) (node (node (lf 8265006124671490523280) (lf 126458199326806) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1925315) (lf 7047274569) (lf 3227975))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 1548437) (lf 103367511432038939215052822) (lf 958547)) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (lf 16980091037) (lf 51133398294557) (lf 8389615709)) (node (node (lf 8117414157133615890572) (lf 14362001475) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 112163609419970) (lf 123709890896033) (lf 3227913)) (node (node (lf 1368201) (lf 138554572243056) (lf 1368201) (lf 1368201)) (lf 15906480269) (lf 16040960235) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 132506252353737) (lf 68726792233005)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 1107986125593821334) (lf 53332287332425) (lf 1859763)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (lf 140200551866551) (lf 123709890863261) (lf 140204310388959)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 110514274869385) (lf 13134604255219359170628) (lf 3195163))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14698602707) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 105016045559979) (lf 123709622493385) (lf 7986798647)) (node (node (lf 120407194820755) (lf 12482895930) (lf 120407194820755) (lf 120407194820755)) (lf 106115691421873) (lf 105784551419033653416149022) (lf 8523620417)) (node (node (lf 106113677893777) (lf 16913129596) (lf 106113677893777) (lf 106113677893777)) (lf 647245) (lf 9076870068535266394310) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (lf 3691405331) (lf 119311307415701) (lf 132507192074449)) (node (node (lf 30238650343447) (lf 102265050841116) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311917) (lf 14832853203) (lf 8255135803)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (lf 1859779) (lf 53332690051105) (lf 3285391)) (node (node (lf 1368103) (lf 15033204832) (lf 1368103) (lf 1368103)) (lf 6241755205) (lf 7584161865) (lf 3457353))) (node (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772698647) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 12482723884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356244527) (lf 53332555702301) (lf 139105067180221)) (node (node (lf 6375596059) (lf 819267) (lf 6375596059) (lf 6375596059)) (lf 56630687899719) (lf 1013431976714698912) (lf 3211535)) (node (lf 1908913) (lf 778319) (lf 16040943843) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 8265082710607389065360) (lf 138554573168874)) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (lf 4362543159) (lf 48933972287513) (lf 958565)) (node (node (lf 972861642219094152) (lf 13893025846) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551833759) (lf 139103053717661) (lf 1148555360443678942)) (node (node (lf 35736342732817) (lf 14228774996) (lf 35736342732817) (lf 35736342732817)) (lf 119310502125705) (lf 57731273482311) (lf 3391779))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605713) (lf 1744981) (lf 140203773485231)) (node (node (lf 86321931657363) (lf 10201194520) (lf 86321931657363) (lf 86321931657363)) (lf 9224227824150620029082) (lf 1008925627905638600) (lf 17114783927)) (node (node (lf 981886983952629915) (lf 123157785346106) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115624304816) (lf 140202833862875) (lf 8389533793)) (node (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (lf 12175328519692063703106) (lf 9076870068535266164902) (lf 3522875))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 1532083) (lf 972894631594852500) (lf 132507057660081)) (node (node (lf 47832447049751) (lf 109961632350236) (lf 47832447049751) (lf 47832447049751)) (lf 106115557187741) (lf 16846151899) (lf 16980598971)) (node (node (lf 121508719763613) (lf 131954281152576) (lf 121508719763613) (lf 121508719763613)) (lf 55531042054213) (lf 123710025212121) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 139653010145376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14027432133) (lf 16175145161) (lf 3244363))) (node (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (lf 93694038668630720082395158) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 1253401) (lf 13422362668) (lf 1253401) (lf 1253401)) (lf 34638576148511) (lf 68725718491165) (lf 139105000063164)) (node (node (lf 10805829787) (lf 16107724912) (lf 10805829787) (lf 10805829787)) (lf 7896134315035445444742) (lf 6913040483) (lf 3326223)) (node (lf 32438747504683) (lf 1827023) (lf 9224444023324234498218) (lf 3490135)))) (node (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (lf 11879702695) (lf 6107603027) (lf 1957999)) (node (node (lf 14161207443) (lf 16912449543) (lf 14161207443) (lf 14161207443)) (lf 34638576115739) (lf 6510288921) (lf 7852564565)) (node (node (lf 32437673631771) (lf 12214632502) (lf 32437673631771) (lf 32437673631771)) (lf 1581121) (lf 9298167940976811278492) (lf 1148553160883421374)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 119310502109321) (lf 108203214782563847118798886) (lf 3211559))) (node (node (node (lf 13490069641) (lf 3424627) (lf 13490069641) (lf 13490069641)) (lf 132504104607919) (lf 102762089264516544363790356) (lf 9372022478413690945710)) (node (node (lf 14295408787) (lf 123155503644696) (lf 14295408787) (lf 14295408787)) (lf 1548349) (lf 1008925627771322520) (lf 1144050110474928310)) (node (node (lf 51129237069845) (lf 138550948364346) (lf 51129237069845) (lf 51129237069845)) (lf 106115489988768) (lf 140202833862815) (lf 794689)) (node (node (lf 8264866511433774596240) (lf 138552693194836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1925325) (lf 7047274597) (lf 3440961))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 52232641372183) (lf 1085498367650955440)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021021) (lf 9224371956933029675162) (lf 16846250171)) (node (node (lf 8117288054694580748428) (lf 1597519) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55531042021381) (lf 123710025179297) (lf 3547567)) (node (node (lf 15503646887) (lf 17046683748) (lf 15503646887) (lf 15503646887)) (lf 15906480325) (lf 7315742763) (lf 3440973))) (node (node (node (lf 10805715081) (lf 1597575) (lf 10805715081) (lf 10805715081)) (lf 93696104730989123407757334) (lf 48934106603593) (lf 2056439)) (node (node (lf 84628054252200188107210772) (lf 14362001452) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115691405487) (lf 123709890977949) (lf 2089087)) (node (node (lf 10671579287) (lf 17047249022) (lf 10671579287) (lf 10671579287)) (lf 57729259987013) (lf 6913024035) (lf 3227927)) (node (lf 12483674283) (lf 53331750363153) (lf 59930565189677) (lf 3277149))))) (node (node (node (node (node (lf 286727) (lf 3408225) (lf 286727) (lf 286727)) (lf 90673421238059478307651596) (lf 132506252353741) (lf 68726792429645)) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (lf 855784546461073558) (lf 5973401673) (lf 2056403)) (node (node (lf 88520954929289) (lf 16912449580) (lf 88520954929289) (lf 88520954929289)) (lf 140200686117047) (lf 139103322218709) (lf 140204578824415)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 99135754527527676485877768) (lf 107598678076773038304280644) (lf 3473689))) (node (node (node (lf 1237127) (lf 3309933) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 14430150867) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 10200907800) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 974903)) (node (node (lf 102815008792731) (lf 105565599039546) (lf 102815008792731) (lf 102815008792731)) (lf 4362575905) (lf 69825498701855) (lf 1040481)) (node (node (lf 88521223381137) (lf 16107044943) (lf 88521223381137) (lf 88521223381137)) (lf 8560262138234951729288) (lf 127008828350631) (lf 3408183))) (node (node (node (lf 24740957888517) (lf 3408249) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 121510330785941) (lf 132507192107241)) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 6107586587) (lf 8389615675)) (node (node (lf 85837127663781805736230924) (lf 12885549120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1614019) (lf 9371954918371161129118) (lf 3227907)) (node (node (lf 2886000675) (lf 131955757547606) (lf 2886000675) (lf 2886000675)) (lf 1925339) (lf 7584161893) (lf 3260743))) (node (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 12617924756) (lf 122610110881991) (lf 958515)) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (lf 1135012671898730652) (lf 68725718605853) (lf 68727732019293)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 116561655931074) (lf 123709622460577) (lf 3293449)) (node (node (lf 1908903) (lf 139654083887216) (lf 1908903) (lf 1908903)) (lf 8707854109071898083468) (lf 15906726115) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 123709085524113) (lf 110016382146554406048989228)) (node (node (lf 82814444134824463330082835) (lf 15033491552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107989974220062870) (lf 6510288981) (lf 1728691)) (node (node (lf 720660063086346376) (lf 13087719478) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200551866543) (lf 139103322218653) (lf 140204310388927)) (node (node (lf 18143888220177) (lf 138551887888456) (lf 18143888220177) (lf 18143888220177)) (lf 119311039013063) (lf 13134604257418382426180) (lf 3391773))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 40133315338245) (lf 40133315338245)) (lf 8781505959783715651750) (lf 14430134419) (lf 132507192058031)) (node (node (lf 46730922074117) (lf 10201096216) (lf 46730922074117) (lf 46730922074117)) (lf 105016045559963) (lf 123709622493337) (lf 7986667575)) (node (node (lf 120409073868947) (lf 13893058618) (lf 120409073868947) (lf 120409073868947)) (lf 106115691421857) (lf 105785658228184424664121374) (lf 1024113)) (node (node (lf 123705863938193) (lf 17046683727) (lf 123705863938193) (lf 123705863938193)) (lf 876621) (lf 9076870068535266394278) (lf 3359035))) (node (node (node (lf 10470162573) (lf 3506553) (lf 10470162573) (lf 10470162573)) (lf 3959840803) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 105563585773596) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311901) (lf 16846135515) (lf 17114833147)) (node (node (lf 121508719730843) (lf 123158187999296) (lf 121508719730843) (lf 121508719730843)) (lf 1613893) (lf 6510338129) (lf 3326211)) (node (node (lf 56628003266595) (lf 126458870415456) (lf 56628003266595) (lf 56628003266595)) (lf 7315497029) (lf 132506789404873) (lf 3490121))) (node (node (node (lf 1187857) (lf 360455) (lf 1187857) (lf 1187857)) (lf 34638307680279) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 12885426220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211759) (lf 68725718556749) (lf 139105067049149)) (node (node (lf 4228112407) (lf 1597540) (lf 4228112407) (lf 4228112407)) (lf 98530627489893313900199942) (lf 1013431976446263456) (lf 3244303)) (node (lf 1908873) (lf 909391) (lf 16846282987) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 8855378520966094717072) (lf 131957302051020)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 3825655833) (lf 5973385241) (lf 958549)) (node (node (lf 972865490711134344) (lf 116560447045686) (lf 972865490711134344) (lf 972865490711134344)) (lf 7084410014100092207262) (lf 139103053652125) (lf 1148555360443678910)) (node (node (lf 35736342700049) (lf 14362001487) (lf 35736342700049) (lf 35736342700049)) (lf 119311039013061) (lf 57731273252903) (lf 3457315))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446957) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 10268876947) (lf 13892780056) (lf 10268876947) (lf 10268876947)) (lf 9224227824150619963546) (lf 1008925627905638552) (lf 16577781975)) (node (node (lf 981886983952621714) (lf 12483067962) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115624304800) (lf 123710025195679) (lf 8389402689)) (node (node (lf 123708011454617) (lf 14227898452) (lf 123708011454617) (lf 123708011454617)) (lf 1695949) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 1466515) (lf 990909030104334484) (lf 1085498367919587536)) (node (node (lf 84023517546408279781031942) (lf 10469629980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139101174472891) (lf 14967070875) (lf 17114816747)) (node (node (lf 121506572181645) (lf 138551351017536) (lf 121506572181645) (lf 121506572181645)) (lf 46734143692805) (lf 123710025212113) (lf 3490053)) (node (node (lf 10847144907794593103878) (lf 15435874404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14832771277) (lf 131957033582792) (lf 3260747))) (node (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (lf 93696104730989123407855654) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 13745439023113) (lf 647212) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705591) (lf 105181121531399715726917660) (lf 139104999932092)) (node (node (lf 10805829783) (lf 16912449603) (lf 10805829783) (lf 10805829783)) (lf 8486430125394151096454) (lf 7181475939) (lf 3358995)) (node (lf 32438613270563) (lf 1958095) (lf 1941613) (lf 3539287)))) (node (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (lf 12819243183) (lf 5704933395) (lf 69826572574823)) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (lf 34638576050203) (lf 5973286937) (lf 2023543)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 4362592317) (lf 9298154428528259072156) (lf 9408965512754617893054)) (node (node (lf 123705863954589) (lf 819279) (lf 123705863954589) (lf 123705863954589)) (lf 119311039013001) (lf 108203214755541699262988326) (lf 3227943))) (node (node (node (lf 13490135177) (lf 3506547) (lf 13490135177) (lf 13490135177)) (lf 12953460881) (lf 102762974726248130400632852) (lf 1974385)) (node (node (lf 10537345173) (lf 10201366552) (lf 10537345173) (lf 10537345173)) (lf 35738222026797) (lf 1794139) (lf 729145)) (node (node (lf 51129237020685) (lf 139650460008506) (lf 51129237020685) (lf 51129237020685)) (lf 565315) (lf 140202699612375) (lf 7584096321)) (node (node (lf 8265006124671624773784) (lf 139652204838996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1794255) (lf 57731273498697) (lf 3522881))) (node (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 1548467) (lf 103367511432038939215151174) (lf 1085497268139327664)) (node (node (lf 100615985504407) (lf 123155772080156) (lf 100615985504407) (lf 100615985504407)) (lf 12953559197) (lf 1810525) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 1695939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926090784102505085681668) (lf 123710025113761) (lf 3383707)) (node (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 13758931085) (lf 7449960547) (lf 3178833))) (node (node (node (lf 11879456905) (lf 13422878792) (lf 11879456905) (lf 11879456905)) (lf 93696104730988573316399126) (lf 5973401685) (lf 2023651)) (node (node (lf 84628054252196339615170568) (lf 15033172012) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115691405471) (lf 139103053766869) (lf 8523735135)) (node (node (lf 12819095707) (lf 13422420040) (lf 12819095707) (lf 12819095707)) (lf 40136939708425) (lf 7181459491) (lf 3277079)) (node (lf 15704899755) (lf 101553901350691461298487312) (lf 68726792478765) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (lf 11068532865973856059404) (lf 123709085556881) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 14362001415) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1107989974220161190) (lf 48934106505241) (lf 2056371)) (node (node (lf 119307817394327) (lf 17046683692) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117039) (lf 123709890928797) (lf 140204578824383)) (node (node (lf 18144022470681) (lf 13422592072) (lf 18144022470681) (lf 18144022470681)) (lf 99135754527527676485861384) (lf 13134604257418583777378) (lf 3490073))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 14698586323) (lf 140203907735787)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550600218) (lf 123709622509721) (lf 8523800631)) (node (node (lf 102814874558611) (lf 13087752250) (lf 102814874558611) (lf 102814874558611)) (lf 4362543153) (lf 69825364451415) (lf 1040449)) (node (node (lf 106113677893785) (lf 16107823216) (lf 106113677893785) (lf 106113677893785)) (lf 8560262142083443769480) (lf 131407143297191) (lf 3424567))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (lf 3959873587) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 30238247673875) (lf 10469343260) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860061) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 103914654638235) (lf 13893107776) (lf 103914654638235) (lf 103914654638235)) (lf 1630403) (lf 9371950412022486253726) (lf 3252619)) (node (node (lf 6644129827) (lf 138552827412566) (lf 6644129827) (lf 6644129827)) (lf 1053962173398220994) (lf 62129454227529) (lf 3375433))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 122610110881943) (lf 974947)) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 68725987057749) (lf 8389501021)) (node (node (lf 4228128799) (lf 15033172035) (lf 4228128799) (lf 4228128799)) (lf 116561924366530) (lf 1013431976714764496) (lf 3244301)) (node (node (lf 11879637129) (lf 139654889193596) (lf 11879637129) (lf 11879637129)) (lf 663631) (lf 16846266603) (lf 3473749)))) (node (node (node (node (lf 13020315782) (lf 3391845) (lf 13020315782) (lf 13020315782)) (lf 3288719399) (lf 132505178546321) (lf 139104396091627)) (node (node (lf 10134659219) (lf 819207) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 53332287332377) (lf 1126035161941164210)) (node (node (lf 7969714099905612644488) (lf 109963377180726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200551866527) (lf 139103053717709) (lf 140204310257855)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 114912455614601) (lf 13134604257418583777348) (lf 3522845))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 14698569875) (lf 140203907735727)) (node (node (lf 46731190509573) (lf 13087473688) (lf 46731190509573) (lf 46731190509573)) (lf 7010609527555859234970) (lf 119311307448473) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557105825) (lf 105785658223678075989245982) (lf 1024097)) (node (node (lf 123708011454621) (lf 17047347326) (lf 123708011454621) (lf 123708011454621)) (lf 745551) (lf 8781695141208057757862) (lf 3391803))) (node (node (node (lf 13691388045) (lf 3539321) (lf 13691388045) (lf 13691388045)) (lf 3959840787) (lf 990910679573217476) (lf 132507191877809)) (node (node (lf 47832447000599) (lf 10469531676) (lf 47832447000599) (lf 47832447000599)) (lf 68723570745373) (lf 14832853147) (lf 16980599019)) (node (node (lf 103914654638229) (lf 12885721152) (lf 103914654638229) (lf 103914654638229)) (lf 46734412161093) (lf 6510338081) (lf 3350935)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (lf 5167947789) (lf 16175145191) (lf 3162443))) (node (node (node (lf 1140957193) (lf 1105964) (lf 1140957193) (lf 1140957193)) (lf 30239992635415) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 7896026205551489900678) (lf 548908) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738356211743) (lf 51132995575837) (lf 139104127525053)) (node (node (lf 6375596055) (lf 15436636262) (lf 6375596055) (lf 6375596055)) (lf 98531217785703672605851654) (lf 1013430876934635680) (lf 3260687)) (node (lf 127555161342088) (lf 1712335) (lf 16040943787) (lf 3408215)))) (node (node (node (node (lf 9592613174099549683717) (lf 3539301) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 7449600047) (lf 1728595) (lf 138554371817676)) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (lf 4362543129) (lf 6510288969) (lf 8389566565)) (node (node (lf 972865490711117960) (lf 117659958689846) (lf 972865490711117960) (lf 972865490711117960)) (lf 9371810785588751483038) (lf 9298167940976811344076) (lf 1148555360443547838)) (node (node (lf 53330676293657) (lf 14362992726) (lf 53330676293657) (lf 53330676293657)) (lf 114912455598217) (lf 56631493189671) (lf 3506467))) (node (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (lf 12953460911) (lf 46734814781461) (lf 8855513644349823500462)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 9224218816401005428890) (lf 977398781112287384) (lf 16577781943)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 869299194305052832) (lf 140202833862871) (lf 925793)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (lf 1679555) (lf 1908841) (lf 3375425))) (node (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 12550856883) (lf 990910679573102740) (lf 1085498367919587504)) (node (node (lf 87421443301523) (lf 13892812828) (lf 87421443301523) (lf 87421443301523)) (lf 12685107357) (lf 14698569883) (lf 17114816731)) (node (node (lf 121508719730837) (lf 139650862661696) (lf 121508719730837) (lf 121508719730837)) (lf 55530236715013) (lf 123710025212065) (lf 3514795)) (node (node (lf 12282355879) (lf 16107044964) (lf 12282355879) (lf 12282355879)) (lf 15906513101) (lf 1925227) (lf 3293515))) (node (node (node (lf 10805715085) (lf 12885426183) (lf 10805715085) (lf 10805715085)) (lf 93696104730989123407855638) (lf 1777753) (lf 679987)) (node (node (lf 31337759301641) (lf 1695788) (lf 31337759301641) (lf 31337759301641)) (lf 69823216705583) (lf 123709890978005) (lf 1139548160517701820)) (node (node (lf 12819112095) (lf 16913031292) (lf 12819112095) (lf 12819112095)) (lf 8486466157489704943750) (lf 6778806307) (lf 3522835)) (node (lf 58827831877675) (lf 1712209) (lf 62129722712165) (lf 3359067)))) (node (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (lf 16040468655) (lf 6107619411) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 67624193450011) (lf 123709622509781) (lf 1040503)) (node (node (lf 50031738724379) (lf 131953610063926) (lf 50031738724379) (lf 50031738724379)) (lf 4362592313) (lf 1826911) (lf 1040509)) (node (node (lf 106113677910169) (lf 1695844) (lf 106113677910169) (lf 106113677910169)) (lf 8560262142083443769540) (lf 108203214782563297027211302) (lf 3309863))) (node (node (node (lf 900803498022609030) (lf 3539315) (lf 900803498022609030) (lf 900803498022609030)) (lf 16174817457) (lf 102762974708232082422267924) (lf 62129856946257)) (node (node (lf 14295441557) (lf 126454038577176) (lf 14295441557) (lf 14295441557)) (lf 35738222026781) (lf 6376104027) (lf 13872483031964266987576)) (node (node (lf 85835946946058649289785356) (lf 12885450816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 581699) (lf 140202699612319) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1925327) (lf 7584161895) (lf 3547567))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 12685041813) (lf 103367511432038939215151126) (lf 1007733)) (node (node (lf 118208171548823) (lf 10469802012) (lf 118208171548823) (lf 118208171548823)) (lf 16980123837) (lf 53332555817045) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 14227767363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 97926681079912863791333380) (lf 123709890961617) (lf 3178761)) (node (node (lf 1035927981531652230) (lf 138553901154406) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15906611405) (lf 7449960491) (lf 3342675))) (node (node (node (lf 14026940553) (lf 1105999) (lf 14026940553) (lf 14026940553)) (lf 105015642841239) (lf 48934106603545) (lf 2023635)) (node (node (lf 84628054252200188107210760) (lf 819244) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 140200686117051) (lf 121510733455517) (lf 8523735103)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 57729259986953) (lf 15772475619) (lf 3375385)) (node (lf 59926672416811) (lf 123709085556937) (lf 68727060930661) (lf 3277151))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532865974057410572) (lf 132505178579089) (lf 59930162339885)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 1107989974220161174) (lf 5973401625) (lf 1859795)) (node (node (lf 119307280507017) (lf 102266795671606) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117023) (lf 139103322218701) (lf 140204578693311)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (lf 114912455614661) (lf 13134568226422340206660) (lf 3522841))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 14295916691) (lf 132507192090799)) (node (node (lf 15944596496389) (lf 102264782405656) (lf 15944596496389) (lf 15944596496389)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 7986798679)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 96716463925156082222497824) (lf 52232909938719) (lf 8523751521)) (node (node (lf 123705863938201) (lf 16912449615) (lf 123705863938201) (lf 123705863938201)) (lf 8560262142083443753096) (lf 135805189808295) (lf 3506487))) (node (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405347) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 47830433718291) (lf 100066027552796) (lf 47830433718291) (lf 47830433718291)) (lf 35738221912093) (lf 14967087323) (lf 8255266875)) (node (node (lf 121506572230805) (lf 116561118134336) (lf 121506572230805) (lf 121506572230805)) (lf 1728707) (lf 1843297) (lf 3260675)) (node (node (lf 10699552943005631823907) (lf 139652339056726) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1679437) (lf 7047258185) (lf 3408201))) (node (node (node (lf 1695919) (lf 10469212167) (lf 1695919) (lf 1695919)) (lf 34638441930791) (lf 119311441649815) (lf 974931)) (node (node (lf 118209782210711) (lf 12214255660) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244535) (lf 53332555767837) (lf 114852565098911132447113276)) (node (node (lf 2080595991) (lf 15033983072) (lf 2080595991) (lf 2080595991)) (lf 1630279) (lf 1013431976714764448) (lf 3162383)) (node (lf 1450121) (lf 647239) (lf 15906726059) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 10403094675) (lf 1106020) (lf 10403094675) (lf 10403094675)) (lf 35737953558553) (lf 5973385289) (lf 1024117)) (node (node (lf 972865490711134356) (lf 12214460470) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551833775) (lf 121510330736797) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 14227767375) (lf 53328528777241) (lf 53328528777241)) (lf 128107668906183) (lf 1892455) (lf 3359011))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 10182981046450943836164) (lf 109961363914776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9224227824150620029098) (lf 123709622395033) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 869299194305052832) (lf 123710025195735) (lf 1024065)) (node (node (lf 106113677861009) (lf 117661971955796) (lf 106113677861009) (lf 106113677861009)) (lf 876623) (lf 9076843046387410583718) (lf 3440955))) (node (node (node (lf 13691486349) (lf 3187075) (lf 13691486349) (lf 13691486349)) (lf 1499315) (lf 990910679573217428) (lf 132507057856721)) (node (node (lf 47832446984211) (lf 13087506460) (lf 47832446984211) (lf 47832446984211)) (lf 12953559227) (lf 14967070931) (lf 16980599003)) (node (node (lf 121506840682645) (lf 126456722931776) (lf 121506840682645) (lf 121506840682645)) (lf 55530505183301) (lf 106389051217826615441096736) (lf 3416479)) (node (node (lf 56628540203047) (lf 138553498501216) (lf 56628540203047) (lf 56628540203047)) (lf 100344827939109294114897932) (lf 15638257865) (lf 3195211))) (node (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (lf 34638307581975) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 1597484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638576148527) (lf 68725718556701) (lf 139105000063196)) (node (node (lf 6375858207) (lf 16107044931) (lf 6375858207) (lf 6375858207)) (lf 127008023060679) (lf 1859683) (lf 3293455)) (node (lf 1400875) (lf 1695943) (lf 15772442795) (lf 3473751)))) (node (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (lf 11879702699) (lf 5839167571) (lf 138554573168844)) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 53332287234073) (lf 8389566549)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 1148555359906676926)) (node (node (lf 88521357631641) (lf 15033172047) (lf 88521357631641) (lf 88521357631641)) (lf 128107668906181) (lf 108203214782563847118798918) (lf 3522851))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 16174686383) (lf 102762974726248130400632900) (lf 9372026984762365821102)) (node (node (lf 10537312403) (lf 117657945423896) (lf 10537312403) (lf 10537312403)) (lf 9224227823600260169882) (lf 1008925627905540248) (lf 16577650871)) (node (node (lf 15944730714125) (lf 131953878499386) (lf 15944730714125) (lf 15944730714125)) (lf 106115624206496) (lf 123710025162911) (lf 925761)) (node (node (lf 7084274890716363292816) (lf 131955623329876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1794253) (lf 62129454243941) (lf 3408193))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 1761367) (lf 1085498367919390896)) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (lf 16980091067) (lf 16846119067) (lf 17114816699)) (node (node (lf 6936696433977169445004) (lf 13423370312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042086981) (lf 123710025179345) (lf 3522821)) (node (node (lf 15503581351) (lf 16912449636) (lf 15503581351) (lf 15503581351)) (lf 14832738501) (lf 7449976939) (lf 3342667))) (node (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (lf 93696104703966975552176150) (lf 53332287348821) (lf 111830139851395718072385586)) (node (node (lf 84628054144109948558278664) (lf 14227767340) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115691405495) (lf 139103322218715) (lf 139104060407996)) (node (node (lf 14966595743) (lf 17046683715) (lf 14966595743) (lf 14966595743)) (lf 1646665) (lf 7181492323) (lf 3277077)) (node (lf 58827831894059) (lf 53331750395977) (lf 68726792478821) (lf 3178845)))) (node (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (lf 11745452199) (lf 5839151123) (lf 69826438291503)) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (lf 94902964506261946789871642) (lf 119311441764553) (lf 974951)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592289) (lf 69825498701915) (lf 8523849793)) (node (node (lf 123705863954585) (lf 15435874383) (lf 123705863954585) (lf 123705863954585)) (lf 7969930299079227113608) (lf 131407143526599) (lf 3522861))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 102762974726248130400518164) (lf 7584211025)) (node (node (lf 14295474325) (lf 131951596797976) (lf 14295474325) (lf 14295474325)) (lf 68723839311931) (lf 8255168603) (lf 2056315)) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 680003) (lf 140202699579551) (lf 3187075)) (node (node (lf 8265006124671624741008) (lf 14362116182) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1794243) (lf 62129454243913) (lf 3178821))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 1466517) (lf 103367511405016791359471638) (lf 958563)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472861) (lf 68725718605909) (lf 8389615725)) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 117111747322053) (lf 123709890961569) (lf 3211529)) (node (node (lf 1450151) (lf 139653412798566) (lf 1450151) (lf 1450151)) (lf 14832738445) (lf 109412288176133265261609002) (lf 3375445))) (node (node (node (lf 11879587985) (lf 1695879) (lf 11879587985) (lf 11879587985)) (lf 105015642742935) (lf 6510288983) (lf 2023603)) (node (node (lf 84628054252200188107194376) (lf 15435874348) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691372719) (lf 139103053766813) (lf 69826438225983)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 99135754527527676485877828) (lf 128658297348290) (lf 3408153)) (node (lf 11068316686594672508940) (lf 132505178579145) (lf 62129722662957) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15942b68177036d2bae3588311050d2ba61ec83d70ddd2b9e316806895cb1b2c3774ae38c521c4a3e1c82b0f852b86173832695bf1b5c15b4add86de1acc2374adb949a166a56cc67905612b5e419885a95ab15c42dc858895a70c0c358871287470d0c1a283a295a30bec0344acf902220cc3f24ac783aa2b1c17f8acd8cfe0a2a565c21b159305d40344ac785fe0a0a562c23503aa07b2561c26102211e363ac878c95831f8442b882e957f0b744f34a099412203255ec23500d12aee42b880c9573122c54f843e956f0bf41584ab5859a0b0449c4ab3884a113a558c3a507460f441b24aaf8de21bdc3668a38955b11ec555c41708792aa6204865a954f1abc236443f89ce122c21f478990a21e22552c0b9151d2a8e16e82629543094c0598262953f2a6435e4a9d91d608f44804a9b895a02d40884a999466210a4afc95f00192a5e20b86990ced2a5620483a49527220c4c88068952310242b64a8f884e0272407c847101d2a364928873001929b63428a6c951712bc544c1b302252a1e11e8654950b02f4256811095071abc3884a81847a196253fc27514fb03e43d0c7a110c21df253dc05707621da442887ce8a330f0c28c4a79850a0a240be80ea92af21ec4ab800c94ef14443794a758d961bc2539c503089d201e404880694e3108c2374a6f84a602e413147a98eb21ea242fc86110bd29b61318a6b81720032534c24f050d299e423884494cb109c3464a63902e2102530c179012a03a252fc42308d91e9642387a494bb10943464a5b8a1213e41e24a59890e260252bc2c9128128de2118468946b19142b4475b90ae1dfa324c75b0c5228d43244a17816a109c2274a05836201a23b8c303142d1926502898b0eb618a443d897d0c5a28dc486877105260a444578941047a28bc1838a1700d2192401a81af010a0ce416d872d130628f452ac3df009d1f9e41a86768ee328144c5875b0c5228dc48686250c5a1f9c38a86af0ee128be52a8336943708f40ce8336941f015c0198767109e1d723b8c987121a1aa43b88a1a8fcf18a44c386a90c5a283c3b8c8430e9e2034347898711e226142b887e68e9b015c3a68770941f28bc4be887b060e283c0344a55833a06bc0344a1b8d1e1af43978a1b1281294e0d08a4b836a01a250dc98110f625f44ab8475143627bc23d806912fe06842b58567080613d41e24a0f941e1cb40da8982941f1a3c35e872d141e11d42b58982942f0c1c11e8069006a285a51bca0513161ac451b87148fcf18142c247558eaa1f9a42ac85710a928f62078568946f0c0c517c72f1281281e5238840940b1d6c31489870c4a18b451b8a4b0cfa1a6c35786b10e16243450385f3130a191c3218a04940f25f44ab86f10dde0b745188a2f1281281643d897d12ae293c4a08a3d00d228141e2860f140e196a502c2910d2215c41db8a5314aa13640b88a13140929564be895714621bb4208865a94a725f44ab86f3146228ba527c2dd066128f634885710522284c51e4a4b8eb618a44be89570c4a18b438a8a4b0dde1bcc322860f05ba0b5c1e28a4f121a093c43d89570afe0034528c42d0d19293e4a08265062605d42b48a2e9497255c4be86251462260c314862d10f6292c32186470dda1ce44a08307060601a419c8079142d2936405881790c2205a525c95712fa189451889830de20b7439c894094931ed4523c8610f4129164228a43908e1ee23b2c00700ae1d044288768808f050c09f804702361d94520c0070e8a1d0a51fc833102128f64be89570d7a11d439c89831462103c2b24a3b885211ca3ddc7590f7528e627d850d078928de3ad8629146b280c4c34a3390ae1f82518c4f70a0e0f123adc7110d5a261c3ad8a038b7226123adc75b1282280c517c7391305289602d805d0625287e2b8858494071c44358890d0eb625041488a1f13161ab44c386af13021a6c33e897d12ae289450185f30c1a183c4c283c50ae213dc517897f14261af423a8361089928be2b8847b145b284c35e4a2b800e0ec43a1883f0fa1280e50f898b0e2e25f44ab86f10dde13dc28383c5140628a61108a27855207e24f4c5030ddd1d6e50f898b0e221ac448686af13021c5c172869b10f625f4183830505fa01a44938241143609144f4875b144b1a444c24a2385ba1bc23adc6bd10821d6c3d08275019a22bc0d78a2185ba0ce24f4c87b12ae0a4c45782dd13d1287e47887110d622434357869b0e2e21ec4be86dd0d1e1cbc396894113060c1c18282fd00d2283c4938241143606d432b86590d860b0c2b585690be616d426d83dd0dce21543a788430d7a0a4c19c88af05b612ac30a8a1d8786146a50dc47513de286620781b50ad5285e0ee81ec942b103c11f86589427210c508c74f101a1612507c87b12fa1cbc396894113060c1c506c40f00d1282e42a8a0990ae210a503c97d12ae1bbc1e9841109ee0f12502c9810d7a1cbc23a89ef08f6262c2b3850312fd280e31285f10cf61c42500c6d30daa0f124ffc1ab033601a24fec70f0cad27ee2e681d903d927e64938933125a27de1a8843693eb07ec1e0c3c1001910e621c8661087d27ce27f8513078918760e7861d0b3127c622e867504e927be4f7847f092a26024f7c9bd0906260a4f6c47f093222da4f5c9eb13a616f44ea49eb8b8616e44ed49e98cfe279e13180b30019) (ReplayFast.packedGroup 6 0x218441a4b9181be11ba2a4c54901f117161a885c50b192dfe04a8b7e8913139c2444b8f8b1219c421e448989122e225c6c51d0a9d2e2e1a88aaa97130d4421c4b8781be0a1a5c2c69f13bd2d7e34086790d3e1a8c4ef8b5f12412e0e34f848f16cb170435e4b0392f226b4518889f07fa2c0c3e98955033e1cdc4f1860f0ba22d925c0c23d0cb52c0e51881b30fa712bc581474987621d243e94b7f82f204ca3c2c8090f09290e144828501860b9407c832714861e025bec6e70cd616125bdc24f051128160cf8a0496eb037c1444b718dee1bc43668a30941b13ec50647eb90c21faa5b0c25505ee0ac25a9c08f169713340974b49835e08ec19b4b4782ee01fc034486990d21a4446e4a0d884a114a467c2dd14e921a65068b491696236c50685b511aa21a446788e30e561c7439788e111ca232c2048b53149718a43568659169e0c1c29c8718919f28345a588db1496128c2da88d5119e21a45a38b7507160dd45b88b7316c12d1e5068b4b11b6292c5bd88e50e421c9447088cb11ba102446788d5146216d443485b911be08f432c865b0c56183c1e28b4714a615a25a3c8d510d214cc2ac806900722d1a5bdca0d1696236c2da88d510d21b2c46e85c30b72238446f8409167a18a43568a150e261c440c08068949728345b08a0d1696236c2da88d5119e21a42048a4b047a232c397872511c623945bc8a310aca15b429c85310f9a0f14307865296f318945b94a4b8b6a196432d85e114962d4a573c1a1036a2b9a525c8d5119e21a4315862911ca1c7439288e3119628c42b2856d02ee292a5bbc32b0de52dd65068b4b11b62dd42048b6096eb28345a98a0d0b6a15f45b885a90d5a2394390871d11c2238c5b9c60d0ca52dc6311862f11c21c844724b6f8c4615f42d44b6196c223825b6c0db00d12dae298871096d3233c434800c96cf10942264b658362196c5b1c23700d12d2e5b18b4b11c12d8e5068b618b8623725afc36f03b216ba5a5cb4b16bb1ce44654b5b8c5207642d54b4b96962c125abc6810e252d2e5a586cb16ad2d2e5068b4b16af1c8c4724b4b969618a45a94b4b96961c4c3568b5391be16e446e4b4b8b6a23544348305060e01a45a78659081a2d2646e85c711a12836506869b0d3a1a7c35188e511be231c5a488db0e721cb439a88cb11c623841818ae38d962b8a5a4ca0d0d46231c35088d90d3e237c34e88e50d362d2429a88e10c521c4438c86cb0606238c50cc72f1195283646a88cf0d7a11d450688e50e4a1c8c390871d1196236c47088e316962d5c4688b5b1142124c24388d711b2140c211852f089a28641af8b5296b72d5c4688409169611d446a88cf10d206cc2b685031462235c306847b11b214dc5a78b598ba2196a5abcb4b08ea2354467848f0906126c46b88d91142140c211852f0366113450c856d07a22d4e36683c4969711d45a588d70a06159c2b281b30812228424d88d0969711d4249848f11422d644684a0d8d7a11d446a88cf141a236423f8487090611ec46d88a111a2235c5a98b4b16ae140c471872b0e5e23844658b59881206cc2b54b578ace15940d9840911962d5639b88e096a71a0c500850106be11325a5c6bd141a236423f88db08f6235c24188d1090e228423a8b4b11c21cdc39588cb11c6140c5a8c2dd0de52d2e29c853111aa233c2048a1911c61cbc46581b30ada14045a54b4f848208e40344b4b91aa21a45a5806904720c1419b4b4b848200dc5a3c04f0109286628186ef0c1a2862506c47511aa233c43486af141a236c24587350e721cb424a849911ae238446588e311a2228421186cb168e14fc29d8b4b0c1a189453a871306520c1432b8b4d881a01a25a5ca39078a2ba42264b478d96108c35788d5119e11b4388871501b2189417e81c1147213643778a198c1e0f12506c6af08ea23544348535141a238439b872b1196238c36587110e2a08a41838069036a15ac2b3840b0a062d1a506c47511aa233c4348a1911961cbc47186cb0e221c5431686251462159c2b281751419286623a88d5119e21a45a58a010e221c543168307143201a25a5c475080615ac2b281b30a02228424988d696931c84472869b0d421a8c46c88c70a6a1cdc39588cb11c62c8e1818b22968f235c24788d08f9b01fc10e80688e7f1cfc3e683b0943f1a4450f4b4584ea09cc06781cf039a1d922edc3750b9e0dc20e0c17b025906ee0dd805b0381175e2eb85db0b052d0e20b845c96830e04038837e967f1b141504b3d8c5a08dc32c4b3b834a069c4a54b3990b21f8e42387e2966f1a94179827495c30a445704b35882a11b2599c22503d92cc60478262965f1adc14347cf8f9e0ec2583c2e1160d2cb615d89389657273c16488fa96531ce44e74b278d620a1a592c2c911892c8e36587149217242c0064b2186160c340344b1f8a6a1abc38a4b1d85e6255258dc68308d92c662888423089d2c5e36886d713c92b4617c8ad095e705c415882b502ea2bca58ac56f0b112c4e16c86f296230c241434b0f85c22c3636586f296171cbc4544b09816e098a456c865115a0032583c263016e0032582c72d11c52c0e1fe856c96031b3436783c495ff1024257856c95fb1ce439b89cc95f70c14183806895f30bdc1434af783aa01a257ac23703d92bce11080688f17215c3c54af18be62bbe26d86ee95db)) (q (ReplayFast.packedGroup 6 0x1db2159c62916ae2eca156c2b30d0a0ab23a2c69d0e892fc6245849311712fbe26584cd05612f7e35086a312292f565ea8bde86cb0d0c1b24a5b924a296c4644bed8b9618a432c451b826a146a500c4a314012fae2aa81b514a62bec316871696371abc29a84a316361c525f4c0c304ed10d633884350b112f9e06c846c97cb105c21d4be3813e043a57bc287050a036c57b4be181ae042a5efc6590cb60f742f083c497bb030c0854bdb8992131c2344b858d3a2e125ecc3d707a60e725e5c30105fe01a2500c6af0a6a15ac1e9840b14022f2a5ebc6830e212f561a1834507392f4e57d85390e2d2f462aa8539066e2af611d8abc8bd71ac438b871507e61a142f5828503b218d25e7c30f062201a25e6c0df02252f2e57d871497931fac4204719806a021238bc7190cf21c5a50ec3b914392f1e1f983ed0cb12f1620b845e8c03181430089d48a2b0f0c28a4bc383ae18cc2d54bc190e601a25dfc6d7124a28025dec5ed03f52eee11f8bb9807207b239ec84f0e7a001a5dbc03b03d92ed6061845e8ec320fc3b04a99953210da5d9c6ad0c5216a25d8c37f08b61fac3e24baf8cf2183c3774bad91ca2eae16389048faf1f5c1d84ba9884611425d3c5e10cb12e8e3ad843a9743109c4bc4b9d8cfa11325b8c423093e113a59cc4fb09b12b261fc838290b70a2414382251591204640884db1066216c3734b0783c20a0a581c67905092c0634a866f0ce61b9c3f0858495af105c23c8351087a2b3c2c145778aee15e45154a49851e0b9c1228327149228c2557c66d08752a5e06480c50ec929b60e4828894d70d4454b4a438cea10ea51cc6970dce2ce421d4979913e25e40064a31819a1aac13a48458c0a2762406c3690b351f8656b88108f03227c4bc840114d626ea3a8c8470f011d0e36589d90d961f844e889ad0d9a25e420089bb14722c04341884513c6183c5b887430e9f098422747438d9610044dd87e113a225e44d68b01108a278c3078b710d221d4446182dd12aa0a5420186cd1472227c3418475095212744c689c706e21d0c35086bd10861d3c40689e708a60d2c34886810cf22b544ef85cd0b5e077c32d49e7913e25e453548458d9625e420089bb113e21145364787909a03fc3acc7590f0d211636582dd160d1da63b480568fc31b2c4d686cd12f210044dd8a39113e1a0c3f08a6b08a51f863658401137625e44d68b0107b22abc16e8b5e8fa715c42cb47518d9626b43668979080226ec51c8b010d0602f422983d9155e0b744aa86cb080226ec34189ad0d9a25e451c80bd089e12ac5cf47438d96171c4ec44018d9625e44d68b010e8626344ec889f0da21b3c36686850802122c249847b13a2230c4e38a3113ce0b843e9819f02621a144f38683001a0984375c0d90139100637586cb08021f844aa46eb8d9610044aa8743131a25e44d68b010da224ec36686850cf21bac2da85b90b86277c4f1860f07fe241415d8845173a27445188b710cb60b84116823f11ca2e8c19387b90ea21e0458188c315da02a425180f9138e033449081d914852e76365840116bf1ce44aa48458d0a19e442246eb8d9610044aa8979135a2c045ce89e30c1e1bac5d0484585ca0b9c5d346eb8d261b2c3a1898d0ba22d7c35e88450ea21ee420089550da224ec48282bb12f226b458083ff0c1e1b34342867905c21bac47286530cb6087411686390e7227445d1832715c20b945d3c921174b07641424b5f8d422d7c4e34ba3830606343e988c297432dc45cfc73913a12e763658401160f1cdc4aa44018d961d0c4c6889f12f21a1416e89e71186276434c89050802248424982930d462c1c2da85d10b9e1af44f18ba313bd2c1e36586d10d0a0b7420089d912f2227c48289e71186124c49082930d462e7c34c89ad0d9a1a0433c8b07047a08d44f186370b8617fc2d586bd173a277a583c6cb0da21a1416e840113b225e444f8b0704c6027c3a1898d13ce230c249892105262e7c4d68b0117321a0433c81ed0672293c0148039030605d418b80ff037208a43bf8b710b5619643a785f313be27ac5d04b9f83be0b7419c8a4f02ea089418b440185ba1a14365826312f2227c006808d0e8626344d68b010d9a19e45638289050e07640f181df060218e40348401173d2e8e42185ff0e9e2e864068a1e973f0ce432c81b513c61cd44e84b9d9412287a5cdc6710b092e661ea83d30ded2e563508417157f1af454c843a8e871b2c4ec85c70e8527ce34c8b950e9e210c35e86650cce1624567843c8e87123c1a886990d9625e44d68b01078e227c4bb889d13561b3455f800d1732210c3a7880d0e86163447285f313e60b8437b4b99891e1a1433c86bd17061a8c35089df1242271c0ec8b9781ca0a2255fc6cb0d0a25e444f8b0711ca123c1a88377086226b458083c712ee22744d586830cf22e5c4aa82dd157e098c461800d05261d0c04689210e9e0a245638819039207640ef89df06e61a7c2b8859b06d2271c19c846f14a612e25cbc6cb0fc30a5414888c312421a14365889f12f2279c58386d10d9e1a0c33c8261001a035c143809d02f604c23a2c6a312411d0e40687e10d322e542c480ad014a19c42b98575000e10dc3a184e10e8a1f463e883b0972b1a643f0880d171d1d6e3ad87e09727105c21b4a978ae2160a41ac571082e1a9c21e8a970fbe) (ReplayFast.packedGroup 6 0x1b343678bd089e70f2427947f9816e22b23fbc2dd05c2232a3a4c24f04c51cfe1a383490d190d763eb873f0e961efc125884706b90f2e1e58438879310ec1e4843c89e71d243fc84f28a531a4c25e87570eda1fdc3fe8529082e2ab421d83c909e5319620c811d09c212f42624c63867e0cec21e44bd883212f421d4c61887a0d643a04c5f86022d3a62ec0b71035316e2da865a8beb17d42b9858489bb106426e843a98b30b843794c55939631544e04c5789c210ea61cc9451871315620b848c8033006c00c80fa98a70e042c48c5195761f1a627c8150b1131362f08634989702340754c49832a063446d4c479222002c4154c458fd61df2246c48d0152139c21d4c4381321a32620c5a90b5e089c31b4773843a18d2291c5710b35147e28f852314f515e60f985790ee51d9e20d80c50ecd30fe47a89010c1e2f5261ec00b0fe130ee20d843a9873002c4044c378bfe1712614c8211613094c5844bd580161f725e8c00b11592ef60058a8c9673002c5b44af3946220c4172851d0e292b7e0f8876495b30d4c21c4ab78f4e1f5422f4ab19562231415d88c895630af416388e88d4b1a941394a598d5a18bc2d449ed8d06113a4bac965132e22243b24971881e15b24b6c40f0cb525ae317857d0be1259e45684870ffd258e41084991159257e4f689bd090e22e24adc8c3093626324acc95914b222ba4acc483093622da49fc93f1172126c4c1493f89321254457490b88d611b4359837291df09541848ade910700dc206808490ff02d4375487987ba0f6422948618db620f415848578dae2ada428c5730fcd213e33f8ad8908f15d43f3483f8d0611422d6c5ad0cf616c241ec12b077d20ee005882490730d0c2294771860a1dc2238c92b08e120de3498af29067017c55848318d562ef2006c8970019208644588209037226c40d482b90de242a404c87710112096441895e8fff221c3ff47f591261fd23f8c88f0fe11f7643687dc8fb31b3c59c45db87de176a1e2c87f07891ece43e87b2868b009c1a2437587de0dd21b8c3ef06e10dce1f7837286db21fc3ec433d87ce0cf21b5c3e706d50cf619e836c86d70cf41b543c590f20f12005c00b078900364b8800c9043259c006481b92ea0032404c93f00191ffe4b1800c8feb25b400647f192d600323eec8ef00191f664ad800c8f67256400643bf877e00321a2c34500190d1e1a3800c876b0ed40064343868600321a4c34900191d2e3d9874a87631ffc1d840578ffe015a3b1c7ff0ec5001e41580068f3720fc3cd4779907e1de23e0c83f0f811f3e42887ce8e8321443a04757909e1d5a3dec84f1049071e3de81c681171ef404540158f7a00523cfc7bd0f3d1e4642387908f1f215c3c7476b90ae1daa3d6c8570f591d1e40487468fab20243f847cb90121f2a3b7c8330edd1f2641988308f2f20cc40d479590661f222efc8610bbd131643084c48ee721843b9476790c21d9a33bc83b0ced1e4e41e86768f2320e433b478f906e19da2efc8210bbd13163fa84c488431f7421043cf8fb20f3a1d8c7d50761071e3cb81c68eeb1e540e347738f1e071a3b7c793038d1dae3c881c681171dd404547678ee6022a02bc76f00ad1d5e3b380568ea71dac02b40158eae00523a3c7530029001e3a380068e971d2c0034b458d4e2d125e1c3f117a12e565e38bd4952f006c54b48358d3220d25c7c699171d2ae63498ab88aef0d042bb4ad78d322b5a579c47b17292ac60328af287470e8c5584a0f8032283a5dec47d185110d633084348b8b1a642e2443f8d2610fa30ec6a90c392eee2e88bba97071ab45e14aff83662bfa52dc92b14b52ce62128b38943f16e450f4b538d262e0a2edc3450bb52ab63498aac966f091459b4ad58d222b520e8c01d03a1074e00e81d288430cfc210462187d618821aec33b06b914b61f4852c8a530fa4294452b87d214aa1adc33b06b500ce00c803280630064018436d803e0db21b5c01f06d50fee1f283fa81a7006c06947cd87e61f325a3c3f1168d00f6010803c88270fb4209441187da1042075c02301d503be01180ee81d3008c07440ed804603b231ac3f30c69077601281dc8a870fc42a1442f868e10ba1b0c34306c10d8e1a183628c6f0fcc31b457f869215fa2a2c3f10a8915061f8854086eb0d141ba4371868a0dc231cc3f30c710dce1a283728447088c5de47818d961e020a3c14716a529860118a60986b102c0344c338ae21662618c9350b82249a617c303066d30b629a856698571acc1b785a89853105c066845c8edb1db402b47418e82001a613c849147e16323d8c7bd0f611eae43087aa959701fc5654c2590b21b9a611c6810b5530860728286983f14d460ec40909461592326c64d0e2d1f9e43087e698371b641574c1981aa10b404e4a5594aa1c6260bc47b092622da60ac6b701ce0a1a609c6850e29304614281d514a5303e26584c70e2930360118025113e1ac41464c0b8bd61c540ea8c098d0a0a12603c72b0e3a278a602c0df08d52f064958bc0980700ec08a4c0187a60f7432b4bfd8db217842f38bfd0e252ffe2e386bc97fb19fc1574a0b94161b9a5fdc2fd0e2d2fe6314865497ef123c245898297eb017402d8316951718bc3894a0187e20fb42b5492580460084545447190e62494500892e88d711ac33e847097e7030c087476d9056))) (q (q (ReplayFast.packedGroup 6 0xa2a693c0d7153529c606f86b7094229c2692c5f31425076e35a81da9a470d4424789f29a4318945694ae38d9621cc3568ae3169e0c145a64d1f8e7a1efc1ad4d1d81b6044a68dc11502e6044268cc6af08d1083e107820d0b31345e3568ae29a2b144c30786f4997b06a465e4cdb8c4615f42d54a4b925613fc5254cbd833201a2618c4090cb12d365f6887316992efe0d283389497144c5de49f986061ac4199833118261f32493c4c7181e336c38849078a6a1c42439c6290d5a1c440c0871288e3345438e893b0e5e248c39589370e5a24c4495887308e224d44938afb081e241a493c6ad0c5224ac4398713177e100c483c5cd149511c6238892d0e3a24ec39789230e5624dc3968931125621cc49389f9120e18b45298c11847a0cda483c9f90e2e27e449588730a722d3c19b81b314a6229c14989070d6228be0ea8cb093f324ac4398303060a2bec4838a530526229c2558035017a0452493c72d12621cac49b872f12461c7449d8471125a163c5178927186221cc495858f13f224bc2418cbd0d3e1af44218abb143e24ca517c87312561cb4498872b126e1cbc491871d127611c449684a9081228bc2b2856d0a72294c5a7862d17a7174432c4af3943e2b9e50486bc945f1cac49b872d12621024238892d095221cc495872f12461c7449d84f517d615ac29c8b4f0ba22e524fcc6af0a6a127451b8373081215ac5f5856488e31cbc491872b126e08f44fc871d12761cbc491872b126e1cb4498892b10e611c429c85310a6a28bc2048bed0cb2196c1ba86250c5a2ef403483d914b700e41d04a2f8a6a24bc29c892b10e628bc32c862d0e1e294c19b4a4390822d4a517c92708f632f4495887307ea103c2018afb00d22efc31687130d5a24cc49a8c3106a215c41b48c5088e327e438e893b0e5e248c39589370e5a24c4495887308e228bc2078afb15cd28be218871d12761cbc491872b126e1cb4498892b10e6292c32c865b126a0dcc312862d14a615a42b584db07ba296c5df8bbd099228bc17283030e16241c3b8869f124e123c2188cbd114e12d4054829308e62d4c06188411086291c5198a4304e928be5178b1f096911c64fc871d12761cbc491872b126e1cb44988cbd125621cc20486590cb618943168a5318ce15ac26d847107ba296c23a84af082e2efc45380a917ca28e43ef866f148e1fac57383030e16241c1498af293f31c7449d872f12461cac49b872d126224ac4398bd313f217444934bd384822d3c3258bd293f31cb4498872b126e1cbc4918c11114e06cc19c82db119213bc24783770b6a10c465e85cd126624d45358813101e1d5442c89f90cda1b9a608c71d12761cbc491872b126e1cb4608893095cf0cdc5738716982316d465e892b10e608f42e68933126a29ac55d884316a60a4c48386b10606093c6084d1591d218144994d138eb203f23c1ca3f0f0534461b484609a1f1fec2954cff89b633fa686c53508d211ac341842b01d205f438a4d0b8cea117a684c6a9019a0da45e24d07814602ac3a04c518b0631441bf4d05946610da681c351176134063cb87e4993b147464e4c1382e605dc6094c9b849e326a67fc34b08a533f604f844e99f70d2c2c14c1398260a1a5abc6ad0c522d5c2d94cf9813e11421ebc3d706c929b608a808d01dd090e1218a6c99ef105c22d4cf586fe165c40b87c499e7108c2264cf180520e0a677c0bb04c533b655d858899d719c42cb4ce98afa1a32673c2570689339627d844e99c719c42c54ce1901615c466fc8170b2d087632d8653043a18e266ec6cf09f61bca66dc3050c6933660d48cd784760ce266ac4170876116c669ca330fd933463aa87a6999f160c666cacf086d332e0bb854499931d6c07c4c4588ba311407c4cc7831e03e2662c7d51039330e2f086ee9983113c1eb8360997f2ba41b04c9d993a1c4265ec691126532ee345844e8f231e4442c4cb992460b0c475421f843e07ea65bc259024a0ac264bca31192e20c25b1c23f16c530466088336996b0d4434c857109221a9c1b48ad715561f7c3f288170f2a165c31e837e99670b1c4814cb1849e0a1257cc25515f132be0b980e8995b10241d34cab86c2113261ac09701dd2db62b3856d0a7230d241fc83f07ae27b20edcbcb050a0a1c0ed8b6c9953107420f8a2a994f1f4429387528ecb032c0638764994b091c12487409947033424382790f4e291c3ea884108ba198435e4ca18a6a28da64fc6310e25327630c859699370b6c1314c998b0619c421b4c978faa1e9a64ac8c516121f72555c47d15552f9623e8be485e304640c2813e85df0bc41778752992727444c689c70812128c2b64c9193060dbc4de4c8f816e2092646c24b0aea1e3a640c24d08361e3a63bc245019231da466c6250da61c42433c7d10aea2902411c867119a29ea305c53519010ec630583b11045322e24d897e964f0c0c5934c8985b62312643c8db016e2082642c2531055006600c8c6314f5320e4cd8969111a29ea640c4a30acd31fe214868c98fb1ac438a4c5f8672317c1994c7b8c52277263cc5690812262a63bc2f104e931d6358824f06060a12639c6b1049e0c0c1434c719352002c40d483b932220ea637cc390c1e2542636c4030ad131ae4d2800b001930f64ea899d0c1e30f2634c6a11685319e204856897a3030c14348479166) (ReplayFast.packedGroup 6 0x26b26d2c2851b4a0a0a6f3c0bb0e9134be1f883f30d961ac438d40678da2019a4d2c0d7051101961f983ed00ca26946978652970f1adc5c34de58a160b6437b4de385ae1bc2033c25100ce0ef40fd82ae9bc30b5c1314d2f80ca26941f683f303d2195a686c453089e0e5c1b04c9b847a195a613c35115a91a9612286a497af0b7437b4bc7817e326a5c4c2dd01821d22598c3ef07e20fcc34d869d0d3e1a8c35089ad134224444ca87171bc22f5c340827f0b652b6e2478351184e1af2374c0c308e519a63578d0c87770fc41f983ba8c2f15c41b48adb1ae90eee181871680cb269403281e303be2f1a032c3bd076618544d2866907760ef461e8b310c2e1ba403289108dd31ba430b89451a5e093c5c482629a5f1ac469746e98c2e25143748065122234bc6f0c6b11a8101964a2806700ca0fc41f9826506261c5c697c7251359293e421897d9576287a30bc617134217cc1f683f3150208f42da85d105ba25f434286790d96293c1318d2f17130a24046836c92fb25f42b886f309b6293c5c4867f049e35046974b898d22098c04f858506da204c5508a6f0eaa22cc4c8849b17112cc616b86d104a20ad4598836c8cd3019c1de81fa8c2f173430b42798e42277a138c2790cd209c26efc417019a117a6eeca0915a9376e3688a769bb31bc41ee86f28d4b0bcc3524515877214526ebc25104c514661dc85189bab13ec2868c469877028c61d4dd38a1610043794dd18d0a350a6e7c65907aa19526e6c37308e5372e53386bc9b930d442478a2c9b8f08f419a4dc58c1a1bda416c6250e2d015e02b882c9b870ce4199824115f537063028dbf86a234226dec23d0671306e2f38c1a85f30be41584dbb8c1a311a6dcc60d0de12f9e2158be68ef71db43bd80d29b2f14d425285668f431e8413a4d939612206a6bdc74309f61bba6bcc0350215213e33c884e924f1b544934ca38526328a3b3c6b10ecd1b6e05186da825700240954a73884629ca69bc025004e16b230bc3ef07e616b2308c6110772185a1aec33b06b914a61f485289a3f1ab46bc4d098d2e35ea31fc5bf0c7d33ae3538db8909f19fc4274ca78676364a516c6991459249e1e1892693e31aac4f84ca38d56328a3b2c01b0ec92db61f48ca6940328045b64c658d92319228fc3e90a3d219e3538cea8cc7198c4334cb5801234da654c33b1a3d0cfe19f8ca891a716fc65a482391a6208a42dcd6f10b5304e23c8d088ecf0c4460942b38d5a0aca2bcc24b0af11b6e124876682571b6c0954d758b7635d26b6c6b11ad9241e357890697231adc5c84c6988f631a243fc42b10fd20ce02d883296731adc59c4c8f8d6e365a5eac0bf191d1fe605d87f892d71b4c4b54a598afa296247ac8f517a92ef64958bbc8723009c1c845db804e176a1bac02706e90dce01383729acb19e433d8221045217c2430c2db10c11ea62778d648f2728c43d4879294d70d4433c86f10de617cc26d8ccd14d534062b88699082e0da423c83510b36340421e4db988f20da420b86990ae216ec1a885891016204c3f587cb0eaa117c1c0843d018600a404f81109b6f346c0774db58bf21882663c22f14f512060668481198d36ce16b86f29b63016c01a8daf81de044a6a4c9ad001625e2430cb0912f109662b885bb0b0904ae0958259078621846a482b4909f213c17cc2b505f207ea6d6c5bf06d233ae3f5881719d6117a6d5c351087936a617b82550509369e2f98cfa9b4b1adc69a438f88e60e3c2364da39b3a33645e54a799ade29e21b8c02706e1368602e803d1589367e5e58c1500d136761988333046a32f26cdc0a90911148e2dd85228bbf07d42ef4d998afe1a32532ca650e7d365e21580e508e520362dd857110193656134859a9b270d3c1aa8a2a9b230a240be82849b1f19ac3368cce9b1b09142b886a9039a07cc2cd876b1031362e22f87d50ced362619c8331060a32f26c3c41709de02a451c4d8581ea11826c1c0e51035360605c881a9aff1f544094d7d8afe29726bdc6e710b21f8c4078c989af32ecc314837108c61c426bbc4f909b135d634c8a6a9ae71c4c38881810a8118fe1a886990ae229ac4058c51102e18fc2cb4d71884e0d1a660ccc108a135be0118025051135b60ea830f050935ae05c800c9ad317a43464d67884e02342294d658d8628e26b1c1d9051134d604a8d349ac303845754d5f87b2196a6aeca6f12f1356e16d8c288bfb17f447e4d598fe202dc46e4d578da2094416b82b09aab2c244154d5389b61bca6a8c3a11a9f0f641b24d4d86b2283a6a5c44f089a02e41a14d49844207ea6a3c40d0cb5351617b83309a870c1431687128b6f15c42db85849a6f095c5e58d3700d135061f983f10e2134fe2f086389a7b15c42db85989a7711f44a44d3986ca0e7269bc0e1050d34d60bc80ea83ef1f440fb875294e712745394d338a621b5438a4b9789de2f9259cc257172d2b36340873e87230e441b848d591aa2ce22e2cccd0b890a0e56682828b631acc2e7836f0b6134c649d82c511c934be0328067062d31fe36a86af18fd2f5e1f783f107e61abc5eb84729a5b0b041514a3b877e1ffc1a280230d5e28ea695c3c500160d1c1a287ff0a6a1abc2398469094a03a2548c4a9152134a61818330945b10f4338858290cf19a43398a2c8ae715cc433428b847608d45e5806901b6)) (q (ReplayFast.packedGroup 6 0x11e40574eab90862aec61b4ea98766160a753c3510b0d34062dd8d008fc31f8450f4ea5882e11ec21d4ba58d6a2e92751c0d70fb91dee129881a8037006c3bd4c9585720b241658c949d4310ac072846c9b07093c35b8d83050d30a61708c2889e713cc5574e9f8de61b444744aaf8cba2aba74ec60f0ded084610885989d37144c27f8c3896271b445894e7d8da20b6473e4e998de6376474c413d8f16010409e4e9997de145a74bc49917e222d274ac60512093a4e55089789d2318346a44d9584a620826c5c3690b7615c43c78d8b10323652672caa110411d2e2128ce488431d2c2104e6f817a37c4737842719813a3e6f88e6e8b1b00242c64e8d86c233ca745caa116d1338e40787e319c610da744c0d910351f4e2dc87d29d0f2a844124e859542202233bc7550ced390e16c8e428b1b02cc21580d9022200ec48545878b0e197c2c64e8395aa253a73fc2af1cfe0ad215fc903057e23a2740c7df086d39fe0bd812e9cfb1bcc6ec86f109fe38fe306883a9bf313ec6fc4de184a21b4471f8de09cf7006c00e82709cf309446f04e43824e390a73bc00b12ad39d647e835111e137765a983511bb939664ef86b503b239645bd4e739cd625e2738cdf11cd639ba6f8c03b004202f46f84e6f817a0444011834706861142736c5d107452e2e34c8b8a9cd702cc06b81109cd333b44214e679686399a54dca9b0689399e230836912fd39962e8840d07492af627d8abc9cc713542174e618d6e037c088810f00f2216a673c68b19ce2e4272fc4e711c939761a885889cb702cc4bc4e5981ae25e2729ce53173e255272bc8270c41395606b88209ca71c8c392894a9ca302cc4104e4f8e821e640e84e4d8b72275a725c6930d2226ca70dc68f0d22275a501c5c1140520e61a38838834700d40d1810a832f065c70d4ded97d637b41414ccd8ae20d4466685889c931bc43798dd9139a183427f8da29c8f0da44684e458036007c2304e0980423822721c4ff02b5390605988089c7f02cc39f4e3989f614342208e390d1a0f1400583489c7b0d142394e3b8da21bc2083c1d90d6a17342d78689051236440838e169c731b346744b19817e2c6271bc0b90e7d38d61c08b41006138a671487149c67252439c89bc9c63143470f4e2f99ce29c2594c72f165138b6397873713c138ae2068bec95d7036c575428b83b20a2a612c4ef18492a2e3698a8a9c5314fc0344e278dae32da712c1af033a01a203bc07702b1388e36a853b0e2138860eb80689c3f002c4564e1d821e045406e803500d1386e0d180689c33002c3f84e17935227ea70ac6531c27020c32a4e1180d2265460a4e0f9ade26544884e0d85ca186428e87169c1722dc35388bc9c1300dc0344e0783b20c0c6048714984718a46114c8b8926322a611c5cd1845176e2d985db0b5537a627a8de89c0b1734701c6290b59308e61189069c0318bc2be85b29bff1b2c4fc4dfd8d3e1a844e04dfb8d12076467385ae9bf314346d1436d86da27542e389889bef0c2412a828c86db17242e1898480cf10c4033836c9beb17cc2c14df38da6189438d4ded83aa01a26f5c42b0d1937a6280849d00160d1451b4d418da635026f3c16102b20b440994ddb894615aa6e1c00b0ffd368e00588209b3f0f1400583429b3b18a45694d8980161fd26a0c62f15a534f63148906962309545884d2f881234ae31485cb0ca532fe2e58bb2997b1b5c12a868c98df25443068c6e996b008c013846e98bf265438a87130a7e2fee316806893f327e45694a0187e628025f5c023004a0a0a5e7c74314ed2f2e4d8850b11ad2dde263871096c7272c3548916969f1b2c3884b4d8c5216aa598c6d318e12af62868c3880cb019455e4b2180ca362257dc0651b850a2e032828a95ef01946ce4ae380ca34aa568c06519692b2e0328d9e94a701946d14a0580ca2d324ffc065197926b60328ae283b701940ed49a980ca2d8a4d0c06518bd002e032800a933b01945e5499980ca2b2a4cac065179d26460328b20928b019457d492b80ca2faa488c06515ed216e032885a916701945a7477980ca28123bbc06514a51dc60328ad08c3701943b8406980ca01a21f9c06513fd0fc648486a9129d055e0ab8161099a04ca1f6c2d91bb50eee65f844c81a71de4069436d9372238c28784fd18e1019e28884fb0a1a2352032cb3100ca37ac1f689910d26019c032836d1166124c35e87210e6e0a4c4d68945077624421b6c0650e6e0db21f6c3ed00ca1cd44cc436d86da25121f6cded135201941f683f10a0615a43908737135a1d0c4a28b770eed0ef61708de680cf0194033873712890ece1a583a080cf21045238ded13520fc41f9806705ca0ef44d686cb17f60c0c6a0892b12221abc122899507660fbe1498a30877b1c8403243b386da22ca033c06707de19e46f689a90de2019431d83bd0766184a1f7cded05ba26a2033c3ef1bda26a449582d300cd0fbe30d89111082291c03283ef07e20fcc1228de906da22cc1498a3104ea265406184730d061c6c39089ac86db37b44d482dd15420db230dc0651bda26a469789ad1be6268430d8841102e32c40e48d3d133937ce1f783f303b20a1434485b29be335c46604def83d604526f6c72b00c937ae2e1899c8eef0fc41f98716815f0da422d4007800e1ddc0574de987e20fcc17282f30e2e) (q (ReplayFast.packedGroup 6 0xb94781893705ae0abc6ec86f10bce184a781c0cd05ce1c94260847d082e0b947818ba3197e2ef428e882c97470b5c7758b0d01523b3c26d8ba29e2b115c35683750cfa10c4078886f118e24740548f03100213dc29884d90dde1c5c32286430c5a15a42b28171096a01a401c8d50900324744008717188e183457284db0aa63c4e41b85b516f13c0e2838bae99a71c94260840105ca1c543898d330a3a17b465f8737100132fe23e82e7019a20c446487f30eb23b3a400c91d0c4a3c7c62345ed84a2355c16b82af09a637642f68529878a3c72260c2e11ba50de63b2873706f1071651986930ed21d342948d071002092c29586c909821e3c0e282a694d318643148c3313b90de639789e119a61ac4350869308fa3c0c3408a6911c602a477a8ecf0efa1dfc3c287eb1466212c5e28aab0d7a0d9c1bc898b13ae32fc2dc89dc94d33c0c3978cd308fa0b9459487038da61b5463889e10d621a84349889b1b9a1474381853914d2030c5a187eb10821af42da89a91b9d3c0e3978cd30d4211f420b82e51e06238c5e8c18d0152093c35887150a3a2f446224f038e5e334c17280f100922ca277ac24f05ca2f42024c9e10d62226c22b843117f6016c0d5840f0e2634cc3128c710a12012477a897099a71cbc48f80cd0d421a4c23e8cd30d5a27747818f1311c53c0e397891f1c670b9c49c82e51e29334e39782e7127209440b780cd08fa0b9438a851d10621fcc3ac8ecf1e06238a3b2c76505ce0b946698f19122a38cc39b89c29c671c94358840106321c4c3128e331a66370c78fc60f0a0e2b9268ac2e11a293c666698f190ec93c6e20c843a9e330b941738f1b1e31345668a8b0d0e26303c3128f1d80161cfa78dc24f0e4a100475f4f198e4a100458f8f178e72245a789cecf0f0a212c726ce4d0d79360e4718509139d334e3b282e705ca1cbc4e28d83123d1d9639b82e50e5e1d9457e82e50e5e334c7894f1585aa389e713881a9e2705bc4e2892f05ae09445868dd90de22fbc3068dc299a70b94397876502de334c788c7391261334e39782e50e72334a765c2d71bb1334e35789cf05ae1c543898dd90a7618946d1476582de2c7c4e289c3125e0b5c6ec86f11d962c320b7c6cb0dae24e20b2c16f02c916767638cd31d5915ee53d857b0ec905ae2ce859906fa0daa0b2c16502d6311277ec9931df93c3e20b8f0d819a3112785c6d30daa31aa784c5350e2e373431480231635373620185090e2e15a431683f2963714d433c868316363732783c5d109692fee38a87130a722fea77ac4b513523bd2782c0e5165d3c0e16a8efa9e03027c75287fe9dff18144e44efd92c2221453d4efb8dae1c4c11182ae843f17b410f4ef991ca236c47088df1a7a236277bc24b03e62cfa6a6c06f184e3532775c6d10de21bcc6ec8ec11dd53bd601c80849dc3183446a42c985921f72596c6d91dc10afe15f82c916593bce23d848f13013bc61708e869ddf035c4124cef95422da46778a8c9ddb00ec41e81149db33b6437b4eeb8c1a3b0a41ec0b300191e8600488ac825f2fac1de82d71aae2a8441e87a101b604ba774c24f170d337e66f8840952f09cc13a81cf039a2a5a773c5d10ca53b962268d9f86be367a343c6871a95111e16b8e79088e1bca771cb0910493b862f382b494c3091451847d788e6298426c46098c1217ec3eb47578eae1f6c1fd4edf81722082685c0cd148e1fac6858a309dbb29bc5b44edb902e07244064dbb8c1e36ea76cc60f108d3b5e01d8cc09dab02ec0598b68803f007c00e859a82cf093c6b140898d6a0764146401b82ce022400d4d638d6a358a75fcb2f0d6e2fac072873e8bdf17bc2bf47a18da20b5c12882af1aae1e841318beb011e0f023d0c21f05050a3e14787a11d9d398e2518372879b10e41e681428137026c7314e7d9c120e7a677c2d904a233ba73dc0d716d1399e05987dc99db1a646764a6b8b7629aa707c1e31ccd00560538014999b16ec6664adb8b8e2b6a30bc6a70c2d19763588e0e89e719742794ced8b7633b25a2ce7b1689362e3538d8a94d71a6453547938d561e4a733c1d91d7d00561aa8014959b19ec5664ccd8d32333256dc69115b5338e34c8ce28ae71a9c7334341868215ca62fc6b118bd185e2dd86169b5b1a9c6d643ed87da39f2145c6b5051537ee33f8dfa9c0f1ac47034c238d5e308a680c6a71a01048612b81209d4b1a4c7524ead8d4e3ab2732c0391cc92036353880c997b1ac465e4d5585b635526bcc1af1af13a8635b8ea09d2f151c74b4df98a0637e2711c6af1c4537de3588df696231ac45884a8b8d5a2a2a700c6ad1c010f6e1ed8360990b093c64247f98ff239e2769c02301ce01a2768cca504e93b3e0c680a901f13b36059881a99932ce447c44f38cda13ca5bac6b716e92e2e248818d015233245c54ecb8ffe183427b800a9d93178c2bf4bb58be635d2121c3690fd62ed41214ec788f22e2a72ecabb1cb93b1636686cf11a93b0e27b88d49d83142c5894c5d98ba238a75fc1d503be313a574cae906c9313e32c865b0c1a18e200ac043005a0054627412181c2048404e4ced86a215c46764ebd8a0e1bba75dcaa10fb93ae6148891e9d6f00d408a4243902e15c429182430fcd3ad63ee800d0bfe287a759c5f3143d3ac62768357086d3abe33d85f0952b174454a4ead882e) (ReplayFast.packedGroup 6 0xc3421889a9149229a44c584a30ba200e450a4a698ce61a8c2498b530b82210442688170eb216641368ece949325cc4d386a30a6a124c054818d00da0a3c06182991316307c25185d1154e10a45ca42998d46124c5a98841109a291c3ac829893fb10544fe8e6308d90ece20186290b9a373c38b865313320eca14cc29901fd285632d8d4f074d27f603684150cea11cc061828e80930a5402445dd8d5e2c7c29a85dd02ea2d3c305c229062517763578b1f0a6a182c5128b4f0ad219142ee47d7885214ec3eb463f86d218fa2eec3d5082501262ee80490e72236a024c5dd00920b84392840118b213fc39b87250802376437887390f13368c30689cc8edf30f430689d48d571aac685470382ea0c4a2eec725009213042ee8b550e4a0124260886910862aec20084310e062344358876f0812174446e8b7915d21e24697865b06ea079c1d047898be6183c50f88d511be14c43148b4e8e071ac439284c110d2210c55d849308021c0c20b86a110d2210c519869311ba0d4456d8af1086d1c0e31d85470802236477c8535119a23746ba85f30e061bba3b7c535183e2334381c5071d851776392804909822d5439280490982231c351886910862aec42088170a8e1004078863b0bba236477c89070c3223742b885b90b2e0d9c33484a3184e23422eec725098221a44208a470d26124c0368417019a0fbc5d18245119116462e383511b922bc421c45778aee16642ee876e8a7b14f438a457b881214d46ed437d8ffa14aa14cc02f005a2a5a0e2c6d704a21c4438a862d13220fcc14c411f976a26fa051c30905090126716870301461cbc12782650d6203c447184930d260b5449c8903023e206c04389d70d42105c6b6889b0c762ca41f98049062226544d4840f03121af442688430f3e0df40e2822f03e208040ff85f3007e25b4279c1eb01090df655d840f191a15d435f8585053217cc4fe41c58d261a8424981890d7a210c5198841102e103c035841708ae25cc4d38899086203c40c987990ed207440658a6912ee1c1425a856a8327341c63041898b6a16e463d8a14823f38b444d8d6d138a38443588b2911360fcc29a8a3d02460a6427c8b3081471cbc47182d51206269c44c891f12e624e471687391652091435186930926238c0368725063215ec4e28417019a28c464b87a30f4e291c3d68a330faa210422f86bd0b221e4c36386c909e6028c1be8189032614ac0e287fb03e21e2408f829e86fb0c6403688e30926269c44c891f12e624e45948e2d0af627141228c970a3a28c43d387d5019a105c351845f06ce1a4c52388410d7a16d45d587850f461eb439c8725149203f4118822f06fa07144c5816308122cf4189457b923e1a8c349889b0af51c0e3978d9311c50a6614c84f91479012638180489827093c6b745918b6a0d9c2b78591176627725d5c89b1b9a1c5c15986250c5a277463883f3182613e463c49778a3a1c3c22e87eb10821af42da8a148e0b174450a45ed98ce12d42b3457b8a6a17b42bd86d50da61c1463885090246100c60e83f3133219644c582250b6a275c35e884319da308c4ee457b8bda14d4357889b0e2208a4312831307e605ec091857b18e117b63578b1f1a663c24598457b885235da1d9c3dd0ad10ba62388938853b1cbc48f42998e22189429481238a1231b2036c06d0e4a048c5d58d14824f0b846ab406d824e048c39282950e5e279420082e51a2a06340548e9905ae24ec48282e70e6e24844f1806d09b6139c4e886ef13b217cc0b2c24f0d421a4c23e8457174a277c1ba85b90ae21af456b884d108626343ac8a330812174407f8aab00520eca036c2e9052a049c20b847d0d4202a40b2818d0d261c940918977135622745f287df0fd21d643c68ecf01fe17b40a1829d023a0a64007806d008a15ec3f34e998e4a1cbc09189e508021bc43798dd90e721cdc4e889e31d2313dc7484d1582461c9468a88e49aaf1d2405b89789a2b1c94397812313ca0b846e98b9e8bdb0634054813e803702a43ac801b01fd049e09187250e5e27941728401024e17b44e34cd38be61a4c4ec8c1d131a171c54f8870997f10242b248718d26171c35e8a091b91006e054818d0eb21e34767813f028601b400d41278e4a048c49082e712761cbc4f2840105ca10c466982511aae0b5c43881271bb232fc3784cd38e4a048c49082e712761cbc4f2840105ca094416b86f31bb21bc427b8cbf9836352218ec60f11a9048e18e8122996724c417389169497236c16388fa82470c6c09147658dae0afa10fc21f050917b61278ebe86f332cc47141238eca0de409185ed1495303638986f3181e04f2525c2e50e4a1ac4350840108fa105c38a851d14962d0c18f87eb188a2104054886894971ac477a413d9bb204f437845ed8246093c1728725181a1ac420082e11ba6345457e413d8bc214a2091c7250802115c172813d0bda19fc78b82e714961cdc0914a4b8e4a10042188f1110e30b5c74c412385c231643788123126e1834525412398b213fc1708d57055e048c2a082230e2d17b6392840105ca1c5438985ed1e2e0b9c788413d8e6e334c33e87250982151c349840108fa0b9478a82e705d60bb40668f03097613dc29884d90de6045c16b8cbf119224a443888e90a5606340548ecf0ffa1dfc09e876c9e070b9c33f87250802))))) (q (q (q (ReplayFast.packedGroup 6 0x14a2069c04714921ac418c816b00be06dc06988cd0bda064e27b83c481a7292429883c50c1a29142a986ee808f29243588535163e2334023852900161a2c13e8e3c808f2c7c18483110bb900fe024872f0532278444d803f0d0a1afc36a86d302de31c402389c501a627740c987070765064e31486a1082e124c054818d0e2e147462280c30111034e39789c512e6269c44c89d70d42105c34984930152063403685710b721af4420884d1086205c3dd87591466323464083271d9e03fc0c9806f041e032c3b440478e5e1b543698c71113614d41d9872f0daa1b4c638816f11361a4c24986b104ca277434f804701a617cc1ee89d7183e16e44c586bd141235d2069c72f13ba115c4b989a71132034c26d843c808f14d44ca8b1b0e2e18b4769403f80921cbc44d89e10d26124c14c80a9008e2714350816b00b60f3401f8e2b1316275c2e38a9f1d8d00fe024818d05321ac439789e1008e271444d816b00b60f3420780a913ba0dd41c7878b0f6e3a9441b87e90b6a17043c686591316050c38780391cca00fc4b6855f01091ede05484930e5e2714207806d031a1a4c350805b079a1e2c3db841709b61384276896d0e1e200432c83270b6a372c3dc496d881e27143508693092610c407887110bda15943218079096a0e841a58aad1466210c726480180d61a844b989a7113214c44bb8c710196175466389028f6f17cc1ec89d70ae216e456b898b0ba2296a3c5c40f0e5e2714054843101e225b432b85b50e1e20dc26d8f070ac90f3644d89a8871f012439789e1008e2714350841709262f420b5c6b1132a2fea023c0490e5e25cc4d3889b11321a4c24986b104ca02a40c6813500da115c29a8b1f120e34f462f88cd06220c2430c89dd1272011c638838f09b6034c321816b109a210c3dd8a33064e082e21d8675155e082a0b5c9dd0862353c0b5420b831a01b4105416b96a6262c25180391959034e34f84930152063403683cd01a619ac0b58aae879b1a7c34984930152063403686730cea10ec0b5c7df0fd2205c3dd801b064e083c11685b512d9034e24980a9031a01b40698801064e1edc3c58a330799011e39789dd0d3e1a4c24980a9008e17cc1ee8c1f13ae262c2b885b906a2160c5678870808f0f1c39789dd0d3e01ac22b8973134e226424980a9031a01b421e84db008e034c33586c70d922abc3e887df0fd21f0440b87bb0eb2006c19380ff041a05aa023c72f12e6269c44c8693092602a40c6806d008d034e0358693092602a40c6806d1002034c19348018d26124c0c6806d045a25b42da86bd04172104105884c887b103c4ee85350d26124c0548c1f147a262c1b9807516a60f8c426884306961d645198ecf087a030c20a84728f6b2ba41d045dd89ee0e3a105c7ab0036082c150438f885234f429a8c1f09b20dcc178cc8f0259011e33a824b08761fa43dd87590f1a006c19380ff028608bc007804683ef11cc1c7837281a71ed43db87b90f561e2c3a882a105e23b3c519843b1876106406981f685331cdc02480a900da1c9424985dd17be27f42008299123a270c066828f1d9e09143bf893714660b5c6a98ea485331c940248bdf13fa100418c8a4910020a6448a8a691236345c356862910e61c4418985310442164c6234a69921e1a4c24980490152063403689190b72239c35e884d10861eec3ac8a3315760c9c76780ff155608bc3bec0cb1a990a66024818d17be27f439284011492124c05483190532345c356862910e62d3c189853104422eac2c9c60d12d50a663498493009201b414c8245126a24bc0668ecf0efa1e1452386ab109609c42c986bc85331c942008a490d26124c02480a9031a01b414780c9019a264c4b089c1053226042048a451b8613dc57289bf0be616e435e8841109a210c52387bb0eb228cc55d8273064e03fc516820d1a992916312860d16f2195c2da822d0d7a291419348018e4a01245ef89fd080202a4598891514d221bc5248c47100218344c886ef081e136c7894b318e4a10045248493009202a40c68b310d5a18a45a7853117462eae5d584171b852e8e68b860d0de20aa44b54b318e4a1004524869309262cc416b86f10de6183427b86751b8603345d14bab8a3a14c47868dc296631c942008a4909260124054818d00da0a3c066899312c2270414c8981081228546e18a6989ee36ca50ac5d116f127f63978bdf0d26124c03689c51c5a247c0668ecf0efa1e1452386ab109609c41b386bd039216d42c98e0313b91776024872506321abc29a8a1508022c7c5a7822915e229a4189817d13fa18bc2ee850709ee31aa2eec5dd15c927f618c872508022bc448e86a3163e14d43578b4f04521a4c24980a90c6a27f42f086ef09b610ec519884315c727ac35e4a69963e14d43578b4f08ae0c345988a691d962b8a598c5e11bc52bc658f85350d5e2d3c11488cd1a7a29245788703062615ec0be837308e61a2c214852895e329243578535119a2c7c22b830d15c629a627b842909b20aac3794a498c1e3af250aca150e5e278250ac049142a0a743578535119a124c054818d00da0c64351872f113624e4122828f0186292434186d508e611b463884a307660dca524c939048a25cc4d38b1f120e34f431689dd0e060a642bd898a942b0a74024872f0dae2c7c44d8991081e34f44ee89070c32) (ReplayFast.packedGroup 6 0x9dc0e481cd16ae2772036c89b0b6a167c254840900da2cf44eb81890b722bb403489dd0a0213d429c86ad119a31c22cfc98b0b8e275a2c9c24505ce0fba165c49d0a6a108c55386af196a01d44668de90596307c2b2817306e6103c7108c228a2b006c39789b8898329bc3ee437984ae3082165c49d185901b62e884090952141403642c98a821c4215ac1d91c090a660f18b38838b16d42c2416590ce202a092c1f503e6329a03ac49d194101b659e8a00803701d400d8725175a01d43928b9f00ea1c9403684c113c901d600d8075024a2ac20afc66304e901d603a812500361ce4525407580ea0494392840100360ae437986f109ee1cdc15c81bb058e3bac47041258e4a01d4200801b0572374c39c87371c9101d600d8765003601d41bc801b05962c9203ac01b00ea0afa05bc6bd140e0fba04dc50909f20f1203ac09b0036164c12882b90862071414c8125196e0ad4185899100ea14540fd407582be01d40ad409b84a2006c15c80f1013619f435786b1016e059414cc2c91035071600d80b7826a02dc1648c5c813738b4128801b086203c42cf809b0bba12d412882b91df6164c4c882990389026e15c850909f214a446686250a72154c04d86570b2626a204dc5e3165a026c34645dd8036094415c8efb0616164c1f989711321167e29a81c50b270024164889a837730fc306890082cb049465b809d061a03b2036cc9500370a5400d40498e5e279200dc72500361cbc4f284010d26124c03683190e721cdc4e889e309822764472818d0152012412781bb06ee10242e8859f02ca08b419387b90ea2299c76780c31ac6277c5c2859282cb0b5c12789d113b2130432d86590be61bb40b28c4f0d6a2e940ec8d910629059647280a913a203c402e8063045206dc0b28c928b3f29243788e910de506ee0dd898c8093006c392872f13ca1ce44e884c111ca02a40c6873713c627642008a490d26124c49087450b22263420485d10092194c37886ef0cb60b5c27b822d1276352457086230f72277c53385938b721af2024c7250e8a248439c89d109822394054873713c6100452484930c1a352427b86f305ae24ec02489c70a5e334a2c8c6930b8e1af44218a33157616421d9c4d10a890e3e267854485331c3c382428f94c61af2105c91f0d5627120b3c0a90d2e2e5a024c06d048a0334147401b852a006a023c40d16b100fe14481e30741006e39b80490036124c57e803f0f721d4476780c30416059c023420b8036124c024803f0f721d4476787391116299c57e8725165210043498299122e18a443986a3019a1af44de85b51c4626a432a8dcf0f1100fe024801b09262bf43928b29080202a40c6806d064e08b439c888b007e011c68b830f140a260c4e481bb86a2034e2e389f2807f01b4024818d0e720c9c116801b09262bf43928b29080202a409a8431007e245c68b86ad0c521a8c388851d07662b9430787891c463c3c4de40478d26011c3dc873914ce272c34f80d2808f0124349818d00da0c9c39c89cb0d3e011c2f989c90b722bca023c69f1116265c11686b104ca1c940248b2908021a4c18c813501e206ec054818d0dde136c0238309132a24c41c7884314663a94105438f8d3e1a4c5a986bd130616d46a3404789b6222c3498431008e303c4de8517106e0f4c62d429980361a4c249803f0f72299c39c8b631396034e35e85b9139100fe392804900362ca42008493015206340368327045a1ce457e8b631396245c1c786f10dde0a6426d80d3086204d41d98b630e4a100424980a9063203c435787110c5a164c01f817d05ae0c4a2c9c4db0d2610c420a84290876145c51983d31086196c21ec5b50d790ece38784c71802145a1c7c9970d2602a40c685f311f6272411785b90d7a2134421875914662aec76780ff145a03246a6429991161c942008693063204d407881bb0152063421886ef09b6011c069c9bd019a3a943ad8ece808f1abc3898715181e18b429f851700d20f4c1ef865b010a16d401487870d7900fe553847303ee12e41c5865a80371cdc14c86b1009202a439284930d2600fc20080470036270c35080d3071e0ecc26d84f7106e31ac2da862f14b21c441b3851d19a90ece02382990d6200fc069838f0036270c20b87250802012424980a9031a2b941d98711079b178430943b38d42147462280c302cd0e3e14c803f008e034c00d89c30d42105c44b87250802124c35880490152063428389d515ca0f540ec8167018631145c5851d13121c542b485cf132a083e4cc807903d9034e00d89c313b61a844d1869309260124054818d00da27544f585710d7a21044268843102e1eec3ac8a3315760c9c76780ff1556083c3be401b8e4a10043588049015204d429a8b1f0e220c44184801b0c5e034c63584f7085213640968257191e167c63f40d38e4a100458f8897132a14d42498507080a27542b284a313120db41a889f280371c942008b1f061e1ac429a871108ae1a4c24982650092276c31a869f0bc21bbc26d8ae313460634036884d0f76006c193822f1201011e392803f08020a643588a49008e345c314830f06121c44298838f03f2164a023c049026a0a6401f87250802011c524869309261ac40c6806d086203c46fe837501a6103c522838f09ee14c45728565147a1c4432184b500f21ed21c7c6b1049e)) (q (ReplayFast.packedGroup 6 0x9e613c89d285970b2c61b42fb8d9e1b346c4427984f20bec59289dd0eb62d4217dc279164a277417d875b8e461d0a17dc279164a277437882fb0c1a2d6217dcb2513ba37644fa82790d22224c6c484ff09f60bec12983be85f705ac48d88df052626d43ad857f18fe1c8c4ef414784a239e417d8147165a0be213ccb2513ba2d6c4e5827904a21b4473c82fb09fa1d946ec814709ee2cb46c44279964a272c4ee8b5b11262d8c3bb830516d62d4437b86cf0d9a3624307827896c72c944ee8b5b11260ce410d8b63060e01925b1c9cb02d60c5c0c08b6316d7141c27b8d890d9a1bc4306827984f2276a5b1cb510ad21b3c3668b991b112c965b18b2513692d8e5b188df16b6224c38e89df19b225125b1c9f5015213bc249816b12360a4c34886a316b60b945b58b630d7a21044218a47146610ec21c867506a209cc4c381c917762df639589da96d7224c2da89eb0b8e08f44c3872d139630c419c82290eed2d8e449894511dd01ee02d807b1b5d2d6e4498333066201940d089cb047a2d6639a89da8eb7151c4e08c550eb61afa58fc6910bd927d658f88bc8ef3085c0fd4239859e1d2404789f482d71de4449816b13ba0b746ff89df0e461c844e589db0472268417f8776969f0ce4199830100c905ae3bc871d0e5a1cac4ef89cb02d6276a5a6c8790c2908e6198833304721dda477c71d13bd1fd6574839e8ef3253c47789b5003622f45a68b311396093c4498d6d0cba1de401a87f514cb02cc5f048ef969a23bc5a686b11662272c4a7824f1126140c36586ef16b22d3c2f18a64969f2d3c6c44b598c1e2d5e39b89da969f1b2c3588d7c969b277c392894e967f1cb44ee4b318e72253a477c0770fea29bc21382e3162232f404a85ef11dd2c9653787f4963f2a843fa412f861204ba58dc0d704ae068c32e4afd8846224c6a5438580520e12400c2930d3e17041b4880095db2aec42a8b7c95c733fc2c341bf8d5a06fa54dc03b01be2a6c5384adf8b9a37ec5d24ad9885603642374acf86720cc40d7877095631b141518b3f0232046c56f4aab835e0ce254fc80d149a096254ac0b9198129a63698d690e250406080808d195d298e3698c9e948b1d0c5228a630a0612a4227867d08aa0d7c3458a3d13d2178438987110a721bcc2138b5105ae29a41898061107129a6254844f084e19f43458d6f1071298e2548503148a2e842274a458a061d0c5224a4b878a002c1a183470899291613086f2947b1d2c227867d0a512826229887906c1280636187e693fb1474688446388c60dc2055c0ab15b125de3618dc092db232c3068e9a900303343f586ab10ce383423042b1811e0ac23c8c7910dcd1ede20b8ccc8f6b103432c47998db21a323c5c4231a951e1e23a844f0846109c4b3477d82ee0e3a3b4c4251c3d028e35880a28ecb0b4c71d475389f638c23a8c6d516d51cce50485868e0b1ac41428bbb13291afe05484808cc7126435e45ed89362ffa2eec6ad1699167e38e89528a1f0edc1e1861289fb1b443794445876e0fce1e18614873302e4404439789061af2191c0d5063f02cc08542cb959e3b1a164c50308990afe3588c090e25082e35885cd16b505ae12786b11ade05aa0e9c24f1e09065e2e68bb2829736dc0884149922e0a444a54077817e093c358814b1ade01dc6b8845280ef02fc12782630d6235bc0a581d306be0d0c6b681971ae204842278d0d00d2127c256839909520e4c03b81d903be082c0428149151e083413f800b1be617aa03bc28903da34d403b41d3817e093c13182d502960f6c1b083b707a2065c0e94249857e32e44a9414b8d62093c0a58d6f1ae1052e165814b0a1e13f428286b1178e093c05f8135063e04840058a8f0da606fc072868d041617a438d824905910c7e358824f063e1b4c346824f1ade0d2218fc0671b461ccc61c4249888a092218dc7f505d716e43f84249817e1144165814b0a1e13f428286b1049e35bc124834300162a3c36980e50d1a082c2f487108593093c05f842708a60b240728a8f02961d22164c50f09fa002c3588427049e1b4c34685e90a0a0c4416442cb817e1d22147c17301d5092602f81210685091e741894c837f1b4c6744197817e2f1c358824f0e9235b4609814502a2065c1f98d71089e114c41c8a8f024203940df84b700fe01e41cb835f03da09fc0ec820b0bd608346f9800a841b1b5426c420b8a8213441e18d9883a71ac4127815916fe0a1c1448d6f132a077c0f0808482d708f461781b50eee05ac3428d6c831306c47128e5282df1a841b485c10b3501b6241869f0d220a3c406405784a62e940ec82b5132a2ce45dd837080230fac02b8620800f2ca428a872f12061cbc71682cb138a121c48f80cd0d4622644b9801b063203c40368e1b0d7a2104426816f148e1d641638323063603f407c8a3100220924123800682df1cbc71682cb138a121c48f80cd1136210452387eb02de060c0c6831f11c628c44f88505048a147449c8a3d05aa2644713416f909a1d643dd8841148e2714243891f019a1a8c44c897301fa03e4008816f041628c413883271da2091c10682310ebe1e640e98369006505be00880290d46226c4d382e505ce0bac1768e3302de238c050818906ee12a45078a9500d60dd43568bfa83132714066889912e6269c4c58371005e1d4c3b48a41194a) (ReplayFast.packedGroup 6 0x1894483888705b606b426d819300be210442187eb146620c4780851d02ae0bf4416413389260a4c4008a4282470b440b0805f00b2002416c815b0266048c0ae83b90099056e0ad889b0e56225c004871d12f21cbc43b886d05b22a3416186c305a2058402c83b70a6201342b48a3b02ba045c3c082e50c9a0cd23c0c193048a0a8c3d787a507de24d4432412382b6226c395889700121c744bc872f10ee0b64168816100be0f140998403024605741f087810e1e326a3c0c16102b6226c39788770e56225c1688dc682b70b64168816103260994030805f00121bdc0ad880906261c9439b8979112e20fc6e2860f0a620f120adc2d10dee056c44b8dc50c1e0f143678c5882b705840ad87210f022d4216cc2d91626226a16cc2d102c20024397871d0e5621dc4bc889705fa371a168c2e111361cbc16d887682c3018402f80590012069c0d687a11012006c392872f1526226c1708bce82b7017c02c800902b60ee41e182d1113601340b0815905b204ca168c15b07860ee402f805900121cbc43b804d1bcd056e004815b10121c943978979161e226a0adc00905a2017c02c815b009a0b6c0ab47518d5a18a43a8415b8012017c1db813305b6056a168c059130e21dc1688161009a0f844488de511be227a448c2d105fa0cd4760889b0e5622424c3c7370e5e225c44d8e431bca25c630783c489bf137c78d494f8042008c2528a88827b221c00489790a6a04f248dc0270046105420b891b110d24d60d28021004602ec085413d910e009c011800912f210043578a3b08e61c44345813c925710045a8491b8d5e11ca47fc6af0fad23be1a08584912308f444b4883813e39e22a4c831019a1522437c0bd0309064e437806111060a5c44886b100be064c18a8bea832721bc44886b1113e064c46fc71d1135064e43788910d62227c33c82dd0e42225c3918b510de23764445860d0325224e4498966917b14341e248938042008c23a847f022606cc445489190de32146b7488390de008c012805f00b201845e08df7113e002444182f70e4a2022441cbeb10dd21761148638907f28d438b475b8076037c3ad8ac71c491dde3588b22855f0bf45fe8a7484ab0bdc12a82ae820b38940828ac68eb7129c5e646db86660ce412087708bcf13ec0dd457b8d5e2514714443d881a01742e886591a7e011a17dc23d185e1ac45a48e251ba219720c2c4230942113a0b5c41713ed01d603a894f030a01d44a7857b136a006c45e816b05f6277436882d704a210f427e8dd90de213dc6c485e7154239fa2bdc16b05f6277416b84fd02d60bec4ee86d105ae13ec2868d890de20bec4ee8075129e18345ab443d82d60bec76089dc871f181456d42fb80ea1cbc4a74279886e1f9451f858682d701d44a7816b030b1ce44e5416b82d60e3c4ed416b830a17cc03a894f0e5e27740b5801b136a27a4392874282d701d44a7872f13ba06142f989d3117a0bec4da8075129e05ac39289df08022bc44e0847b04f10bee4f484ab017a20fc17d427982d6246c03a894f05221a8c39289df08022b945788a49087a105c4e0418580ea253c0b5891b126a1cbc4ee82910d4606144e58279136a006c45e89d30e4a277c200838f13b62bc452489c108f6105c21e8ae50c1a3624298857b15b6261a2bdc4af197d10f634984db09ee362421e86bd0b6a171c5bc8409130d10f64218a33086e0d444c3840914290e3e03a8737129d09e64e98075129e05ac48d872f13ba140c1738245071e02f445e82791082291c1f789c1093a2bf213cc69113ba05ac48d8075129e0a443518278871f1a4403a894f02d6246c39789dd05221a8c173824514e627041c788bd1462291c42082798bda1c9413c438f8a0612ac196ca171d1d09e65228986830b01d4598413984a62a92092c05d00c606e207dc11b0db50326064818501f101d613c82dd13ba2df413c82dd13ba224c03a88bd024a272c0d9813913821294477853501f504e609289cb00ea22f413c82cf126a0b744ee88ff05b6237c15c8893065a277c1c7843d095626d411e84ef130e120c0d986c3066e04e4449861a887b224c13c82db00ea22f409289cb036603ec29c88b3066e25142078a5512e10e3e0d984af15fe03ec29c88b3066e251438788831802013a196c27905ba1c744ee41398b6a37044e9412584f20b7459f407584f20b744ee872d139601d44e940fb8ad6103c4a2864d066d01d60b5891b05261a8c13c82cf126a0b744ee824511fe0b6c46f82b9133e224c44880fb0e3a277c09c8987024a01d209cc57b1256307a03ac6050d1e0dcc4c3849b0bda1c7442189df14661abc03a8871136903ee13c88ff05ba2774302868f02d6246c14986a3059e24d4361824505b6237c15c8375138203342438d87136a04e407d89870bda21044268a470eb20fbc07c82e50306304207dc68f0572224c254840901f61b9c26d871d1522277c0c1832d0eee03e431687851862212c21e40fb90ba21643ac8a6701f61af401485b5074904e636189c10c0a121c6c389b50d1e0a4c3518245133e224c448809f024a261c25484090272136c373871d10a6277c523892b07de15ac1728bc2827310242548a9113da113c2b28777034219f46a1838e824b029c05086050d1e1b0c2e385ed1082210c3d58abb10aa1b9c27884e302720d0415381250b05))) (q (q (ReplayFast.packedGroup 6 0x1dc600487708b5300242d44069801201a2492c48316c9246e1608ab0920f1a4c24986bc91df1c945e74839801220ac64286b10e7d0976397881b0e4a03c44bc8839052e23bc12e483990721ce441048ef80120f0400d88250e7237e241cc009115a006c4128547076a0efc1e08bbd0e5e206c6fc84fd85ae13f212ec009151a1b2c1a38b511012006c4128d4b107211d404f8bd516d20634477873f04ba1bca477c2950d621abc41587ff0b26033453e48df8ba2103452d48bd8b4615fc0ec831a8e03147438042c9801222b41a1834708ea124c4b182c91049217631683050e2d1d4655786e68e4f1c9c4bc40758ea201d22c7c58f10b910f62c7843c8ee7163c3b945ef8b1e17ba0cbc19700e906fe0df8074913f2b7c03a405780ae01d2105c20b00e9091e2c782468bbb177403a489b8b1e31320fbc58f03ed0ad615a8074912f2dbc03a48938b1e313a044c08900e922462c78ec8911f358c03a488b974a01d2083c10700e9221e71c807485170a2c03a487d8b1e37f243dc58f1c1521de715807490e7385c03a486d951601d2432ce0700e9215e6a08074907f34ac03a47a19a5e01d23c9cd9d00e90fc62c783f08bb7176c03a45b18b6201d23c0cd1f00e908762c7821c8d73163c49346b5940a01d2359cc2b00e90ace15980748d5b310403a466999b601d2326cd1700e918e643980748c6b26b403a41db83b601d2319cc9100e918be5fc80748c5725ac03a462994b201d2311cb8300e9186e5f680748ba72ecc03a45cf95ba01d20ebc1d700e916962d2807486df0dbc03a45cd8c5601d22e5c63300e916ce31780748b5f188c03a41d983b201d22d3c5a700e916b635680748b571acc03a45a98b1e186a2d1c5cd00e916862e780748aff1ad403a457d8b9601d2265c58f0c6907762c781dc878b16cc03a43758b5a01d21b9c5ab00e90c6e2d78074855f16a403a41938b1e27aa0b0c62900e905762d1807482af168403a413d8b1e15fa091c57d00e9017e2c7837480b3163c31c404d8b1e174a012c58f06e5008e4fd80748043163c35c4017848a1e4a004c19300121a8c00b889b0d1e1cbc38e872d0e5621dc4bc888b112e04f40b084db004600941e2850107a60f74412815d004220dc443894f0a6a055c48d8abe804b0abc0b0813d002e226c39588970e5a222c004871d12f21cbc43b868f009a2da40c986a30da618944838887004a016432b8553081220b4466887b05ca0bf433d8483151a17c435e82450d860b140f788410f560a8202cc009002e226c38e89790da6048a012c01711361cac44b80090e3a01644bc4023804a01d402f804d001205845a584db027a005c44d872d11161c744bc872f10ee2da427a84c7104a28ec48d847b004e2a3436182c5004220dc51c85f30635008600b889b0e5e1cb44458877001201345b480210046027c05488650366042a157c01711361cac44b872f047a21da013c251059e215a012c01711361cac44b80090e3a25e401380251c09058609e80090fba058400b889b0e56225c004871d12f2009c0128e05055d058600b889b0e56225c396888b00121c744bc872f10ee055c57f81b310f6365c0b042af855e01d218dc01711361cac44b872d11161cbc43b85b50b8221ec11e8aa8855f005c44d872b112e002438e89790d1e064c351888f00b2181457941618906221a0abc01711361cb444580090e3a25e40c98265004e11d43348966827b005c44d872b112e1cb4445872f10ee064c01080230279048e0048017113617cc39588970e5a222c38e89790e5e21dc0c98027004a00840118e010c4a01d4483888f00b2287c091813d852621940d9823d0216098419c4123910e005c44d872f10ee1a3c0c986a300122aec42188930d79005e09186cd002e055c00b81230d9a1cdc44b80618c1a1bba00bc1230d9a00240c9826500c2017c00b88090e4a1cdc4bc88970c4a183437882d7062607e47578712802f0c6c44b8123004e0094004872112f2380403a85bd02c2222c281882509b6064c35182dd119e04f415785f308f62a344478571002e0a4c43289250c7e21ea00bc193048a105c23d86930d46005c35e86c9066b1f9c420431b82460b6636682d18c1a288a0b0c12300121ce439a872310ee225c4bc815b8c1a233a091c0090246058441087390e6a21dc0ad889682c313dc28383c482b70024091815b104a009401082d1078a13dc26584c710421c8c245897912360584376888f047a07b432185cd0ba21c4403a8a6b10f501660048058802f1a4c004804d16d2064c351887d002e1af441b8843014a02b45198abb086e0d5c47741618012048c27b816085a3002409183dd0a0e05864108723119e25e20aec5b51701056e27d88bc8247048c44f87210e4a225c43b8b5105ba1b3c4b886f682471b2c09188970e6e055e5a8887682471b2c026819304ca018402f80090136202439c888b161a292416b83c5025a0c4c2988d330cfa136204dc6cb16a10136004804d10421ce443b872312f21cb444d82df0e861cd444b8c590136183453a409b89fe144c1e240598b6a0c6c3148d36809b064c3518027004a0024091809b0a16141444d88250d1e1cbc38e887712f224d470087a10526124c026831b0d790136091850900b2026c285889b0e5e21dc004871d12f21cac44b8505104a24d43d0804d0da6) (ReplayFast.packedGroup 6 0x1b7412786b106060a1411e8d6d13b620840f18c2f15a229a40408b4d0cb5222602b872b13990e3672888fb00ae27243028add00ae2b2418c8afd1296136c4448475071a045459d88db09de26c44cbc9db089d222656e8afd1296136c5668ac9143629f448b86a300ae1a3c4cb88890e561b844e6823d13be2bdc49882db048a236c27784f11362276c2298185089e0d2c4de8afb0f0212b440588131576260c3d588170f96210c492880d06d2099c0e7837f16820a8c08c875695fb2b345648859101e2bfc50f8afc940309145004b07835e3ada50dc5b50b72171c2e18983139a00ec11e81ed10ee075c49a8a1b00d12bfe42c880f15922b3450f878180ae1cac4e6823d0dba168c0b089750c5e373c49a86150bca178c43b878095fb015c39589cd047a2bdc2d1816112ea196449a832b00fa045257dc4db00ae1a3c39589cd047a2bdc16d88db09de26c44ed84a1095a114c1b889830696171c2c1856f0ae2065a57bc99f066206bc49a49df859e277a4a5c0570d1e1b9c56f86c30e561cbc49889cd12962bc611e89de9593015c36e8ac895bf015c34786e70d861cbc49882cf1295162e42a8abb00ae1a3c4ed8451089e0d2c26d86e70cd6162a56ecacd11f6015c36e82b905860b34595893111b6252c36b82fd196e2082567c4a11cdd2b36535805694fb015c36e8a7d15932ca44a54ab1916630ba53ece5500ae093c5938a6b8e3a2742522c24f158e35e44e08967160e042a51ec24f111d27be0ec8bbb12ce227a4e7c2150c4125d60b080570e5e2594436894b0daa08f46e78da292cb16b40b087128f1318bc6e786148beb1c5c36987728aeb13bc6e043938de2376430941fd83020cca0c3ca4502930674459412582c21c4202bc12512961cdc09280570bea245c729894b139e339416b8cb302922724410826111f624c415c839311b627340fe818708ea0e3408881151a3603640de89ef00be39921c6c4751be200ec5fb89b083fb27343658a730b4619340b086390c1e28941898971044a2cf40f68375071a10420c3c2450d461a4404385b90d7a21044218a47157609cc13a8ad5039e073406181fd0306061c0c8810b12ea00ec1aa898283fb091435186910b721af44208a4704e607340e7884315762b542b88585109a1eec3d58087064e15d411881fd13620a7c1ac811912e917d602b8ce504b6208413089cf024a252c06b888f1ca61b2c358865d16f600d40ef81e30216020439b89cd16f2196c09e860f0d1a10b400543939852273a02bc057024a1cdc4a5412b8b460dd202bc125129622e400d89b1139e2afc16b89db00ae245c6598125129622e400d89b11dbe273c1708c4911f60b5c49882b9139a0a54410825b13921c944e88743025615d453985a302c218e40df860f0f121bb44b88a3d141a388c32c8393096d15d634882450d4616e435e8841109a210c52387ab0f762aec13a8327143e030c0fe8139022e0a7a095c125129622e400d89b1139e11d449f895f133217443578df90dda29f202bc12512962734410857500ae04aa2bac24f139e04944a588b9003626c44e6882113b604ac36586b10d1a04f444883c30c4a294c14c8d7282571c944e84125939e0b7455f89b1159a321c09a8ce517e222e42ba89cd047a2884198812502ea01a403c8081139217d4129808d0256272c439843d1c1e260c59c8289137a105c535412b80d2273411e8331122e0a4c4b285a30cb62a04307878902c204ac18b496583ba37745dd89828beb273c16e8acd19ca321c09a8abf018115d64e485750bfe23ea2bac9cf05ba2ac448b86a311720a4c34885c31592210c55d8a33157e26c45f88acd190e027c516835906ae22244b28997104217d42c280870ce215d462b8a2a959b273c16e8acb9b2a098a564c8b9120e26c455fca6f10412ac64e782dd13961c844e8453d926a14f40344aa99bf23b92552c6cd024616bc2f84a9b8b4608f430685af0ca92a4e77b891a952300d40894a8b92ce2442544c9c1022529c654d802514e129f63128a5294e71b2c2d68a5b82c2168c5294a598b6a16e42d68a538e261c4432a8e150302251410d894f062529262da85b90c5d29164b5833105fe2702521c89f006a259a51dc967066d0bee18182fa946b036c1414a0581b601a24ffc0cd166d27ee1b486a7178a35fc6ba49f98be6180446789e0805f00bc56449f79612003210cc333043205cc03f806893eb2a8400649eb84761c624f4ca6f001900260048b4e8eb700243ad41058012041236dc0090db515ee004857a85f7002417d4239801208e20c4c00903111e2e004878a80af002402b470580121c124efc009159d083e004820e8d0f002434349dd80122b324edc0091ae1041e004810693a700246f049cb801237fa145c009051527060048e24936b002470e4873801221ca4d6c00913f126a60048e3680cb002403249a180122c824cfc00915f526760048af6933300246a5478180121e024cac009159526460048a528d6b002435a4987801227fa31ac0090c69076e00481da92e300244d4473f80121cfa4b5c00913410d0e0048342869300241a443bf80120efa1e0c00907810d1e0048346876b00241da490b8012242a4b3c0091339258e0048998929f00244ca49458012264249ac0091289244600489108f9b00243e648b3801222ca493c009168d)) (q (ReplayFast.packedGroup 6 0x15c464140f58a7201d44c986a7075e0eb41d4805500a6014407a87ef0f2e26f207ac3e500ea17044c9848307ce24c43e2837f06960e0c42086a707d202bc23089750cc222c407a8888952701d435383af075a0ea402a805300a226f64a58c8292eb01d44c986a707d20f9c0578cf7082a263c05e8a0c92631a9c1f487eb102e24c40574075875e0eb41d4805500a6014403a897b137a26ac36585ad1542268c0b0871112ea12542418a1b8a6a3bf24bac9bd13562a844d186cb0b5a05843888a1b05ba250c4ba89a58e7214d24bac07512f626f44d58aa113461b2c2d681610e2218e454988b107ce0f944c986a113361a442e38975131e02f44d284150ce228341a58c510be61bbc6bd85410a05283650684510a8212aa4d2c07512f62a4c4588993137a26ac55089a30d42266c2e38975131e02f434886cb0b5a0584388863914360b744a183e907ce0f945d8845b06961fac50688410a821af42558503134a113a4bac3e907ce0f944ba4aa194360b7454bc73712852a4e50d82dd12862a4c39b89a2952701d450d82dd1286006c4c780f1137a26ac2d686cb02c2296c38886ed0c1e18344d884250a7614c425b83ba943726f44d586cb00ea25ec1f383e51bb21bc437985f309b627244c7848f0d26266c2e3835106fe31443e386711a09272628184fb0e6a26c430689a2937b26f403a897b07ce0f9434e86910b8e1c844d187250e46250c16e8a1b14ea1af442587cb06fe0d444c785031b8a1bcc37b86cf139129d66de81b3034206d445888b305260cc44b3890e943711d424d848f1162263c0d9850309a126f61d783ad075201540298051190501ee05c825c80eb01ec03a8942934b1a2c148890f111e035c1a348578e7212a203dc2dd134a286c4c7807b0e42268c2be8409137a29f4411c6cf1362141c74e407b8d260b741d783ad07520154029805107d20f9c4d5840114ea2d442d68a7d09b6142c2f0886d10ae208c3888935121e154429a85550d46264c23d8cd5015222c4550807b067129f63798dd914d713dc4d84a438a6a1c42268c2dd16a215b42b384d10d9a2e644d84a1b8ad6284e28186f293d71a4464149d180d222cc2e686588aef12bc0d9856c800b00142bb49cd85822a4a121c6a7048520063548a96890b121440048db8d4e236a4c1c01d1c9d249634a8aec892f12a4554402f892e00ba057c6a7015d2226353892480db16ec03647a18ba222220d7c1af13d515ae2548982831301740c445478a062f2a258c547096112e62a384b88967151c25941b98a8e06e20dec5470379145e2a38516896f151c25b44118a8e10422a1c5470a8515062a38540804f15ac01345698ad2009a2b3c567004d15962b280268adb15b401341b18362009a0dac1b5004d066e0cd8026833f067c01341a18342009a297c52f004d13e627c802689ef13dc01344f589ea009a2afc55f004d06ce0d980268ab31564013449d893a009a252c4a5004d128e2518026895f12bc01345578aae009a2b0c561004d15762ae80268ac7158c0134405880a009a207c40f004d156e2ad80268817102c01344098812009a2aac555004d154e2a980268a6f14dc01345398a72009a299c533004d14c629880268a6b14d401344038806009a280c501004d142628480268a0f141c01343fd87fa009a282c505004d069e0d38026835706ac013450b8a16009a2a8c551004d12ae25580268a07140c01341ad835a009a254c4a9004d01d64d280270e4a1cdc4d589a30f4201d430689c98c1e26c24dec5af16e526c600587b2934b1ce44a187230e6a26ac31a89a293071a0c36686cf155123ee47d88b092eb105c681495f87d60f9c1f285710b760d4467a494b8ae216ec3c0493f8fd6205c22d89318ce21e0248bc781198a116a47dc01b131d236e3c48bc9124922e638e89a6911308f45db487789362d923c4c483015d1e061f383eb0b2d18ce2d687148a7b290c011422b8daa14f20f7c7ab148e091413982a1039207bc115451981ae2c421c6c2571349015e36e8077000d009e56480270f02222402b86dd0e3a27440b085ad047a168c3348788804f009c49887810c66027c1c688b90a3226c4249888900ae1a3c47d88db122e1c7412289d1047a168c643862f0be61d443d1887691b71e040ec48218afe36a2013c63300ae2084047802714d521de02b88890f02168c1c688b90392076448b86a3052609cc38e82e512ea27423c0c0570d1e23ec4e486050b7215c45098877126227242dc8781111208f434f838d117214644d889070526351448b487791f6015c16186c30c6614644d8868f1392181450f8c87101e30923c0c2610c651d4642a8a33059a13bc3a846339ab6236c5658057059e24c43618519136213bc47d82cd071a22e424988891392181456f8d8710b2203c6718a1f06960d442d186331306237c38e89d1126a0aca28cc51911b60b6c55f451980ae23ec77f85188b1711a438b802502c1146609a838d1172015c36e8edf0e3a27442c5847512be24fc24d84870f0e108c357851908a2367c6ca8bdb18fe04f4319458b80ae23ec16680570e3a274443b884310aa2aec4e48edf0d1e276c55f858b15be1e0426d85b90ae233ec22948779392015c38e89d111120e3445c868f1296245c35182930d7a17b42da85b9130608f44ba88771269252e76f888900ae) (q (ReplayFast.packedGroup 6 0x241a30dc5350ac90e264e483891345134649385648713266c1c4897b00ea269c268872d081113464cd838912f615f403a88b91356186c0ef89710bba1a0431c43eb8a721c5a1f2c36f09460e721c4c075134e03d44c7869707ce0f9424785c706a20dfc3e38a3315762e3c2c384350dca10da07ac0f506bf01d439689a683fb16e43c040f581ea266c03a81fd0b6a13442e385b9134625ec204835f0b5e19644b8853912e90d7e1af8409095203d41f5865912e208dc29983891b3e0e9a1f5c35f081212a407a85cd07120e9c6cf84c7099e26621c4c4a901ea00e41c4806912be05dc4d885010ad90d7e20484a901ea39941ce83a506be07942e685af00d214cc4d841e58cb207941ba41fd81ea01d44d381fd0a6a252a0fec9c9134603d434d899b00ea0fa41f3899303fa11d425584a908c622c44bd87c5122e1f1403a89a70d2a1af438e829311f507f64c989c9134603d434d8075134e266c34a83eb12f60dc4241882303fa1af4397871d128626ac53a82b9059e23cc49486050d86219442986e709b61a1c0cb486587d20f9c3f58a6b08c2219445849eb8366043a1f5c075134e0fac487c72f12851e062b8878087d727244d180f50d3601d44cd83eb07ce243c2b88597103a1f5445c89ab0a7222cc4f588b1017a06cc08a8337006e24d24f5c3e907ce121c23080c3019a286a487c9c9134603d434d8075134e266c34a857d13d622c42438a6b10821af414989ef121d29ae243807507d20f9c3f584611172030c06689ab143731cc48749eb881202f40d9810f0ada05fc27a88b31729272603a872b134d257e26384cf089924c603a88b88d370ebc1d683a900aa014c028869d0d42286c4d540f5933603d44988075075e0eb41d4805500a6014445c89ab0d3625ec41180251dfa108c68c48238b7215c434f8781103a1f543e58075134e0fa41f383e509061cbc23083830f8a250c0618029116206cc089469b80ea22e44d58823126224fc2048565004e13d44d886250e2e258c5e940f580ea269c4118931127e03d42be84090aca009c27a89b1172a16bc4b18717129503d64118931127e0ebc1d683a900aa014c02880f50d361a7435089ab1dfa23340b08e23136103d64bd899b1262208c49f83af075a0ea402a805300a203d477e85ab12be3a324bac8b91355257e4118931127e01d44d384f5136223344a5c71d135524fe20185010ac903d649888230b8e01d44d381fd01ea1cbc38e88b1128626ac0d98161004e1c5c22dc40f126907f624183e907ce0f94420884b0fd61f2c22d837f082a07f2498c82300ea0fa41f38475093a12ac2548993116225ec1b886a113361f1407a891790821fac23088b9019a23ee4d582b5121d03d63508075134e1a3c2f6872f0e3a0a4c4a180f513551f162e386a100ea269c34783e907ce0f9449f894b0f8a210440e83830bda1f546c241fd869607f2432c1b3017a2fca411c075134e198639589a289a3170c4cd41fd88a202e43d940f590ca243a041c5670102159203ac1fd128603d404184d1134601d43308725135619c63578535119901d60fe894301ea020c03a85350e4a26aa030c4970ad6018203ac0f509a2268c33881fd010601d42b3856501021024012846b02e6208c2118b19089e02f40db482381ea13444d186710aca10244bd80750d3e0ebc1d683a900aa014c028898f0cbf123c32f467183fa250c07a8083094a127447d466181ea141c53544d1952e07f60fe84d10e42268a268c0f505ba134436688228b7b141c37b44d181ea0b746dc8a7c83fb03d416e808313561d0c467853514fa178454140f5810601d439c894305ba1c8c39a89ab0e86268c35788cf01ea37646a1823d133e18342bd81dd066226c410786431c4503d64a182dd1359020e04180f50e72250a07ac0f5131e020c16e872313561d0c4678b0d1bb2272207ac3e707d201d44c986a7010611fc67b87ef0f2e0ebc1d683a900aa014c028893100ea0ebc1d683a900aa014c0288660810701d44c986a7075e0eb41d4805500a601441f483e701ea07f44a182dd010622c424384d1131e33dc3f787eb0f2e21042de89a314ea241c330c5b9190516f603a83af075a0ea402a805300a216f449844d185ba140c5a886f70d9a1b3c3a189b10e42183c4d1408380ea1a9c1d783ad075201540298051010611d425784ab0cc1020e03a81fd12860b740d983330672086c35383e907ce134401384db0a06020c4c780690d2611ec0be8be319a919864bd898f0cbf257c64141fd80ea1a9c1f483e703fa263c00d841708f622c422d87ef0f2e1cdc4d18a9312f610244ba84af0aca009c27b819f154107f60fe865e865b140c19685648cbf140c2b287250e6e26ac3a189a315ca0cb62048645077619f438841fd80ea0ebc1d683a900aa014c0288475095212ac4bd88b10b820a5449f884113d6222207ac0f5135607f4392894283fb03d416e832d0de60ecc0bb81fc865b13dc2aa81fd0a8903d6298853900ea264c35383e907ce03d44bd8aa1065a19c432f8661122d24fe35383e907ce24fa196c47508f6121c4c788b10a060cb2338c6cb00ea1a9c1f483e712ea206440e8abb0faa33dc22d898f082a19c425485030dde11346d3899a954301d42da85bd0b72268c3b78971137b102432d497580ea0ebc1d683a900aa014c02889318f02) (ReplayFast.packedGroup 6 0x251c2f0858f0dfe27320c8c23f087905a60b487d7032205a23ebc739128d1ca61278aea82d3001c4bf89b1081205a44a3872513761ca40cf81b100d21dde2e88b3c8e5305a44a3872f02d2251c39289bb1362001c4bf8409095e009c2b684c71372141c50a883a8973086c10b8eaf14c505a64d8800712fe12bc20481b30ada009c26380a38ba208f45ca40079362028c4d78007128e08f40b48931097212940d983370eee009c20789350e511dde29a87298e3a26ea25cc007128e05a40c8c72d126105a645a8007128e26c431d819102d226e416e846f90a61b34367894b0b7a20ea0b4c16912260a4c34f89b30d2217b44218abb106623da0c8c72d02d2244c45a82930d3e26cc34885ed1082291c0038947136208f42dc857111ee25744dc82dd14423b8c19888d705ca1b640ba8015125a06e4122806b0e99001e0b48913014626bc1bb8025136626c431d88f705221ca445a80071372064425c846f0e72214a394c0a3135e1c944dd86af06ee009439c84a515b2209238fc56707a6009a25cc2910d3e1a442f6884d0f76210452385b90ae2257415c82e105ae235c496818d002a09141738ae104621d32237c3190e861b343948864832326e439289bb0e861abc57287d71295001e36e871f000e26ea0b4c169128e028c4d78377004a06444dd89a5191e20920c8c77902d3028c4d786b706ee00944d8816913761c744dc82dd0e92061c50d84b9104a0234049846e82d3093c59380e7116634a461782dd13721cb429a81b510ba2652051c377136615c434888f7090606441278a2f13761ac40518947164e0c0c0618cb1039205bc40e87d50ae614743bb89b90c0a2a7a051c191145e26ec12789b3136218ec47b80a3052a22d432e823f006a1ce439781b1081e26e40428743077a013c30785070ddd028e4dd86b106d2120c1bb85b90ae21a7c348888100da22240e4884101460a2414287ab0fd6205c49680c305ca253c2cb82bb0ae6117c03582130cea19b415182a102d207d40084a2f8ef20644391871d143726c44dc898f85ba0eb64b583ad13991bfe16e871d137106464d98913032226ec39289470dfe22d438e89308dff0da424183770b721a7c3488293019a17b442087eb0d56219c37f8572832326cc4898369090616e42b8869111ee28bc4c78889108221344218a47090a1eec55d88b51436251c39789b91d0e0b5c496819114d70d542c441918d3e257415d824505ce1cbc13a89b901a23bc42bd88d7032208c45704a1b93661a4450d88f6931f244c4d985b9136223dc148829304d2251c45a823d12622bdc30282db0e5a06cc19b8935081e06bc0278a1f07c2202c4c78656945f26cc2b8869111ee01b40b78291052620644a388b51576286e49888338c0a09623bcc725128d1b664dc86d10eca051c5a842ad84a20cc41998065106605c436c87790559272616782fd139926f619589c8936326c44db89bd136e0b7439589b89393098408a49b1936227244e68a1b14570c1c49a8065036a0ce250dc9b70e4226ea507c967036a00224e8c11b023a1db24e6c3310666068403249c9936e26f639b894693631cd44db49ab860e01924d3c09b119e37644d1c61313370f0c28b43158b9a058418a49938a6a11a24c7c61910cd186e23a861a8b0b1a442c28a1f0ade14aa30dce970c3525ee0d081b500d125d623a8487191612644d7840912bf14bc2b2494b8c1e38fa429c9b70de21bcc6ec860d10a5250e2bf838c926326e416e8e86925310241d246278806103c034883b0c4e183432a491b881e009a1f6c3ed11ad245e20785631475243e2e889bc91f71abc29a871491e714e438788b992e21962458c5470de5219627b85070711214e27b883a806f037c0d9811319ce00dc4b38b86904702f4660480189a6150a3fec4090afa128c1b787ef07ca15b45ec83648fdf06d40d089d08fa3046c050813e8f870b6c584452b849e15fc346433d815203344188bc5019214ac19e87c30ff904962d681248f9f061450b814a8f67017402c865680a301444e6479780a2246a002c0510009182602886088edb0144515475780a21d5a3a6c05110010d060288340867f014419f42ef80a20bba339c05114f50d76028835c876301441d8401980a20062330c0510f9d197e028874c8beb01443b6459580a21f422bdc051168914fe0288a0e89af016c20285690ada12942a244d5891e1af21f4c5370ad10f9e201856c875f0a4c41b43ad836a259a1d4c6790d0a2a2a1c4c7251871061e0c3896a86bf19cc136816e846b102c1cf41fd89aa135c34640f58fd6291c35184930d26105c06687e708be165413b40e39146006c47540758476019411a853f0bea15ea02ac2dd119e0cc4199823d046a249c44d871680a30d7c0284053834201a2028c3890d3e0f9c1f480f5131e01d44c9847b19ee0ebc028805507520eb402981fd0fdd01d603a80e30a6a25d2071c389075e014402a83a9075a014c07a898f0d3e038c32f897a81c701d44d3890f094601d43c080e3126a25d20fec79703fa320a071c4a30f0201d44d380dd126226ac35787150e2e1ecc341846d01c601a4316866081bb128c01d81b302260cdc06e80648f671ecc251893113561c5434186d30daa11b44d880e907fa068401347b389463a843d947c5932a259c5174781881606d4013469b9082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44449082910d7a210c55d86b50c9a18a2088c4e50222049c4c6815113ca09e44aa80491376123c4ec85c706a2198c44e8e590d6e15c44e383690e6e169c40c87ed0f8e20342cb8ead178a2d041bf821302da1d5c1d580108b4f01244dd81110d6e271c20b8127131a05444f28e590db2239424789d906a21a645198abb086e19346ba43a386d215c41a886991082210c42587eb102e2aec3e58ead178a20342cb8d7516820dfc0b682130bae18f400841278f2a00ec0888e930092049c2d083a30b4e07b41308d1b12e220ca093c767007604447398020822301244dd811108f6271c093898d0ecf396c3b34111824e263408887e5147e1e5441984e5120a1de401d89d9009226ec40e834b0b0e18144f2840115d10446093898d007604441a587d709ca2074419c9e3180e1cdc4f2827912a920762e88409074d1f5e093898d0f2b12bc272c4e50e5a2792272c27916bd0446093898d13b201244dd869902221de425784a709ca271c4f284170db2397c21b4779807616d44ec85b90b86278c37f8e5b1a3604540c480688dff075c57a44e5895e129c2728b93138d0ef612781d91b2221ca088c127131a00ec33189d9009226ec34c86ff022223943bc8abb10861af43ca895505221cbc49083bd13c91e5616d81a5177e25e419180648ef3161c4ec4111824e263437f89d90b0e049c4c6880b0fd6396c01d866313b201244dd86990ece271c20b843709de139c4f284af04f204444aa80c30e6e2f144f183671cd91d9e01d87668dff00ec4ec804913761a6437f88e50c9a10dc21c8417013e271c3b3c4a7022203644bc46ff93b2241430289e50db30b84749464d8be601244dd84db09de279420086ee824f01244dd89d906a2171c247812710862aec32689e508021ad42f98aef0c511ad62e38ea68c9b210c55d8049137627642e38351120a18142c34127809226ec24789d90b8e049c4aa827913ca301c396823d0366277c19c893b05720b6c48286c30aea239213cc2dd1d25049e33189d90b8e01244dd8699091e1af439787370e720a444f289e31242049c12788e5120a09e472c86b50802276432684db0dde183c3068d49027a29444bc464d86a20ddc34c80251aea204c3aa864c8d6b1004247835106ee1a642f986ef09b6141c27b8d490a2a188c012864d886e105420b8b91138d188e3f28a3f184d14562d181d90cd109e639b872f13ca123c1a886990a2a188c13c84370bf21f7c3f287eb102e1e5432646638d3e1a843a281d9138e093c5ba464d93c6123c2e3835106ee1a6444e86bd0e720a442528921138e0dc4083857106d23ab44068b410b2e2f140b68213002118a634c843594662aec21b84350871189e5198abb193109e624785c706a21a6413c8623882e271c39c84a48a2b10044f1848f0b8e0d441bb8699113a136c27084e709da12944e383710dde1a842f9851510321fb43e388430d7a0a4449081070ae20da430b89fb1d5a31445a0859702da084c3ab45158b8e0d4434c8a3315762ab4237c583015a02941a041519d26054447282db0e5e25520a8ce93057201244dd848f13b2171c1a8869909de24142ba86051b1d012605e89db08de25540248cc10e7212aa024c46f12aa25e474980bd00762a1425680d5142e04540a88189037a140c024446f9d2602f44ed82dd13ca068c4c6803b017a276c74982dd13ca068c4c684ad022a1cb40d941a386ee330439684aa824302cc06b8a448163035c05881a3024201a221ec5030ddd10362e0888906d2337a1f5c77307d601921f6c1ab00d10aee27f8c5880a7128c02940e186020384141422b8a620492003c22b000e1cbc4a3400784561b7400389b10b4608f438e89bb0b5a05843178dcf0c2a178c2f288cd0c52188c35a83710e5a14d2115c22b116a0aec4dd87251262251a15dc2bb1372001c4d883ed05ba1f5a15dc9b9000e26c431d82bb081a214a15dc9b10e861b343678725129620ec4a382dd0b7908ae4dc89b1057608ac4d880071372103620689bb05ba1de2206c5a30d96193409286390a6223cc4b88626857703c415d87d687db1b2c58681250de2131c4a542bb9362001c2d189b9047a0b7437f8a210662017402d807901021b64439865902c20c5a115c63b08dd065627b8507107505a60d08537004d014e20485350f0221740298026800f05a445a843d032a0aec4a380070526244c1278c2f060635b43b3805500d226e439681b4800f0aec4a3819502d2001c4bf89b104561034204872d0dfd08ae15d8947032a10f44d8800712fe17440b488b5136616e434f86910cb61ddc2f98a4f0cc61af423a8487135e14d4357861b0f0208ac5ca42bb8e7210f437c8169116a0a5428a8743032a26c4003897f0ba226cc2dc85710d3e1a4431d8409121e214c32c894b0dda0b5c30c85310aca25d449684a30d7a26bc4208a47102e164c2cc89130392093c3824195887a1be40b488b5000e25fc4d985b90d3e1a444d8863b11ee08b44b8823d128e0a5428a87430576065439c84090a72214c16b892d07da1af442687bb064e2b841728c7d12250fb623a8487004e26bc4b188fa832b060c0ca818d081214e42a3856885770aec16383ed125910f64d889bb087a08f43bc443d93761c8c21e46ff93720b745108ee3066205d40dc443d9362001c4bf89bb0ba21024392890f0cb2) (ReplayFast.packedGroup 6 0x13434981db0d3e1ffc20b87dd0fe20bac2b882fb1016002415c82cf05ba0b6c546881b16d2181436184ef16021f9a17dc7f11d6a309c3d08956816b07540ef89c1106607544e088450011013602680b505f5036e1808a34816b111c25580b503b60f0406d823d04761dcc00683a915a61c9a06dc44709562b144e0889d0602036c197884584c2211244ec0b503b629c4441c3bf0e46220c4bc4447958a27044298d1d00ca01a40f6827f169101360268447104b12b47384447809a17444db8735009a06cc777853c809b013417dc121104901360ed80b5088e25e417d804c91071ac418182fb18160cdc2a081b2888f1c8c223488194aa15b2439c34f0c0e314205ac0d7016a2112430c7230955214e5638a88908b2b1c4e0810a906709fc19b482192ce09841974797809e1c620f0c1e1006a259c14146379dee1e5a29ec03b095e044a145c4c70a81076e145853d03b215fc0ed805d049e222c0908b7506060f041a486370bb5076e12781da9023127421186af13251ff60d8819f00d11fe639284008f2b1abc25288fb0e22020c3ca85668faf102c034414d829a06da3e2c7110e2a1e564a7894504521c0a3c5c50709ee31aa3bfc1b10816009a319c5690ace12bc209460b8e4a278c7168743063216b4319860b0e2118ce39287430c66278a3bcc5690ace102425a47678a8a15a23abc4ab0acd1d3e25484090ad91d161db84030ad206042a246f58cc61bd445080cd052621a44208a47166e23244218a330e460b5c36886f309b6151c4418ea48deb1bd439288ca8e6712ac2818a168deb198c374c2dd1d151b662578c028d830d442e387328d6b06cc25580bd13b6175c54a8b688cc71c7447142b18812194a048c091056109ae33a826b08b9193616b82dd124518f667788a10ff2229a2ebc03b095a04522d3c2e113c1138e0d98336888f12ac73843b581720ed212ac72304b108e66aa88c6824f0764410411184a637aa024c12713ca1d0c08880491186006c4dd87390e6e140c4f186ef0c1e18346a4842512f2071605c899908a612a41b041278e5e04464aa8111024e0b6c4c8412792aa044409389e5038a0b3c11c86790e922be404689788473044412782f7059e01245b082551b4a075411c412791ca2554088824f0092230c09382dd13762e244ec87490802024c046888f088e138c4e386b70d1a224409e86f50772266a271c6990802255416e8417091a1f9451f8eb30de1111e16e8259941e27320e2c95511ca24ec698872d0d861cac4f18259038a271a13cc6b70f8907160e28279131a24144ec85c70aea26ec211849d152a25e212cc93b0e56278c3968905108a1b0c0e28279131a08f434786dd0222012446186a11b0e26ec6ae897904c227642138cc10b8e245c12c844510f235241b085e508a620442c242598cb6195c2d1861906d2338412c4279847a1b74088824f0092230c2e889ef0812243c32c85f30bc2163c02c833103aa0a14130867d0d6e18544e388791b0e26ea0e2c0491186124c4dd8d5d04c207120a8c49d0f15044608889bb02a2357413c82dd13c909e64828845009204444dd815104f2301c0e2823d0d1e248446182930e8a1cb422386bd0b6a138c27a89d90b8e263425484e588122e52271c9db0092230c22784a9131a17b44ec444792420124461829302a204444dd8d5d059e24ec13c8c07038a1cb411e89db0d861a3c12282b910c2239444e8841109a210c52387591576215437384db09c613c4229844f0696127425489c7131a03341f782e5066e060c4ec80f90b8e029c05083410b050716461847512b612640e283e588120eae27a80a284f304444f389ba838b11d4243844f0846271a0a8c955022226ec39789e5038a054439c8502838b04444ed89ba82a325540a8872f13ca1d0c08889bb0e9e1bca0a8c1111376071449d872f02a1071602488c3124204444dd8739093a271c254898d05261d142c98a4710822c7c4ec415193ca2c5c223412785ba3572088c0491186124c4ec80491186006c4aa843112421a640938351131a05444f28745052607143f6877f1086044439686bd11ca301c2dc82790ffa21644e387e302cd0716093835102a227944c6872b13c6071451980491186006c4aa843110c223940b389c70e5a1ff20e2cabb02a2279474a8a1e82a31a6402488c300362554200815110860eaa0a8c0491186006c4aa886111ca02a42008b5109b60b7437885f3024e0d641ab8699113a28cc55d8c3b1e360d040e280491186006c4aa86990802049c1a8898d16a2136c43088e5015228cc5f289c7075621343ac8921052610ec20a8abb05ba1bc42f98dd9069610c450f85ab06de054425183e50aa611a20a8c517031e131c37480f8824f0124461801b12aa049c4f2840102a2210c34c83ab85ba37645a886f110c2248402488c305261d1435e85c30b72278c54d823d1a92288419884f7067b05d40a38bf50371049e39681511086044447281270fc621643bf87ed0092230c13cc4ef0d32006c4aa843112420a4c3a286bd0bda301c2da85b9131a08f420487fd0fde243c4e383390be60cf415c86c10dcd054651981278092230c093811111c9049e00d8955015210e426d84ef12562792088c0491186006c43089548093276402489bb0d32198c093898d06a2171c247815113ca09e436c895511ca)) (q (ReplayFast.packedGroup 6 0x210c483871d0e5a1cac2da890512021304478840909d50dae38e890506d617f4480436b8bee23b42ca80f101c617cc31d823d07620dac2d1862e86d700dc47386a305261a3c07880e3047a292435e884315760dac2e88c2711e10dae2b8803711ce1a8c149868f0d7a210c55d884d0eb2210440b87eb01e2038c11e87c10caa196c30c8597184e00dc473829311e20dac2048549106d17de30188fc89d72a7432d44c18b6a240401b88e705261a8c43b8a9d0c5d0f2e2fb88fc80ef13ac1e540378f3200dc482807709821c7416e890289831cc441940378e6201dc3588303049e32c4593821905ba240c01b88a30e5209663958900806f01dc181824f164e1ac465882191912130416e890309de02a447e825911e200dc260835108721f9451f8c2703b11ca618187288e6301dc39189050606093c593882106f2240c3988901047a1e8212cc25900ee1f741278b27108b1c8c48247dd84b201dc3ee808d06f21772410c08d0fb90de616e874884b301dc1bc8303120a259c20582ff12f6096425187810ada131c39080a312010de612c86b706f21f7212cc82104b21e643f684c111f201dc18c824f05ba240c38e872b120a240459380c318d2147442e8a9d06c920ce03b880112021cac390890313962412410c8f91042228c12c8a33098201dc64482dd02ce240a412c7211209200619988010661096612c80769043002403b4037898201dc23a8493091600da10cc219066120060d088b28e53138c39488b28f43093c39687a0898301dc47b84c105ba240c3cc824f06321c74395872d120a2a743d0cd6d06c91e6603b8303120a0bfc39187210e3a25ec480890305ba25aa152c1d90b420a923c3c06506c91d6e42e897b0ad11cee3698d20820b1b2c082843c8e4f072461981d88b371274679452b837610f20e8c5970b36084c0e841058a6206ea03bc8eb00ee19ba03dc9db08a501de47580770d96128203bc10511ee276c475810511ee01ec03b84a18e4a241203bc8f10e4e093c358868d0ade128403b852b1352221c47e84530d22171c1a5873b114612dc14a85ed108610f455d8df48e77093c4ee81d9128501de358873b114602f439487dd00ee0e3239dc4a101e209fc25b86b1049e1c164d48cc084ff093c358827e894323c425086b1049e26a412787dd1ac201dc59c44a1849e1ac4346856f0e4e14ac4d484a1110e23f445184530d22171c14a87050bd91c9e34f86a111f2108c295873909391c161a58e6880f723ac08288f7104a01ec39345e78d962c342f386f080f7228c14a824f00f6276c47e87dd03c21cec382875b0932140c3c3475b8b721af44218abb15aa0d2c42b84508e0b0764382473b8d3e1a840ec8cc880f701ec45147058e4a1cdc4828705120112c62548996820b23ac07184b10e4a2414394873b0eb61ce425781048eb723ac39289050d62038c1c687dc8e7723ac0718725120a093c3588ea3050d12c60718431049e23ac05884570e4a24146b6865d006a3aec3ee82611cd6035c25887fd02151c9e475866f8e5e240a01bc47b091e228c47c803711e114ae4cc850d09f623d4091852a8c6f048c3cc462b93b633022eec72d1205150e12288e88a33188c6cd44d38de21bbc1e884f70a0e23d21ddc4fb0d9e10941dd44bd89f62d9a223c50307750f46376886d145218aa1e4c4ab13d50f1602180410753091431b436592f60cda197c19112cd0c7e2af833685f711f43028d8684ff1a34448843c80ef109c03b824f0d621b2c73c868d027a0f0c098813904fe29a20bcc17909b10bae43c81c4854b0c044b3806517710a7e2588cea8207174408142838a6213dc2b441e18d2223f20edc5dd02c215f41b883c4820b09fc11280691c1204120a9c1b1006a021408a888102a615b2090c68b0cfa2442084c3c9097a19846874103807612bc49440df823a046433940db853e19bc15240b181b6037c35b8103094e02c401281d916f502c605880db0e4a037c35b810908e62694024410981b61adc345868308561cfa081c0db0d6e040c5c88ad9068d040e06d8121020639840848e6b0689048667380da8207040c06d80df022600ec01a8ce716ea07540ec80690302009460241058362044a081cee901b502c606d86b701be0024127888f16f62cbc72081d51cc2129c01288091cc2129406f842b01620274647817b09a62004588813081b7040c06d86b1020a0e341a1410582060d0c08180db04ae197401a810507a20f64004894903c6077c32d81211cd6270c39d84ae820b0d8469383648207040c0f180db0d620412081c10303b6048609080db0cba016c0f089c312e200d435887ff01ae146473580b31636042c0d880810962196c547889103fa04c20f0c0350e6a1ffc0d88a648243036c358812083b7095c3ff41038206270c0048737129104860ec8105871a1ffa081c0db049e197438288df00be076206dc00912921c944e340b5806a01a2026c95704ae00244a0804d006a1974392898c809b255c06b825700122504392898d0cba1ce40d8831e801300240f381e1020600d451d400983b602d406d80090eb6037c35b8b751672009442982830d1611cc2528303077e150a004c0b501b60194004885301ae220c00481b3022a214c06b81db00be02d406d8065009a0d0c3ff87f119d6255c1cf840b104100260908105016a) (ReplayFast.packedGroup 6 0xeae0ed840f020a23c41b58903075614ac45183b101c623ac478803711ce19c4369893511f225942fe83c88757076c207810511e2038c475836b1206154c38e8905126a20b20edc10511e2038c475836b1206076c1d983ab004e25ec42e83b08767038c475836b120615243ad83b08757041447883ab1146127447c836b12060f244208a470e3a241436983cb07650dae28186de83b700dc47381050756228c14988f106d612742a888f9019a076c420826a879300dc47382930d461a3c2f688fc84d700dc47382930d461b7c47e8e1b0bd9076e47c851d0b0200dc47386a3148e1fac4f8846105ca09ac1b4827703921b7c481871d120a16b44b2868103b50dae01b88e7020a0eac451829311e21a8c47e86910bda2104523836b0ada140c28084f5120623d438e890509a61b4c47c84850767150c4b2436b806e239c1d588a305261a8c47e869111e217b442080e311d606d42aa86df12061c741b5890511f224d424282b28757038c4758037017a12ac0d983c9004e05fc4118427084603ba082c1051202177420480e311d61e641f283ab1202102407188eb0e9e15940d0897b0f5224141d98b510bcd1ea648084090eed0f9608289010bba10243cc842309a624141f285650a5e01842f3c71d12050f9608289010f32177407183e511d517760828723120a177407185e711d51e6608280e311d612a439189050f32240c2f3c2dd0bcd1e6639684a88eaf0b3c1564105820a20922a1c03711ce0a4c07188eb05ca0bf42a18a30820b180c07188eb05ba1b2c08244df92f6159c2b685390fad134e29a8671127e137c2b2445b91f6116c4b242ed8846127422742bd8916034a0f0c2ed04e901ee05f807a820b1cd450940e38e5e240c07188e905ae0af2071c73701c6240439789030e721c943a18905024a14c40dd84d281c700dc47381050e5e240c3dc8a6705221a8c39c87370e4a1d0c480890503c223f42dc86bd08ea1d5c0dd84f70a620cb407188f68eaf11d421e88f708f6123c47c88f10a6a23ec204890f0cdf258c01345d7817a175a082c1050cdd12862048026820b1ce4082822d0942136c27b85070a0623d439289050eae1cdc48081bb0c4a102432b475791ee00dc473829111e2123c349803711ce1a8c47e8e750b8e10d635e84351085128625087370d96240447e8ae5037614c407188f70dbe0cb425488f081c704942dc86910df200dc473829106321a8c43580e30f2a23e402f847b0d7a0e8c08188f0820b00dc47382e705221cbc48187390e6e1c943a18901120a041447b82bd05720c9c0c187570f3206ec3774799920a23f418c80e30d261d0c01b88e705221a8c43585310506159c0928795081211d42dc88f904b223c23abc8f70d2600dc473829109ee141c37688f509a619c431288f9082e1d5c46687170cf628a42f847578a0e13dc47a851d0aa6236c5b985d111e10af639789030e4a241439b87430e722c3427b81bb0de1041601b88e705ce0a443cc82bd0e720c9c281873703060634082875711451e663658431118a1ce417088b08e6316e45738ad48e3716cc38d46e38f860d0a36fc6df11d20b5c74f46df8a56228c01b88e705261a8c47e86910bda210452386df11f218bc0a846df806e239c14980cd0b262cdc36f89048bfb1214420452b8a5624042fe86038e56240a2fec5fd120a180c36fc09b11d5180e2958737120117f61bb86028a5702f42fe83770a5618be391890501361ce4475452b8c7612ac4f683bb0a55180e39185f68bfb240c39683770bef12ac737436b8e5a1c741b585648b17108c4114581890623e4211849b114611d41bb88228a93140426fc4f511e9130624780d2856705842d18717056614d41b8445b890a23e21e5c03711ce127425588f9090a228a1b5c5351209034e2a488fd0632034c04f803711ce1cb438e872b120a240454e83cb139223a412286c3098202a445181b308b61b641b544c1918a32244d0445b920a23f4069809f0d1e00dc47386a310d606cc57b84e30db2322449a88f11cea13bc2078b071a1212942f988f90cb6105c2d18d8b04b30e8c44440d38e5a034c12c432380ca079c19143cb857227244e688e9126a0b1466c88c481a7034c1d8c71d1209034e01b88e70d460ec447c84170a92034c0c1897b03662174451851d05263c32069c549047a0ec447c841701a60cdc19c82fd057232243d488e8876315243388535006e239c11e805310ba25ec1d88293066e228c49a84a5081e054a1d8c8f1047a1a3c01b88e70d460ec435e8b530b6a05847118dcf11e90ec647880d3006e239c3518843146621c447e40d38bfa0f2c38e80d286d7171c47840d38e5a2414260845b01a61b8c55740d391da1a3c48284c108b6137c03b83b112020dac45180d311d213ac2a4c72f11d513ae0d982cf133d034e26085f301a600dc473824512021a3c3518409107e16e42b8872f0d7a23ac42080530fce105c47c40d391e239d406944c192020dac45185f3006e239c14888eb153a27240d9890f066e23a449a82450d86103c32d815311fa39d42d184a5106a23e222dca3310861f7c480836b11461a3c01b88e70d461cbc35e86df11d606cc4cf82cf11d2091426087e7082a105c47c84a50d5e14d4029802708b6162a260c58111f90dae2f9868f006e239c351801b05260f2c1b584df1466))) (q (q (ReplayFast.packedGroup 6 0x4941e8863b03822294358820b0e2a22bc4a784a9094601e402f8d508a87183c3068e1f0a621b2c31d840f0c8a1c4438b86b1126a22940e088a887a30f442a1860d15c9150e1e8863b0a861ac45d78ae5161a229470f864f038214c43ad88a88a871b2c1e885430e22190c572454387a214c470f84858c1e2b921e8c5d1115e0f4410588a487a316d428188b5057e183433888b70ba222bc46788a90d4211e436586f910c60a4424286f107a20e8c45d4485916a1a4c46186cb0a8622bc20484850b6a1af460b861b0ce20afa2a1cb53075512164618409107e1a4c365865b090a305c35e85b91175121629a88fb094619ba0e0c8bf063222ec348860d0c1e387c37685f311521c9446186cb05221a8c39c8531038204942dc8a4f0a850706306860f1c3e22d421288bb0d221bb436586a30a62049419687d90ae212a424288af081a0b8416b81c50c32070438b45438d7a2d4c23a825f115d14ae1d384a300bd0afe27b85428417082c15f88c10d9614ac4548739117615241a888b5087a1834307876904fd152635882bf118214ac454873911761b2c1bb820b004a1524306860f006e387c000853109ee0aec45b871509fa323c21481c104191526572803709ee141c0008e1f0ce222da295c6b106061cec2958e1f181e026a295c60f119d0afe1bb820b004a1ac4397872d11520c0c39d82bf0e2a217434186d512f6387c201875b004e140425a847301ce2ac215fc53911660ad618182b5057e07541b242b58c5a0d92105c2b50d02082a15ac2b511821e4c58542b586ee14ac1b882b48a87141c70f452b82c2388c2a1860d0a55150e36583aa8a57183c70f4527915a1b2c08845238c1a183c1c445218952266228fc39904c5144e25185350f01144634f87d28473102411c44ff8a6a1e5225fc50d15c911de252858a883b13e419043fb882e0334518847d156d0f9620485768707002c1a2434f803622ea19dc16106e90c9645b801b135d0c8619085071b050c86638850b11a9097e204856484731ff401342338812257c030422f8a0633cc3578535146e08561c3856484031a9c1b487eb102e327475641ff8a721e1a0e8c94f0e29072e10d871282af11dc21b414f919e0b7404d83dd02ae16b40a782630d12094c1a283c10ba6184a0abc2dd00da1b2c4d68055126a0c140ee820e829f0b7412f806d0136053c36589ad119e0f7460689a90e7e24d41828093036a083c0ee868d0a2e055c5bb41c3806208e2057c0af0e56238a057c3190fee18ec39088e50d96026c4678dd91dba01b40578331126a268c0da40af80ca143c28b81a080db0ccc4d5833880630a4c37488a0803b272c024400f8fd610743f384bf015d00061b484830ae21a7c34885c7003a00041f683fb18a61cc44058815001e0a4440b879f03a220342cb87370f36084c3928321105207fc10385d90c4100761b484830ae21a7c34885c707f61624398880b102a204c1488295102e1e7c3e583e51c6a20342cb873703861d740e58725064208043de8db4802308bc1198369090615c434f86910b8e0fec19d834f06aa085439283250d7a01b420688411086212c00e87eb15761f2c50f83830bf213fc31080110062209c065852708b5032e1b480af08c21074065867289ff17e41a7833b0ebe1d8422d8b6d083a02ba1fdc4830d3e1a441928730842b08bc11984830e7215c434f86910b8e0d3c1fd87db0f7a1c9419286bd081a210c10a862089a710f436686cf07121d0a00fc5711082205c00f87250745130616b8a12891b127451b4485916a127445b445b8bf2181c33043ed8d22171c5354215957617e450f4211842a08421f2c1d11c6a1d8c3ce43cb8ae2007c29185970426147c3108011104e148433043c98b8e0d4431443b38d621abc48a43b18c7216b40b086551166294a1d5c6390b5a05842d18a5b00ca19521c9c2c10d8a34b477b89d086d710642708436867b0d442478623087109ae0cd83ec83b7384c208407b85c209ac0ed833d00f6250219ec26b0a2229dc05f86830d9a1b3c6cf8452857b1c8c46141db83b609ae4a382df1dc5076e17081da80f71444371807a83b729dc28883770d0602fc50486f6820b1c4438983070a81038e11d877081a71a040918392806f038c475810511ee00dc48182bd01a6124c45181b3098223c473386d8806f076c01b88fc83b70414135836b01c6076c4754037820a23dc01b88e704d60a4c1b583ab118a02a41d880f101c623ac16e86a30be60ecc2e185b9120206ec31a823d0d9e2884379833d06610ece3498907108628cc55d8b9b09190ec601b88e70d4623c473a85c715710eae1b580e311d60b741d584ff0a2623d436686f10e6a06ea1d5c62f06d723dc01b88e70526038c47582dd0d4623f41b585f307562b6c47843ab91ee038c47582dd11fa0dac2f983ab006e239c2d089cd05ca0ec40af85c312022a7420487ef1441057e24982930d46241c4208a4702bd0ec601b88e70186033447c84a30b9e10ac1a343ab806e239c14986a30b72293c483436b8b7a1bdc37884f70d9a23d2135c0e311d60b7475d88a283b7233c42241058bba041447880e311d6076c480826b0c060b7428186cd0de509ae2a486df0c05076e08288f101c623ac01b88e706d6240c0ed8403081e0eac2a488f50a56228c38e826b120a210449a86d508b5) (ReplayFast.packedGroup 6 0x301c4e4895080db003403689e10e5e254416789df01c60ab2036c00d05ae27d202ac413004d0036006805500da18841f5400d80ea247408d82570019046e0368075123a07fc4f1811b06f21c744f0411b9ad6015203ac0551ad601b402a862113c200dc30089d50d1e057c35189db00ea26241b681a3117e0a4c2f6884315762b8c492407580aa01b426589db0c42278401b860113aa24dc361868f02be12a44cc845109b613d46cf86e710b2203c50f81bf0b11015e252856680ab015408d88bf0526015c47089b70152124c0c9815f00da01d4351893713aa06ec4c4814f13c21b0c277871d13c616b401b860105f628e44e1841506de128c4c9414f80ea168402a811b117e0a4c02b88e1136e02a42498193126e0914351806d058a0b740a782f3080210e45a886810cf21b34356836706de0fec4e144398d26136c3c581230bc21acc4e18be519a20fba200c6f10dee1b343c541bb80ae238405484930d2617b41a88843146621c421c85f309b613bc5eb89e08237064c0af806d126e046c4f086c3107a046c4f081b3136e1b6401b8989091e015c47089d506da15d20c9c06d00ea01544db848b0e460fac0a7c9e30d46015c47084010236053c45f85a101520a4c4ea85911311057e223893680eb01d44f1872300ea278c02a86a3136e1a4c036851302be22fc149871d13c21b3416e89d503261e2c2b889071a4a1bda0afc93700aa01d44f182f30d8a091435189b70d2601b402b88e112de225428988bf092602a4149871d13c22d4416e84db09ee1e2c37885d50be61dbc0dd819302be15c41608907018a210442187ab0fce28cc77b841908720d5c1ac876c8a2701d44fa806d05ba1622265c25300190f1e11484ca80eb26dc036805700ea0f1c1f5c72d13c10f1e37c840105ba269a03ac06d00ea0b1616e83d080eb064c03a40f58526059c07a87de80eb26dc02b88e113c213bc49b86c3058a01b402a8245006e144c03a89c3075e22fc0d984e3169201941f585390772287431943af81520eba03ac9b700ae23842778937058a01b402a86a30d2601d447d84e306ca0cdc78588bf0412060c1e3849301520a4c4838841109a210c52387590f1a28cc3a88c77028631942fd80410031144e01b89b700ae238449a85931386144c4c4848f0aea27522c9c05711c213bc3518693082e27544fc85710f2109563f086e680ab164c036891d049e0954181805513c21cb40ff425580da278c2c482dd04a9164e02b806d123a002412781d9111e31d42c48b89011a0de20ffc3031ada07fc2f5444780ae2384160803680db254439c895100da18bc71686cb142626dc00d89f5117d01b64a8806d136e006c39288bf13c6111c12786230cba1ff401a8a650019111e03689b712a2006c45f872513c6111c3fc859308f61a8448e82910b4e262434989d506da1af456d88430be62bbc1e445a780da26dc4a8872513c6111c00d88bf0ff2164c01d84af0b4e067c5618937123a0b9c122829108f61a8434980c304ea1e9c52387d5108231a435e851d0326182a2d3c4af1dd9164e4e180b1094a1abc29a88fb09fe1c44512850704521f14034802702fa14f4209444780ae0b8a036c44700da22fa223c057095602f44ed844f0a060b8a036c95100ae24dc171850300da247439289e30d9627542c989c3093a108c11784468b271a44351805711c2063414a84870b2603343d38a470f0a210407c85ed013e12c44c44323893a2a9a036c05705c601b4127850313c61b2c3588ae513b61a342f186131ad621e202bc05713c6179c036c72512a1015e31a8323117e015c4db801b12a20b6c036405788621ae44a880570b4e19ba35cc43105b619ba31ac63513c2015c4a8872d035919be4f489b680af0c8c45f801b052a015c4db4635864622fc3378319052a18d2337c951130e0b7c182899c8bfb17f4444463592a20c8c45f801b136e18d439788ef13c118d619188bf003626dc2d380570c5f1c944f143238c5e25440d282db001a0c8c5df462f8e5e169c4fa4623849e35b208dc2dd13e9022e126811b0142107c04587f308bd188616e89e88c37009c301c56707a6104a2f3c2db13ed17760fa82048bb302c448445d392a61b2c637843c88db108c24e86af0a6a11b22e7c8a1019a23622e4c0bd05d9162e1738b1c8b13301c4f045818226023408a4577881212bc28180bd0e9e15943a5819f0a89152627b853104bd149e4838006857b006c21d80a90fed08ce2818423046504160828527098e0b742bb86f1057a152446181250a1d149e2bb8b50820b15dc16e8dd91c3e1bc42f185e104161524461852702090af62bb82dd0de22d4426382bd117e152446187110c86053a15ec20b0c761ae415e45778d96230c2a4c7230415150e39288a889ab0fdc439420b841622fc2a182dd09a9150e10588bf0762230c1e884d58e6e22a21e8ca2b13990ec61058721117d0cbe12287e685a314bc2b342598b921352105c1c111861c94454820b04b10afe204857d0fdd0a9619782a484b32d4416e8ed88417070446187251152141c15f884705a1070643186f90d960f440e08503057e22d430686250ce22de41d886551c2a22dc43d84090aa612e403488af0e2e0c1c1888479115222942e086930522096445d41c18d961bcc572860f0c1a387c29885430eb622a42b282830d96)) (q (ReplayFast.packedGroup 6 0x370a14bc6cb00da183457284db079226fa117c60f0a0e195c1f38baf0396249a115c347068a11d423d89930ffd07fe09a841c817f02fc00e41c38ad20f5430941bb8d2611ec35086bd1cba210a0dccae9073906b63b68473039a2fa208ec8b309c5046636187af10b20a8415186e703e2047408c84128177027c05d8ea509ce00720c2c22b0091056e2b785711179051e0d3801c825f00d42c08db0815f13dc16840a38a0a007204dc7fd022a043c01a8a0480cf06b400e4031918227145308938803b007447080af0061014e0da891a803b00c418c805311c61fdc471801d11ae026c37886f30c1a019a04dc8e3003a235c3668ec500ce3a72029c0530e3a2392029c0530e5a00c400e88d711c6028c033809a8147056c01840918ba21ed2029c09110d221045238031003a235c09788c70d46014c17282fd060a24d4464897b048a09d406180a308da173a051c4ab1521014e018823d025e231c351809110d221043f5801d11ae138c45080530a3a14c429a88d90b9e121c23080a31c8e0aca051c4a908121ddc05184de80a700c446e809110d2210440b801d11ae217438b897b0c320584288805311b2391c25484a0825f00c415a823d0061014e40880530049049e24e8ea081270bec40040918122007446b803106323b743fb8b04812300c400e88d70122239435a88a10526231c311824f06060d9411e81fe8123198c00e88d700620b7476e4031919600c439288e48063232c39c88dd0d2200c42b8869f1196007446b872f0e6e238c47085470d962b94049809111b214c419684ab0952228446882950bfa103446386190d621c42049c811093a08bc012409195ca183418e408f817a06ea018c01d11ae232c76e803105ae023a018c8cb003a235c76e803111c2168c46482e30dba0244463857f049e222c0ec888f0a2a0ef40be831500ce0dcc1ba868708ce0e42048c01d11ae1b742d1809105220b9c12286a310d221045238273039219a40338093017a276c0c2844f095a21841b8833b11c9024e351829105ce09144348841148e09d400e88d70b9e1ce40a840318e6e232a00ec03111c61cac00e88cb0062023e39788e2803b007447085a30062238c11e809311ca05846e78659011e24d4396840e812700c4331408f92ca21b436a88d48063007404788c70062024c09388ca8127023c463803100361c94450812f11c902462d685ab11ca1bd446c408f80620a5c0a38031003a232c16986d104a239e45b480910126023c17e82f911ca18dc37a85ab11b100c600e80310fee006c39288a111ca16b40dc8291118e07641e841b980621fdc39288e5003622843fc82dd003a06e446386a30e6e23844b286390626007446e85a307561bfc2f9803b15b623420dcc0310fee006c450801d049e39ec447408d8d8e2142018c433119602340e1801d0866232c22388e1119200c4472808d118e21a44208a470d4a072437485a3047a07b4510833100f200f40ba81b9057d023621988cb088e23840c3801d0862093c3a48b89011a223a223c433015e232a018c01d0d9600c42234433803a1fe439288e500622d521e8c38d16d100c60928b0d0de237642638ee0803b007446587390061051e00d814680630074465803116a9051e16b863c80630f442f9801d1196051c148886910862aec39288e50062238c00d88a10c1a183c46e88d51aea13dc29888d1095e097a1e8c03111c60074465872511ca051c14888690ff2006c450869f0dde13dc28388d50e6e2384338862511ba236402f8a5908f6007c08188d0828f0074465872511ca051c01888e3118e0074465801b1142093c3fc86230cba1ff401a8a651071051e00e8b5c8063286400ec01d11c61c7400e88e311ca1cb401b801d11c61cac4708147114212fc4348433118e27241e888c905721b0c12280308867007421988e2897f00744718293118e10ce11e83030f41051e00e88e30e56238434984eb11921ca436188c7048a051c35d823d11ba138c49a85a9081e17440a988d1094a2364190c4171b15051e27588c90e52231c122801d11c61b0c16188690063237442188551576210434f86930b7215c430285830fce10cc373401d803a1b4416980af11c213f412887651bb2183446a814717dd007601880af11c20c643fb83ad0e460072018c0af11c20c6401887f716a21bdc3078ec48063231c018886910862aec46e8eb3119e02bc47086e9047a1b7418c87f714420cc43788bf502ea1b3c36681b90641112e11487fc888f02bc4704439894605a2050c0c7014203e2200c4010899104e32f860888030d841db8403127e332c2b642fb8ee206d436d41e1859a0bea068c0d103c10fee1678af087d71be46bd84bf03250f5e460801b13710e7e0ee81ec86f3011c6a788de869f112c1eb425d999e39041a58351128212bc01d825d0db10ab626d845700be11ec20b869110ea20dc35e809f10860e8c5198941086e12bc01d86d9069609762b0839e816f1a8c14980b68403106c052843a837f2424489801b1149046e08d89b2837702e40af41a3876a21e20c9c00b02bf0974456414f882e15c41a882011d01046e1a7894c81c7094c3f8407587b20f74226406d8d5e290a006c06d117e003403a89e10da2038c00d8739098226da071c00d00ea2784368895105a613f415681470de101d6006872f0e5a) (q (ReplayFast.packedGroup 6 0x36e0678553005a14e43848296819f014c03686cb005a10f461c8125019e036c35782a3022e065c73b4117907604cc01b40db819e136c365812500a601b4016843d10761a4c0058345068e30e40c9801f0e2208ac234862d054608e473b80d18b82053a067c02d15c901b601684f715c900b600f80530d96183c016869f032a01b40868c390a620cb412f85650ace020c4a3894107ea036c068406d805a183c00f80530d961a7c0ca81170522069c0d8853109ee0eec32485650ace020c06884fd000e0fd403680ce8363002c41c4117832a045a0d3c0530a92065e0058193068a040a0cac60f003e014c3658197034e0cb412f84f7032a002c23d822b0d5e1ffa0d3c5350a62002c6e1834708f6125c41d41978c1e014c0cb85350a62370c2418e76832f007c02986cb065a322c10586490906123c0ca84ff135d045e016869f0be6045c08fc5b900f5045e307801f00a61b2c70c853109ee0cb412f85650ace020c06889b3130a0fd406dc06d128a033e06787c480f71a7c3488af2805b183c02986cb024a14c40058349068a065a00fc0530c76007c29a8531005a183c01b8c6f0016370c0c98349068a12bc2558e77129604cc0cb402d803e1544572401f88ea1b2c092801f07ea100c20784090aba01b401684ab094a192443e80d1128a001c067807b0e21033e17286cb024a014c33e870b15ca2c3408f85f3006e0ae41b48145123222344b48933129a091434985c106d204cc25d820d022e0a4444488411096291c3d587cb04ea09cc06d837f019e07340fa8353069a1db20a2c5710b761a641a88c50826704cc70c40d18e2e01ee3228ae480db1ac40e8402d8d96007c2ae84030ac6014c36e863b00f6186403687110e2e1de433e802d09b2064c2e9407b83821b2c00f855d024a1024012840300a601ec4a68909187225041f885710d220a4c20688ff129101ee3658125003e1024012855d0806014c0c988ff003e100c02981930d9615742b18779087a1f6421286450e2e00b60bd8a1318b201e200fc47500a61b2c00f88fb0e2a1c5c33e86b10c3218b4016807b00d203442af87fd02e22ebc26c819281a31b2c092887d00a615a414185070a060a8c41d8c4703261a4c14884af0c9210342b88e1880f711d4365801f11f61c5438b802d00a601ec2b482830a16141c0c9823f0f2d01ee02d84750d96007c47d87150e2e00b4316867d00a6157c13587fd175e2c340e0819300360834003807985ae0714096402d8c5a1864358867d0d96049402f887d00a604344a6894912121a442b48baf15ca15c42dc87fd187217cc32181c1041a0a4c0b886bd081a01a4421894100f22aec754401f8d96049402986dd0c76007c02e8145021a15a40c181b112c609ac01689470ba6034403d402d803a07043658125129a16e42b886910d3e24f403582e508ea10c405481a7061206fc14986bd1082213452388170eb203e407f80cd023e252430c84a30b322504136802d0e99069e21886cb024a014c086805b0c7628945728c6f034e128c214802505e208320d3c05f06f212d20a2c01f00ba1b2c092847500a6051400d820b095e12940d886490ad20a0c26d850b0a0e0a8c34985c1034e2894358814f829e38620d3c00b0d96094416b81fb1cfd051600f8053028a12ac0d881950ad10516029814507d6001a0a2c01f0d960494029860f032601ec00380d194260aac3ec407b8d962894003842504fd007e02986cb003e001c5098503087a12ac2b4860f02ea06dc0a2807b0fb2064a00fc94f0d96049423a80530376006c10584af094a192443e80d109ee141c1518c470d26170414886bd003e3862068c6cb024a06ec00d820b094a21f42578649129e2514172847500a61be42b481830f8a258c38181a70e162ebc104801d023e196401b82c7082e16d40998919111a24cc3498291048a1af446d8841109a291c3dd80d1064e08c470c85f509760df20ddc94f128a0b94365812508ea014c49189090d2609144a685710b7204342b487c512c61abc3858657129217cc05b820b095e25044fd861704d206ea086c4f70a0e30e2029c6250c1a0acc57280530aba0ad2029c62505661c5c08680531269043630686250d960acc38887170de219ec2f882a91aca1ac421e8703004e10240038649021a242431286cb05661c44358811f024a00dc48c813386a20002086c6cb05660494312860d087a1c5c37887110cf617c41548007023e35943588703004e1024099864906d211e41fa831302fa2b9426d867110fa1a4c2e082d305221af441b884b013e1f2c678810c85a70acc36586250e2e183437887110cf617c41548d650d621c0c01384090266192421e8007062605f457284db024a2f8c11741338c4a1b2c306843d05661c44003811f0d6204940e081bf003604cc4a042b38c1a189415942b58d96183432b84b90e221c5c378867b144e17c2117c33d1299047e365806d045e260424782b50e2e047c4a48935036a103c12085690cae1834151422f8862102450a84090d9601b4151822f0eb6097c4a484af064908be20486cb00da14e42988dc30c1e08bc32b84af11660b461928948856b14c4365806d056a0a8c2428dc2856b1834159cae50c1a14e42a9829792e2195a08fc6cb00da049438883b305222d4c4218abb023e0a5c151411f823e2b92151c4f70a0e) (ReplayFast.packedGroup 6 0xf4078801702662424127807f0ef204ec447859d024b04944a0413b851e34d421684d8824b102412785d1111e224c0c8816280ff007c01584f7009200f4392853309fa005c03f85b50b72171c44f8941062a0226204865880ff007c01586cf09ee012437785f300c201b401e80070e4a2524267824f0a660aec00e80a90926005c34e83c300fe1fb467b8b4306ce030c0ad888f15ae250420485d1032219642c78dec80ff2aec2c2406d80c200ac27b86cf0de61bbc2f982bb003a00dc00f83b7084a07142908049007a012439280490d220dc40788959084a0ae434e86cf127a19344a489410b8e01b4484824f0b0a202c3d587eb102e01cc0ad8a9f06d2144400a861f0df61bf43c48ef7083e260a039c1d90afe29e2030c02b09ee007c1058061084a12ac2e4857708010186105802b0d9e13dc15d84fd003e012401e8725000e01842978429094a163426c856702e204b2030c02b09ee1b3c379864d05721bbc2f982bb003a00dc00b84bb129201cc4a0810300be0182039c875127a171c02540618b461024081803b0cb216940f6405388f6105c5568437015a04ec2ee876c8097105c3488351091e161c40a88130f3e1d545568eb1086e02b4052813b040a00b60f981f50ed9005e01584f70d9e005c37786510ad214cc4b84017805613dc36786f300fe258c00f8049005613dc36782bb0dde0074328802d076206dc0b8817302ee13642b287d90d16105433e842908ea00f400386910e4a02a43268949024a15c400b82871211005e02486c50526162c00b402d846e1ff2015c01f009200b429180610a06134c21e86f708061a0c0a7807300fe00ac0448101029a0b8403f8053036e05c40258453151e0d0a025c44900960f8a0a6c56513da05dc0a64089803e0124016852300c210f428184ab017a27b2015c14f00e6007c024802d0a46018428180530056258c4b881730111058e03181b680e7053c00f8049005a148c030843d0da21a0428184d3175e100c039802b0ada15a4255849d0a3a118c1d888bd02c606562d1865282c70124325831b03921c944a689411246252448485c70b16328a0a7c01f009200b4291806109a6100c015814e820305cc08082ed01d901b62c58245016d018600f8049005a00ac0308389080601b40a7c5a30cb501b600f8049005a00f4030838910ca001c392814f04161bdc1708403047e08dc025806d07c612bc1b1414f8dee0b8400e802d05ae248c0298403005602a40b189410b46196c0ca897107d2053a0cac351005a171c00e80a9092603c4015807f036e05cc447890903130a4c4f941638dee0b8400e80a9005a0b5c4918053080600ac2be86530cb6173403684a3029f00b44a4801f0926100c01581250ad21d1428e888b121204ce2c582450526325a092c0490d3a060c4b1888b12120346066858b048a0a4c53f406d880613441f3406180561b3437885a3005616bc5528655042e0b5c0fc402b803e00ac204806d0a061d3c25480610aca08cc3be406d8056102400f8049005a18ec3928c6f00da174410e406d803e0124003872510ea24f401e85710b721a4401b869d0baa1b3437786f109b619343fb8125092601b44a484a301521bc415c86ef09b6102400f8049121e17444b8865302c6186429b81b9004e0d9c0c18597103e20643d8878d1466050c15e8f1b008a0104021867507260bd4339406d81521b1443a893d0ae21a4434e841717ca1f7c3f287e7147e09341258247082e1b141ab835900da0342092c20b024a017c0814125895e243c11b89710a6e08e2039c56b087900ae016801f009200ac1c4860f00e6001c21e86830806087443286f705c207a432b805900ba018c092886f093a04ca092c02d003e100425581b70ecd01ce016801f009200ac1c4860f0806219437b802508621c9401e894105c201cc22b812506c60f8c025818909ad049625a813280e7183c00f804910ca1bdc1708053175e100c4a48073076204cc09285690a6e11944b8865700b2163c113828d12120a4c6ee4125803e012443286ef0d061bdc170821d0ab207dc0b981248267100c307801f009221941f3856502ee04964b887b3036d01ce4a484a515b22022015c01f00920ee42ea860d0d9a134c01e80070e4a24f443a8941091e00dc37786f109b60ae432687f7045e02a410587b70bb2309c40588151026203c3d5879f005501b64e88525098900f6392894c805b00b431d8073153601b43078c3d00160d142e38957020600f2036c073153601b2039c02d0c7617042dc876f019e2612016c2d9005900ae12282f3078a04941a886c5040e00ac1d4839300e613b41e7402b86a202b43a3833d005613b403d412586a21b14303839300f602b40158746822f0cd435e40df81522f9206dc1b3067103461a8835706b20d72067c23d121d03060548c6480f70a8469681f101bd00b6016806d85ba1bc437b85bd0d0a142c281800b047a288413181b30181014e34286ee805b007c024802d076201b4029803d8b4608f451082bf12f606d401e86fe80db0a4c4c78dba80a7183c005802d059218ec61e85f300f500b60d982dd1b79007e162802d003e141c572401f805a2b940168a7300a601b400f8c390326002c1a18345019e14e42a986cb005a036c08b8e7d1cee136c21e883b0a6a370c23d869301a1045e31681cb0cad))))) (q (q (q (ReplayFast.packedGroup 6 0x41e2d1827f00920bec2a981811171038601583dd0c29013615182f8807b0f740158615007a0eb41ee802b0786013428d82da809b00f41d685e30bc217941e1823d0126093c4ed826107821a34026864f0aba05c2026c0a3047a013432c80e10ba204c4660809d05020c7a01ec03d07ba00ac08384f503be061c0dd41df832630e20ddc26b0bca178417d8049057a154c2a88317049e06ea083c03d07ba17cc0158007049e185408d81db0bca178450f880b0fd6061c13580490a3a154c0ae82f5009a0c5c60b8289018615cc168404d83c6077c32c403d87ba00ac01e804d0c2a11141e0851b0166035c0a3810e809b39c401ec0b108ae00241ee84db005611d42a884ab095e001c1b88417020e00f4026434584fa09cc70c403d800e333430a803d0bca178417bc26b0091061e392859e82ab061c0d9802b0556259c180840f004e131c1818ce71cc2055428d8443095606cc155896706020bdc2078131004e0c0c7178b9110fe0d121c5c26b05560bf21c4c71d13ad0dfe13f868104fa09cc1c182ae86230dfc13f874302c20bec02482c9058a22cc034838916a2288c263860d0706002c1a483108713183c2038656870f0e1c1c584bc82f305fc0bc4129801604a460c4381834a0ce21bfc72300550df62f9858686f3168c5c043738afa1ed21b7c80903b22ce21b1c16102550976211849d04da057412e890a86bb129c02f43538e561c744a88161056315f4158434d89ea2aca1a3c28305f50cee0fd8808866b108c03a8e8c865b2ea44a443298c320be20abc41702ad0c9628e82fc863b01241e382fc81e717fc6ba88130f960d442df849106d2234c18e80f307010c8e1b78d3b06ce0dbc6ef8948863b17fc0ff431b863615a41848c38863706ac183856886331744204806912e20c6401c81910a550c664b885d10322237a18bc97117a50c564b88b948623168c157430f85460bea115c61902c215c4115430d854601a2171c4090e9e17442b28177027e25c45d38d9e826b04d417141bd826a06f20dbc1350a2d056609a81b6809f04d40274131826a04c200ec1590039066e0cd801c835706ac00e430b8a160072184c50900390c1e27c801c8333066400e415582aa00720d4c1a9003906960d2801c85c30b8400e42df85be007216dc2db00390c1637c831680431be401040598df20162181c6f90a890126388804885fb1c5402442fb8e26012217cc71700910bd629c804885e316cc02442d98c62012216ac30b00910b4e186804885930c1c02442c5860a0122161c30f00910af61888048857714ec02442b58b960122159c2fd00910aae181804885531c3402442a58e0e0122151c62d00910a3e312804882c30584024428d8e1e0122141c309009109fe2d6804884fb1b5402442738da60122136c6af009109ae358804884bf1b5c024425d893e297a065ce45019500162dd83ca8007000c002407b858201ea08cc2c3023104266318108849b123c2c8423f847e0de211cc6a7074508de34c8cce801f1a9c0074231859a15d2063c48f10e102de24380b68117031c045401184620042119c6910e6108ae353840c844f1a5c3a841e58b46079210ec47d1b0d0496363812484331a647584217895e08e2106c3030549071621381c4840f1a646d541ff88f227ea0fec69f10ed07ee2138a94812308fc04841f7895e1dfa0f8c5a30dfd02ae24880aa808f08fc02341ed801236820edc57f0a290746127888a83830a540e0407f893601fa0e5c58d1011069e0d3895283830a4c48441bb93b61c120a2c953129225344a08417140611ec1a88369028a0dfc3e386e51a0903be0778c35188506c62b884db04b9069e015800c828709ac00e413f8a62012200bc3190e5e1cdc39c89d7002e2752021c13f0286010c4e84197849e32c410c82868323100c6af417193322a5427a84e482c70b5400e415d8a6a012206dc23d01b5053e3428b02829b1c8c38e802b13ad04ee0ed865282670d4423c8834825b17341128374824b17e42ef40e792ce0ca4207865a81a30b3c60d40af8686276c228409783fe0072049c2cf012501fe24c8c8b01a2025c27a8e7701e2256421180af00921abc29a881106461b4c01281230e3601fc34640af815e1c744c540d181e2256404b8c8b08ea3a32057c09701e22564645849908ea140c7464097893203c44ac84751916108c280899880ff05f413e809701d101e62b283fd149620ea036c3d712a5015e2978056805700ac36784f716a2005a030c5c7072d007e49989bf13fe246200bc01f009200ac27b86cf07860aec27e8061002e14bc21484d900da093c35b81fd00f201fc0b880e702f602bc14684a3004a057203fc24f09fa04b4072813d111d01e635b8473191e039c096406d89ee14bc367842909b203c415d801d0d3a0edc03c80af08ea1274251803d000e06fc39280a9052601b203cc0f1003a1bcc34e817100f206dc01e8007037e020c392849301520a4c251806d8b22250200bc06101e200ac36784f705760074379801f00921a7403680070e4a124c054864d129201fc28e87790306005c06881be802f093c01586cf09ee0184078807f0a3a01b43bc813b003e0124003872512920aec00e80a9007a1bbc2f98017111e16e42b88ad7024901fe036802b09ee007c02480070e4a252436786f30c9a018415d801d0152) (ReplayFast.packedGroup 6 0x37c0158013019e262c04b806d091e11dc4dc406d812e00ac4eb881901d21f1c00980cf1316171c0d9823d066e036c23b806d137203441a883f502070e144de40978056275c40c80e90026033c04b40e98056004c067898b047a1574252865706f2271430c83690a21037e01589d71c36004c067898b09b628cc06f8475095612944dc816b1389037e00980cf01be025e036809681bf01b401581b3047a0cdc00980cf01a2154c2078069045219542d180251d1211aa068c11d1166004c32b822902a601a204bc1b311660cdc01580b90806025c0aa891e8173004c0138657098e0c0c1464097916606cc19b840f00d208a40bf802b0ee224e43628245044a27141b884db0256275c70d898b09061a8473789b906420212036c1b3047a0cdc00980cf030205f4013810f080605c405983be804300ac0098431004212bc067806c804300ac218802107720f0c28d84090016004c2e880e900be033c015895300da1c940a3815d004d00862188409001600ac2dc869f0d22004c26d8097004202e435e88411086205c51980d10c3214441b380df0ba203a206fc4af0946230406f89c481d32f6469c40d18026102477340b9881200ac249847b118227140ae82170546195c10d82f8804300ac0098725019e254a005c02b0026136c01089b90016058434e872512a60214067898a810b1a44042400b805600844dc86910026136c005869d0562262c042c5c7091e0d4421a400b805600844dc86910026136c158898b0b8e123c1a88347138a098c341827d04e6002c1e98194804300ac28084f518e216bc0108273020d0086015850109ea31c42d780130e4a254c2d18a86802700ac0098021010a05140108013038200ac042c72512a5008638e8013807a0f7400982630d0609f4139800a802700ac01089c500261cbc4a440138502004a010c01308120384042865900420904459817f05ea0be2010c5e5020e004c20486590042017c08186a10056386c204831705ea0be417b896305a6009c12484750952001c08d806d037e105c2b885b90d7a210450082e8810b1744009404d92f60b14026400b80160e0c0ae826d08d211cc25282f902fa077c15580e8802700f41ee8085068a03444d989850172123c4b4802b1c36008426d8263137e1a8441b8417068e1af40098841148e1fac40b81071d5a0da428e845f05f20bdc0b682e512320d7c2bd806b02fe005c4a640b987ba16d450180b8810b0f7404285b51406058405cc37f020d021601580d107ba00dc70d802106fa02141c8803d04c6260435086bd1086136c2f9834f023e249405c8a56810b0f741c8897f08f6044c4c082630c8617843238645054602121c8c27d04e639da1bec02b01a2386c1be848f000d0df601085f309b60e4435e884306fa0d44003437d95760df21c8c6650cce001c1a88236869f386c4c589d71372171c24783510c4e210c35e86650cce08da1a3c6a1082e2a6435e426382ba09b402440d1806e028c0158e1b00420f742f984db0c2a17942f080d113ae26141668107004a0c7c4df888910861cbc42a894d0dce19b436188db05d2147415982f881a300ac1ee86150bc217940518e1b004217cc26d834f068e0b341c88107004a1a7c501831f12920344131892f01aa1b0c5054391814600ac1ee86150bca17841a3834f020e1a8422b82cd0056386c01084db14060e4444480d504c625021c8c5f3124a210a1a3c0210be600ac1a3434f80560f7430a85e10bca00842f9872f068f262c0838025063e2714241811e863f0574136848c85a309ac1a340d184a20acc068404d8aaa01344bd429d848a02da0e0c1c104c70f740b8802b0889070638e802b004202e42f988c113ae01fc08f40c79182275c4c585270152210c51980c6828b00f414041139916123c45740b981720f74015823d030e0fcc28d40b9807a044c05c85a3047a0a04315855d0cb1044e1e080e081ab386c4ac86bc815f13d425580bd001602ba042c7fd08ea123c01384c7172a39da01ec5e101c100861ee802b0042178430a402181c2035401e83dd00560f0c2f285e3022606ec11e8187009e146c0a2855f0aba0c7c24e84410cb20f04129868d03d60084042817e830f019c16d8338828b00f40e081fb0781044e1ee803d03820f0c0158113028e157c0a2411387ba0f0c01e81c1022605c42f2802b053a0b442a884ab030e146c0248ed50cfe098a168ce6f0a363b546f7429d87ba0f0c01e81c1006e044c2da864f02e200ac14e80271cde0ae41ee84db000e146c0c3816302ba3bcc148429d857216d41ee84db08ea12ac003851b02c60a460f3872f05d225344bb894083cf3ae44a941718056036c16d81710956146a0bfc2c9058a01a2089c03d03820f0c1ee802b022608f406d86590aba05c616d81459cde146a089c03d03820354015811307ea154c2ae83c103f616347258007028a0a4414e411382e20f0c1ee802b0cb225c408985510956061c28d82f902fa079c76a810a8227009c0bf81e7022507062e88281037605c40e042818ba2102454041c1895e00ec36c834f103906ee0e088a9052222920b8c19f0ac222e206ac0e10bca0f0c2d1803d07ba00ac08381710ca21584207855d0812035419c83c105b607ec28d40d58382150c1e080b3021e035406c806906e2075c1ba41718b4600ac32c823d030d)) (q (ReplayFast.packedGroup 6 0x18c02a845704a600ec25580bd01a2175c74287cf026a1ff4057855505aa0b6417c40638bee014a02ac0530956056a029c055095e00ec1678055095e005c0318953005600342e188eb0bfe1d0c00382770d2224f443a890904a63a1415c82d70c9a09641228949082e11ec077857100be06c4377850f03860a142b2856707fa067c61c81310baa178402482f90cfe19f4172880904c216dc043809d1016205440980c3148e1f9c3cf875504f61b2410c81cd0eda0d6402941c38bfe25f43f640ef80aa12bc03189530e8609fc0778049056a0bc43fe810d0acd03be003806312a61d0c02a8e8505ae09644a4847b002e00ac00685c311d617fc13b869105ea0a1407787ed0ade284202ac01700c6254c015800d11d617fc003827712820154058808503b2250c4044085891e18fa02ac941002e018c4a9802b001a170c47585ff0e860214003893d10ea242474282b905c20b5c3268055129207dc13f81cb01de067c17a804905e204340e186ee81df09fc07781d7056a1ff403480351c82042a0ebc27f05f6176c11283128397105c24783510ade08dc270804a80ab00ac3a1826d02ba1294120826305fa141c1148703144a01520adc94902ba072a031c01711d61814003806301620b440a3c47b082e115c13580170d2225041b885c70e560d444a8815b046e160c40586e10486095a031c6dd00c6001c47580171282171c247814702f313bc16682310cda05e20a3c00712821cac4a880851212005c4758605028e25241b881f704fe168c0b08375055e075c3408e8500920bec0b182f5062507de0ff82690c2d064613f85a302c2225c6e78c38828f021476a8147000e25043958951091e005c2e388eb0dba09b40ae84a5136a159c10b84db04920a42042c00704ee23ac00b8691010a09ac058847b0472254c3a1802b001a17fc2e181910d7a250442087eb050a07dc156804919860c7211cc007010a02c413b823905a312bc01d82cf9cd6202211cc47b08ae005c348887512820dc42e3872b0d7a254411c822b03b204aa042c00704ee23ac00b8691010a254c3a1802b001a17fc2e18191128212bc74282d704b2252423d86bd10821fac14282ad0dde15941ea86130bc2012408f827e855b00ac00685c30e8609dc08682ad04fe0bc40244285882e00ec257851d19ee11741b380c30a7a156c3fa425984da057413182fd04521c0c189817d0a79064634886c104b1021613b88eb002e1b7414284ef010a2504031c72b095e00ec4a885d10812018c40e831712e206441478615121d0a16142825312810a1600b860504ee2b6a044c5b50b72171c0b08089128105560ea815484ef1a8435185d884af07641b14253828e3b5436c419389520d340c98d9f0a021152057c501015d087e1fe861283ef09ac02482fd03ee0ad410dc2bd00d1077e135825f04360a0c10f82b682f318141a88dc10cd608da041c15d04ba108c24e893f04a2077c13e84f502f2159c041815884a309cc147826284571a44115414d909a210c3ac8a3301f210ec0618b3480c7018c0a642418e860574131856708960bf2105c20b1181088e3a182218616087617086f28437097c168421784be0b5418741538afa0dcc6e7815283fb0aac004826b034225ec0ea8ac7050a053c12b838b02ba03aa0fcc2e31039053617a821681f71a1413987731115038e11e85a300ed007e0e68578802f005c4a6801f13ae038c16e89cd032a05fc015872113a9038e07d8017129a007c4eb8d5901c62a8a07dc0fb029a038c00f89d7002e2534188863b03f21fa43ac82dd0e86065c3788b5112321dbc27d84c9154622444d987f10d1a02cc13688bb137e0a4c35f41f9802e253400f89d705ba03ec31d831101c605343a186f116a21dbc26d84fb099226cc5518891013e1a34752826d137d06fe4598aaa81f71cd44ea401f803e07e205cc0b90ad9007e38e801f11761cb407d41ad85b606941998339059222ca07dc017129a06b40bf80fb0482061a0d6c017129a08f427140fb802e25340d9817f0482103c38c804f07c20f7c32b828d0ad103d605f8dd681570a4c3518487019a1af45038276803f07e43968017129a08f400f85a30e3a01de0b086591b9e103c0a9401f802e253410d872d037e0b6c167803705720874499824505261a8c132868f130a01fc501802503fa210452387eb00ee26cc05589bf003e03341f7836905ca1184433851d065102ae38e831e80ef0a4c347898503fa210c42a8a331082291c012807f1266091435186c30dba25a4446838909de02a407a80ab01f603043738077087626fc2fd841504da05740d6421d802e253411e89330d861b7420482810ba2033c2f085f30236111470c8191044226cc1c4821d054626fc21c8318844312a41da84548437246438e872d002e2534155826b196207544bd80e9047a07e639589d4837f1cb40df4197855609ac0cb41bf802e25344e686dd002e25340ca838902fd06560da8cd682e308ec0bf416d8a1e06da0b5c68d05f60a3c09e415f84d60a0c143415585860a120a9c27f02c205fc1bf810682971a8435180b1123d04763b689d10d9234b208dc0130c21044e078825302bd043e12886850cfe07e4111822105f500c6018893905ce254a083c16105f503a6155833681bf127419a40d1895202f401d87330295025e213881a80db) (ReplayFast.packedGroup 6 0xa8c140407398e2124c0398501137101ce23a807900fd01562da85b900ed00c62518780803b11d43c0807e803707d403d401984fe09cc17882fa8023057412e81010acd000600c800100561cdc00640018036006404481130022015448f826b13b6023c0688001026a097c141815f0d1a07442f78349012a0ada000c08f13b6005c05180bf006e02640b1814305da114c25489c506960f6c1b0898b000200741db8b7f1479004600c8089052a03c400b869100361a8c02a8037015e0b1c0c68e2d0106271424380cd002212a42e88409013616e402f86bd074a21340148d12802327140668487052a1a8c716811301e2262c1b88b1f045621044268a470fd61eec018825f00220c9c17282fb05f227f413f4011845a004403940af80360064044805501e2028c05f8737001a02bc4c584a9032617442048455051e0b8c32940af802e006400d808901e20a5402a80a3017e0bb43518b1f1082291c018816301e9026e204816105620c5c08d82f50ac9022600c80890e5e2302047c08f0e91026605180bf089d018634880608113006c25580bd13b63b5c2278115015e1ff42aa827305b20be4024811b1ac901ce0c2827f02c2168c44b8dcf0a51006e00d802b001a1cdc00c406388f20d4420b869914662aec763836b043211ba00dc01900c6001c00d872f0415018e01b800700c609b40ae84a517ce015440d4063802e006402a89c500c609ac039898b095e00ec735881a80e70ddc1a88371000207641c68349117a38b2031c14b03ce3b34031898b095e00ec36c8d1b0ffa1cdc006840905460c5a031c9c508f61a641bb85c706a20dc435e8001108609fc55d8063001a08ac2d18b15055d018e34c847b0b8e3aac35e40558e5e0062029c1610b46196201fc03b095e29b429e4019807e00643a1843d0a06276c0d181c51011006601f801900a60574093880880a700fc02a801900a6093c28f809b026900fe02a801904d6014c4758017000e018c4a98743005600fc0ae826305fa08a403986ef11360dba039c019002e23ac0298055000e018c4a9826b0e8600fc131810d0bd20444404403f802e23ac029801900aa001c0318953005600342e185ff0e8622a4054826b1292093c06880890dde143c1658941007e0bf402482bd113601a42d081d90816083c2b4403f849e034413580170a3a0bd40348039081601cc02f88910d1a10bc04c8d4f007d01ce1278a3d00e6030c04c8c691afe1612044c9490d4222a4015800d0b86093c3a1826b09b6043475287df0fd6205c04480490c3217a4393868d0512026453c408989b6093c06884170d42170c2ff84930a3a0bd42a88c6919ee01a40618367147a15c4079823712820d2c01c823480c722a4249824f0e562544077815d01be25c4044817900c62502077c8a9049e25240f086c31246026e0ef8d3502bd015602a80a302120154051801904d6014c475801712a6181405f89db049e114c176844f01a20d2c4a484a9028625041ed85c7003a161c69a880b147a3b6c14440558446006402a8951049e026c0ae825101a2050c06f8069081e0c6a06fc2bd1829034613581548137014c003805512a2005c47589530c0a00644a481470ba21024077809b12e20c5c487828f0546058418c86148137066c17a877880c7128c750880880330064029801700c61d0c0158503087a143c04d84a901a2057418f82150b350346254802b001a170c3a1843d1426140c21889090d4606ec45486911292193424382450d7a02dc42082e50fd6034417c85e100f1034645489091292033424384a90a061a8c28e845d082a266204dc01700c600ac00685c30e86006421e85f31426140c48486a300a606ec4548691128201fc06f8b1f12922104421864d019a2aec12280b705ca026c28e82f905fa18646d6827e81371fac0668b9b08b9018e04d801900a606ec48488a9002e254c39589510106018c25485d1081203443a7856505ea056401c81f9008d034628084f501a1026e00c80a3013604263a1821c81370064051805303762424454801700aa254405f82ed0962018e4a480cd090e1a8c4a08371163e08ac4208a470fd6018c17c82e50d5609c41b481c90255018e28e82f5027e11844b883690321015639589528033001c02a802b001a00640314055802e23ac02988a903762424351800700aa250424989530c0a018c05482270e561fb44218951120e174420485b904fe0d4c1918161088a225c0f283a107b230e200cc01700a622a405485c3037624243518907108628cc47585ff09262aec516835906ae21343ac80c910821fac015874300aa250434880191292033420b8831106e03e428e810909b6060c2ea86ef043e15a200cc743121209b40ae84a304c60bf4114801909fa1c0c2b3401982ba09b405484930d46170c483884d0eb203244218a331082205c348887509b6043461d8f1b029a175417883410316187400c40638446005c4758053115206ec48486a3000e01544a0895300c6252439589510ba2102404d80ef0ef2066c0d5830d062d03be183830901a3046c61c828f0ca5026e351851d05ea20c44b887eb01121a6a031c15d09461cac4a885d10812009c2b2819b060e0c5202ac38f12a61d0c12680a90441014e02984ab00aa09ac1cc809b00ba0754161814f1222048476b8cbb022a155417e405580a6))) (q (q (ReplayFast.packedGroup 6 0x1d6440b82450ae2063c49e8875019a0a7424080ab014203f410880a7039a14fc39e804100de1efc02f84e906b6091a02fc843157621343cf878d031e21d400b81410536091c10186071951010e3a185d104da108c5b8868d157a1bb42f482fb009219540c0897080070034031801700220ddc00d88a9000212643a1818f0ba210c427380a9000609ac12780d100862524259805f1d4a06e473287e307ea01a4402854f057a0c92021c24f01a209ac3a1806301be01a4404804711220442001c8a90152139c34f85b9031e1264348893d10ea24240dd83af0d7a2ae4420884d1086212c424835706b2205c3ac8a33100e03fc06482010876137433a80330e8219840e6800280671d7c3fd80330a5a01c42a7401b801a018c000803b003601e40f88e41009609fc3a189d3004e01d4189401b80c6000402580630076003400880010e8601cc00d826b010602c200dc00d0e86005c00080370022018c43a893d04ee3a1415c864d003601cc0038909011202144a4808d0be61bbc2fc8607082e091427385710076174434880670fbe1fa43f287e70f1a28fc36482470b2a0d6400f8a41014a010a033c5f90c0e091427385b90ae21a441008ea502ae02b41a5806707ea0ffc0db84bb08b61db441381f3039a36343b587a31032200c2cc854f139e116413d408d882e139c03dc5710b7208dc1ac8357048a1a4450f880b102602343f387550d92080403d40858e8600ec2e8826d010a023c0ba817705f9023e4b881bd00ba0e7a044c0631d0a193448480070022000400d801704ee00ec01b8183010a252404486070bf2153420b824509ce005c2dc85710d2224f443a8e410216030c5a187ed0faa28cc3c7862904021b241ac876d03e607343ba40898076060c50f880b102615343f5875518d202ec5ee40858076129c720811480e700ec00680bd0bae12b43a58d1b18de01ca041c24f08ae017c39f823f01ae216c532407b803e1db200dc03b091611fc0038949017a2a1400d80d9068501e613f824f077a222c06882bd016900e60dd824f01a200e203bc74304b605aa03ac17d02ea042a039c0470379019e1d3835d07410136599839e8023000402680630e6a0042031c739000101360008739009900e613583bd03a200e410d404d8002012e3968952807f1bc466e8c6e80633764378816d0de5009e13f8106803b25443068c6f027a297200dc47508fe0cb2008c7f70e86254410e896d0de10006000801105ba06540bf87430666025417c85550de500663788dd9079900460008011055607f4074823d00ca0bd417c80fb0715004600b80010036247c351801d006e023c01888c1052600644e2826d02ba0bf417c827d04e631c40398011004e26e400b83370e3e08f4251800d06da17fc063401985261a8c24380cd007e0be400c802792f60ad4151800d0bfe047a00cc6a30526033401f82f90c32121c3488337045a08f400685c30bfe1af442088490f9219041fa80270ad2136c1d789b90952140427a898b003231c201fc4870d22147417a8065066e01340c185550ab21af4420884d0fd61d645a1845d01f226e420a8cfc8063023c0d98b49066e08b411e8065001a0bd404485c30bfe0be44e286190062175c25786d91372159c013809f09b60fd47528ac10c8100c617c86190bfe170c34888991316186c24184ab1372105c0318351105e19041fa856909b6171200ec0170002006c48f86a30d220b9415982c902fe24e40328195048a013403c803f02ba012c4608293003a1af44208a4704ea030c12e803100ab23044dc80a9002e348c4c5404b806a12944de403f82fe065401b807905720b24032804d123e0acc49c8245036a0b943518691138a02dc105803f025e02644c583711372015403a84050096103c006404b938a25cc44c85ff010a019c1788c710976012a03ac1b5035e15a41ef804e80cf09fc02486810bb6078c1574055938a26e420b8475006e0b24032804d02fe06d444c851d027e0aa414682a50aae026c32b877b001a17fc03187ed08ba030c6bc80b3085e0d24346404d8b860154006401b8002006c0fe80e9047a1cac006401b8036000400b872b001a08f407180550eae20041b284e3066e0ae4151807700ce013417c815d0ab2156c4ac86570be600dc03d8083052624340bc800700ea19f40514083802e1a5445b88a5114e22bc12286c302f2362c003841500eb01d4655407b92b20be428e80170ae21a7c34a80d51082210c5198abb0b060d2c041807b02ce001c5ce844d01471a0c17d407b8d2a210c55d85830696210448a892f14021b0c20a844d00f5020e45386c3102e1fac45b88a5115e07bc1b4880d04de118200dc0170d2a0004159817f036a006c04180370c0a0b34395800d01c6103c2b484db05d21b0c12a401b800205fc0da806b0592019415582b305ca005c34a815d027e0a340ca82b9010604c401b872b001a038c02a840f0502195c05c809b01da12d409c88ad003611c414e882a803715c434a891512c2221449789810526091400a801b0e99026e032871907c2013a04cc1b5095604ba00ccdad0031004624e850100210256199833103421f32047c06705b60cca044c1b3066e08f45a484a502d20374301401b8d861e8c3d287ad02320a84278801a810701e4000407b935e26042778dbe80f30b24032818680ef) (ReplayFast.packedGroup 6 0x16e421880010d8a03c4015869d0d220a4c12282f3120e02dc42089c510be015420482810042128c30c87010ac9002600180010e4a069c10581b30012001c25580bd1be20452004c00100061c940d3820b000200ac1fd89390d8a06cc34e801701b601b411e800905b60f94271800f0b4600441b8812d060a06040be817b0ad2100c766877b103604a404e867d112d004625280570ace14dc3bd881b026202cc21586ea801f00ac03683e51316123c2e383fb1272002448f82450d2215c400789c5082e362c08b400f80da0f94015898b06a2123c2e3823d09c6036c0d984a50ada0fd461388130f96040a002c6c5065d000e3918001806e004400080250006001413f81610b4608f40a986551b9e18541bf88970246003c1b84011800a09fc00180010e86288c5a882dd06220f7406980190c260bec02482c90516003e08883c0800b000400b8003000a0074012801b00661cb4008891f001e00c449c4011847a1cb413582ab049e32c414380d1066e05cc0348081003e011c2f98010803f262c28c8007103607ec0e984b680231a7c2dc83170c32287c5268726801f006c34f85b900661264396823d12e622640c7863b0d22099414982450d7a210442688430eb22aec0088007005a17cc011898b001e2714211801f09b62b541a58d8108a5007e30385b90d2215c400a84990d3e0a4c35e884b100e21343c68759108208cc00f80268047025c011402d89320a4c08f4027948e0b040c787d1004e290430c802d00d60fe40bf802e80230a4c34f8691093216e435e8841148e31dc4258807108628cc42687590022047a019c72d1181006e16d801b047601940bf8199066500c61598756805f2e3417c402d848a0bbc3a640278b76205c3d582450d5215c409285990b2e04741bd826f01f9008e2e886550cb60a8c1cf802907360e5467c80fe80370b6c198801b0671007600180170002001401287431446183400e802309321d0c511860d05ba065c2f98b51047a0cc40bf82c503ba2eec08f82931baa243428c800680471a7c16e81970e862d4426d8a230be637644558863020a22943a98e1f04da3a5c00384cd116e213c20b807b114d007616e823d14420cc400dc1a902fd00460c7869109ce366c35f80a9087e030407f835908b600ca002c001004a000c004869f002e16e43488011000a15c4000863b035a0fec55a801d092a1cb444c8973123e24e400d8245000e2b3c4e2836909aa363401185f9001e202c42083ed0d7a0cfc6c586c90eda021c40d400f8bf20da43488571102e003c0b7851108b6073c72b4023802e1cb448f80231016287a011c9731132125434f85b90d22010408f401d8e5a262a008c00305ba00740118010803b009c19881490665006e12282c1092a1a7c2dc86910ae2139c1a8801d0036181c2fc833d014a02b43b6802d184e07340e38814804f0b240df817e800b000400280258e6a0032011c00300021d0c5118b5105ba0f740188a6f0782184a002c001000600ec004823d0ba20014026839f033a0cc415186551b9e0be444882dd088a18542a08273078209b40884011834a0b7c19981710701001611e85d1009a0cda001c0010e6a00040318003000a012c00681610b4609fc3a18027009206044b880530caa373c208807d18de01741de84c709fa0c4a002c063002e00440018941004622a40008519000e001425b833a800b003403180170002004400189410e5a254c00285f3004622a428c80070e861bbc2868abd051e04ec022803f05ae09b417d804903020a5c2088a2505321cfa002c063002e00dc00880031282008c00085c7092a1a7c39689530e861a444548519000e15c4012893d006a252425b83690776135463786ef157a175450f880b10261fac40b87cb101a14440178213000a032a01ac743007e0b5c34f88a9143e2aec4218b1f0376093c06f8399101203946478a8f057604c2011c00d0002018c001872d12a61d0c01c802704fe168c0b08049030225c402986551b9e10446378035098e008c27e8a248073003400080630006250400b80370e8600e4003803f017a0b5c4ed8acf1292010c2f986ef0a1a2af4147813b06c220240f481eb0cae104402d8081141a299451282f8808b1a2408785f08087193415c8277092a171c348893d10ea287c4058abb102e210c406806103920104484826b071a2022020c817101a1fac3d5857106d21354122800f04d2099c22f84610cda107c2a582a118a20d54016403980c609dc0018941002200dc000801708623a1401c85d908ae0a7a01cc64d057224f400b887509ce0d442b884950b8e1a44122801b0c0e17e411780ad014a0074123876d003e202a00ec41906d61b2433b401b86a2139c2b88d75046e202c40a8813101e19b420c841b0f561e7c3aa8489015a0074016801a803b01141fb83ce8037081409b82a68007000439a80630002003400d88a9000600e4025800d02c209fc2e88743004e024402482e5030214744b88069062e195416182d5044a04b46378909124616c41c382451292325c003400380c600040258063001a1d0c0018007007e0104135824f13b600740688077008e086a020c063006e00441bb801b1152000400687430006001c01f864d057224240dd804112920e6412d804280831a7c00b8691093216e435e8841148e31dc4218abb109a)) (q (ReplayFast.packedGroup 4 0x243488293048a0bcc00580b702a22712002c0030056000439281a7001e001c008898b001201fc049823d030e2ad449c80f112e6226400b86910ae216e400a8005123e276c00989c506d200640d0897b158e07b406180eb189607ec2af85631a1a359c43c834b052e2b5430c81648033000c1d6823d030e00ac000833712ce0c0417f840f00320c0c2b481c10a02039c02784f2803300041e1844500b20a5a009c02b093a07ec40d40058d8a1a74149824505e61af405b8841148e1eac0028b371dee34b426180c508410046001802b0002102414080cf028a12a422285e10e9e15946cf81a10b360c0a007c00300021c940d3802b047a061c00480f10862003c2d180110032247c12783ad1116076c51e832b01ce185440d801307ce039425a4019802e262c1a885c70152124c0c44011812608f420482bf0502033c4f78337007a17342b481810609003e00180010e4a069c11e8187001202a4249802b012624e4362897311321a7400b86910ae216e4007891f049e00444c58015003209e44b389c506ca0da40998d010412022c12589828033005c1a8806b00ba0d9417280190002005c40588130f561d540288675040d006656a8016802308f40c380a90926033c2e8820d0be60d9419b8ac7158a060c061802901ee1e0c50f400f802e) (q (ReplayFast.packedGroup 1 0x69c0078007000a168c004891f049e0eb44ed888b03b6206c07380e104c20baa004c00300021c940d38005002e00ac00780070022262c2e380931272) (ReplayFast.packedGroup 0 0x3700061c84000400380061c740004003801a000c01580010e4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h60 h64 h82 h84 h90 h92 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1098 u18 18),Z2050,Z2768⟩,⟨⟨(R u71 Z369 71),Z3921,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1386,Z2230,(R u121 Z2939 121)⟩,⟨⟨Z573,(R Z4013 u86 86),Z573,Z573⟩,Z1585,Z2366,Z3237⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1842,Z2542,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),Z2086,Z2830⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,Z1469,Z2253,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z626,Z4049,Z626,Z626⟩,(R u64 Z1619 64),Z2386,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1867,Z2633,Z3572⟩⟩,⟨⟨⟨Z261,Z3858,Z261,Z261⟩,Z1228,Z2144,Z2882⟩,⟨⟨(R Z488 u66 66),Z3958,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1508,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨⟨Z676,Z4067,Z676,Z676⟩,(R u37 (R u1 Z1678 1) 37),Z2430,Z3319⟩,⟨⟨Z810,Z4142,Z810,Z810⟩,(R u101 Z1899 101),(R u60 Z2655 60),Z3645⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 (R u82 Z1331 82) 90),Z2195,(R u57 Z2917 57)⟩,⟨⟨Z531,Z3976,Z531,Z531⟩,(R u90 Z1545 90),Z2336,(R u64 Z3161 64)⟩,⟨⟨Z704,Z4087,Z704,Z704⟩,(R (R Z1761 u66 66) u114 114),Z2476,Z3353⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z4163,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R u101 Z1941 101),(R u101 Z2729 101),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2054,Z2773⟩,⟨⟨(R u1 Z398 1),Z3925,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1391 u92 92),Z2234,(R u121 Z2943 121)⟩,⟨⟨Z583,Z4035,Z583,Z583⟩,Z1592,Z2370,Z3254⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,Z1848,(R Z2565 u18 18),Z3443⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R u71 Z1175 71),(R u121 Z2102 121),Z2837⟩,⟨⟨Z453,Z3945,Z453,Z453⟩,Z1475,Z2260,(R u57 Z3014 57)⟩,⟨⟨Z638,Z4054,Z638,Z638⟩,Z1634,Z2404,(R u64 Z3274 64)⟩,⟨⟨Z798,Z4129,Z798,Z798⟩,(R u37 Z1873 37),Z2641,Z3579⟩⟩,⟨⟨⟨Z288,Z3862,Z288,Z288⟩,(R u57 Z1251 57),Z2158,Z2891⟩,⟨⟨Z499,Z3964,Z499,Z499⟩,Z1515,(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,(R u101 (R u65 Z1704 65) 101),Z2439,Z3324⟩,⟨⟨Z917,(R Z4147 u114 114),Z917,Z917⟩,(R u37 Z1910 37),(R u60 Z2664 60),Z3656⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3898,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1349,Z2217,(R u57 Z2922 57)⟩,⟨⟨Z540,(R Z4001 u86 86),Z540,Z540⟩,Z1555,Z2344,Z3193⟩,⟨⟨(R u7 Z720 7),(R Z4091 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1773,(R Z2485 u128 128),Z3384⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u37 (R u7 Z1973 7) 37),(R u101 Z2738 101),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),Z2059,(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u65 Z421 65),Z3929,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u60 Z1401 60),Z2238,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R Z596 u92 92),Z4040,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1598,Z2374,(R Z3258 u128 128)⟩,⟨⟨Z772,Z4115,Z772,Z772⟩,Z1853,Z2597,Z3479⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1196,Z2117,Z2847⟩,⟨⟨Z467,Z3949,Z467,Z467⟩,Z1496,(R Z2270 u124 124),(R u121 Z3038 121)⟩,⟨⟨(R Z649 u69 69),Z4058,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1654 u92 92) u128 128),Z2411,(R u64 Z3278 64)⟩,⟨⟨Z802,Z4133,Z802,Z802⟩,(R u37 (R Z1888 u5 5) 37),Z2645,Z3596⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2167 u122 122),Z2901⟩,⟨⟨Z512,Z3968,Z512,Z512⟩,Z1529,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨Z694,Z4075,Z694,Z694⟩,Z1726,Z2462,Z3333⟩,⟨⟨(R Z938 u20 20),Z4152,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u101 Z1932 101),(R u84 Z2692 84),Z3665⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3907,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1362,Z2221,(R u57 Z2926 57)⟩,⟨⟨Z546,(R Z4005 u86 86),Z546,Z546⟩,Z1565,Z2349,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4096,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1813,(R u57 Z2490 57),Z3390⟩,⟨Z1025,(R u101 (R u71 Z1999 71) 101),Z2748,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u65 Z428 65),Z3935,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1459,(R u60 Z2242 60),(R u57 Z2954 57)⟩,⟨⟨Z602,(R Z4044 u114 114),Z602,Z602⟩,Z1606,Z2379,(R Z3262 u128 128)⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1859,Z2616,Z3500⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3837,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1217,Z2139,Z2858⟩,⟨⟨(R u90 Z476 90),Z3953,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1500,(R Z2275 u124 124),(R Z3050 u124 124)⟩,⟨⟨Z659,Z4063,Z659,Z659⟩,(R (R Z1658 u92 92) u128 128),Z2418,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z806,Z4138,Z806,Z806⟩,(R u101 Z1892 101),(R u60 Z2649 60),Z3616⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),Z2188,(R Z2910 u128 128)⟩,⟨⟨Z523,Z3972,Z523,Z523⟩,Z1536,Z2325,(R u121 Z3149 121)⟩,⟨⟨Z700,Z4083,Z700,Z700⟩,Z1732,Z2468,Z3339⟩,⟨⟨(R u84 Z952 84),(R Z4157 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1937 101),(R u37 Z2710 37),Z3674⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1366,Z2225,(R u121 Z2935 121)⟩,⟨⟨Z569,(R Z4009 u86 86),Z569,Z569⟩,Z1581,Z2359,Z3211⟩,⟨⟨(R u71 Z742 71),Z4102,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1821,(R u57 Z2503 57),Z3425⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2029,Z2760,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3759,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1100,Z2051,Z2770⟩,⟨⟨(R u71 Z370 71),Z3922,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1388 u92 92),(R u60 Z2231 60),(R u121 Z2940 121)⟩,⟨⟨Z577,(R Z4015 u86 86),Z577,Z577⟩,Z1586,Z2367,Z3251⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,Z1843,Z2562,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3816,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R u121 Z2093 121),Z2833⟩,⟨⟨Z444,(R Z3941 u86 86),Z444,Z444⟩,Z1470,Z2254,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,(R u64 Z1622 64),Z2392,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z795,Z4124,Z795,Z795⟩,Z1868,Z2636,Z3574⟩⟩,⟨⟨⟨Z264,Z3859,Z264,Z264⟩,Z1235,Z2150,Z2886⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,Z1509,(R u37 Z2294 37),(R u57 Z3112 57)⟩,⟨⟨Z678,Z4068,Z678,Z678⟩,(R u101 (R u65 Z1692 65) 101),Z2432,Z3321⟩,⟨⟨(R u1 Z823 1),Z4143,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1901 101),(R u60 Z2658 60),Z3647⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3895,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2201,(R u57 Z2918 57)⟩,⟨⟨Z532,Z3978,Z532,Z532⟩,(R Z1550 u86 86),Z2339,Z3166⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,(R (R Z1762 u66 66) u114 114),Z2479,Z3357⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z4164,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,Z1957,(R u101 Z2732 101),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),Z2055,Z2776⟩,⟨⟨Z410,Z3926,Z410,Z410⟩,(R Z1392 u92 92),(R u60 Z2235 60),(R u121 Z2944 121)⟩,⟨⟨(R Z593 u92 92),Z4037,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1594,Z2371,Z3255⟩,⟨⟨Z769,Z4112,Z769,Z769⟩,Z1849,(R Z2566 u18 18),Z3452⟩⟩,⟨⟨⟨Z154,Z3823,Z154,Z154⟩,Z1177,(R u121 Z2106 121),Z2839⟩,⟨⟨Z455,Z3946,Z455,Z455⟩,Z1476,Z2262,(R u57 Z3015 57)⟩,⟨⟨Z644,Z4055,Z644,Z644⟩,Z1635,Z2406,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z799,Z4130,Z799,Z799⟩,(R u37 Z1876 37),Z2642,Z3589⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3863,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,(R u57 Z1253 57),Z2161,Z2892⟩,⟨⟨Z500,Z3965,Z500,Z500⟩,Z1516,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨Z688,Z4072,Z688,Z688⟩,Z1712,(R u64 Z2443 64),Z3327⟩,⟨⟨Z930,Z4148,Z930,Z930⟩,(R u37 Z1911 37),Z2679,Z3658⟩⟩,⟨⟨⟨Z334,(R Z3901 u86 86),Z334,Z334⟩,Z1353,Z2218,(R u57 Z2923 57)⟩,⟨⟨Z541,(R Z4002 u86 86),Z541,Z541⟩,Z1558,Z2346,Z3194⟩,⟨⟨(R u7 Z722 7),(R Z4092 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1787,(R Z2486 u128 128),Z3385⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u37 (R u7 Z1974 7) 37),(R u101 Z2740 101),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),Z2060,(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u65 Z422 65),Z3930,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u60 Z1404 60),(R u60 Z2239 60),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z597 u92 92),Z4041,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1600,Z2375,(R Z3259 u128 128)⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,Z1855,Z2604,Z3483⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1197,Z2122,Z2850⟩,⟨⟨(R u90 Z469 90),Z3950,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1497,(R Z2272 u124 124),(R u121 Z3039 121)⟩,⟨⟨(R Z651 u69 69),(R Z4059 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1655 u92 92) u128 128),Z2412,(R u64 Z3280 64)⟩,⟨⟨Z803,(R Z4134 u114 114),Z803,Z803⟩,(R u101 Z1889 101),Z2646,Z3613⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2168 u122 122),(R Z2906 u128 128)⟩,⟨⟨Z519,Z3969,Z519,Z519⟩,Z1530,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨Z696,Z4077,Z696,Z696⟩,Z1727,Z2463,Z3336⟩,⟨⟨(R Z940 u20 20),(R Z4153 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u101 Z1933 101),(R (R Z2694 u114 114) u124 124),Z3666⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3908,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1363,Z2222,(R u57 Z2927 57)⟩,⟨⟨Z548,(R Z4006 u86 86),Z548,Z548⟩,Z1566,Z2353,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4099,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1814,(R u57 Z2493 57),Z3401⟩,⟨Z1028,(R u101 (R u71 Z2000 71) 101),Z2753,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z2811⟩,⟨⟨(R u65 Z431 65),Z3936,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1461,(R u60 Z2243 60),Z2999⟩,⟨⟨Z605,Z4045,Z605,Z605⟩,(R u64 Z1610 64),Z2380,Z3263⟩,⟨⟨Z788,(R Z4120 u114 114),Z788,Z788⟩,Z1862,Z2618,Z3501⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3840,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1225 84),Z2140,Z2859⟩,⟨⟨(R u90 Z478 90),(R Z3954 u114 114),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1502,Z2276,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z670,Z4064,Z670,Z670⟩,(R u37 (R u1 Z1666 1) 37),Z2420,(R u64 Z3284 64)⟩,⟨⟨Z807,Z4139,Z807,Z807⟩,(R u101 Z1895 101),Z2650,Z3619⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 (R u82 Z1319 82) 90),Z2191,(R Z2911 u128 128)⟩,⟨⟨Z525,Z3973,Z525,Z525⟩,(R u90 Z1538 90),Z2329,(R u121 Z3150 121)⟩,⟨⟨Z701,Z4084,Z701,Z701⟩,Z1734,Z2470,Z3341⟩,⟨⟨Z961,Z4158,Z961,Z961⟩,(R u101 Z1938 101),(R u37 Z2712 37),Z3689⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3916,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1367,(R u60 Z2226 60),(R u121 Z2936 121)⟩,⟨⟨Z570,(R Z4010 u86 86),Z570,Z570⟩,Z1582,Z2361,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z745 71),Z4103,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1822,(R u57 Z2506 57),Z3427⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2035,Z2762,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1101 u18 18),Z2052,Z2771⟩,⟨⟨Z386,Z3923,Z386,Z386⟩,(R Z1389 u92 92),Z2232,(R u121 Z2941 121)⟩,⟨⟨Z579,(R Z4016 u86 86),Z579,Z579⟩,Z1588,Z2368,Z3252⟩,⟨⟨Z759,(R Z4108 u114 114),Z759,Z759⟩,Z1844,(R Z2563 u18 18),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),(R u121 Z2096 121),Z2834⟩,⟨⟨Z447,Z3943,Z447,Z447⟩,Z1471,Z2256,(R u57 Z3012 57)⟩,⟨⟨Z631,Z4052,Z631,Z631⟩,(R u64 Z1624 64),Z2394,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z796,Z4125,Z796,Z796⟩,Z1869,Z2639,Z3575⟩⟩,⟨⟨⟨Z267,Z3860,Z267,Z267⟩,(R u57 Z1248 57),Z2154,Z2888⟩,⟨⟨Z496,(R Z3961 u86 86),Z496,Z496⟩,Z1510,Z2299,(R u57 Z3118 57)⟩,⟨⟨Z681,Z4069,Z681,Z681⟩,(R u101 (R u65 Z1698 65) 101),Z2434,Z3322⟩,⟨⟨(R u1 Z830 1),Z4145,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 (R Z1904 u69 69) 101),Z2659,Z3652⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3896,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1341,Z2203,(R u57 Z2920 57)⟩,⟨⟨Z535,Z3979,Z535,Z535⟩,Z1553,Z2341,(R u64 Z3172 64)⟩,⟨⟨(R u7 Z713 7),Z4089,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1763 u66 66) u114 114),(R Z2482 u128 128),Z3375⟩,⟨⟨(R u84 Z1002 84),Z4167,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2734 101),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3776,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u7 Z1135 7),Z2056,Z2781⟩,⟨⟨(R u65 Z415 65),(R Z3927 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1393,Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z594,Z4038,Z594,Z594⟩,Z1595,Z2372,Z3256⟩,⟨⟨Z770,Z4113,Z770,Z770⟩,Z1851,(R Z2567 u18 18),Z3458⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,Z1182,(R u121 Z2109 121),Z2841⟩,⟨⟨Z458,Z3947,Z458,Z458⟩,Z1494,Z2264,(R u121 Z3036 121)⟩,⟨⟨(R Z646 u69 69),Z4056,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1646,Z2408,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z800,Z4131,Z800,Z800⟩,(R u37 Z1879 37),Z2643,Z3591⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3864,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u57 Z1254 57),(R Z2164 u122 122),Z2895⟩,⟨⟨Z503,Z3966,Z503,Z503⟩,Z1520,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨Z690,(R Z4073 u114 114),Z690,Z690⟩,Z1723,(R u64 Z2445 64),Z3328⟩,⟨⟨Z932,Z4149,Z932,Z932⟩,(R u37 Z1912 37),(R u84 Z2680 84),Z3661⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z3902 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1355,Z2219,(R u57 Z2924 57)⟩,⟨⟨Z544,(R Z4003 u86 86),Z544,Z544⟩,Z1559,Z2347,Z3204⟩,⟨⟨(R u7 Z723 7),Z4094,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1788,(R Z2487 u128 128),Z3386⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u101 Z2742 101),Z3718⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3783,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u7 Z1149 7),Z2064,(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u65 Z424 65),Z3931,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u60 Z1413 60),(R u60 Z2240 60),(R u57 Z2951 57)⟩,⟨⟨(R Z598 u92 92),Z4042,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1603,Z2376,(R Z3260 u128 128)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,Z1857,Z2610,Z3485⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3833,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1213 84),Z2126,Z2855⟩,⟨⟨Z470,Z3951,Z470,Z470⟩,Z1498,(R Z2273 u124 124),(R u121 Z3040 121)⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,(R Z1656 u128 128),Z2414,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z804,Z4135,Z804,Z804⟩,(R u101 Z1890 101),Z2647,Z3614⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1274 121),(R Z2169 u122 122),(R Z2907 u128 128)⟩,⟨⟨Z520,Z3970,Z520,Z520⟩,(R u90 Z1532 90),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨Z697,Z4078,Z697,Z697⟩,Z1728,Z2465,Z3337⟩,⟨⟨(R u84 Z948 84),(R Z4154 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1934 101),Z2700,Z3668⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3909,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1364,Z2223,(R u57 Z2928 57)⟩,⟨⟨Z554,(R Z4007 u86 86),Z554,Z554⟩,Z1568,Z2356,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z739 71),Z4100,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1817,(R u57 Z2497 57),Z3410⟩,⟨Z1032,Z2011,Z2754,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),(R u57 Z2076 57),Z2813⟩,⟨⟨Z436,Z3937,Z436,Z436⟩,Z1463,Z2250,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z609,Z4046,Z609,Z609⟩,(R u64 Z1613 64),Z2382,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z790,(R Z4121 u114 114),Z790,Z790⟩,Z1865,Z2620,Z3505⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3841,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u84 Z1226 84),Z2141,Z2862⟩,⟨⟨(R u90 Z482 90),Z3955,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1503,(R u37 Z2278 37),(R u60 Z3076 60)⟩,⟨⟨Z673,Z4065,Z673,Z673⟩,(R u37 (R u1 Z1672 1) 37),Z2424,Z3317⟩,⟨⟨Z808,Z4140,Z808,Z808⟩,(R u101 Z1896 101),(R u60 Z2652 60),Z3620⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1320 90),Z2193,(R u57 Z2915 57)⟩,⟨⟨Z526,(R Z3974 u114 114),Z526,Z526⟩,(R u90 Z1539 90),Z2330,Z3158⟩,⟨⟨Z702,Z4085,Z702,Z702⟩,Z1735,Z2472,Z3351⟩,⟨⟨(R Z969 u81 81),Z4160,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u101 Z1939 101),(R u37 Z2716 37),Z3706⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3919,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1379,Z2227,(R u121 Z2937 121)⟩,⟨⟨Z571,(R (R Z4011 u86 86) u114 114),Z571,Z571⟩,Z1583,Z2362,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1828,(R u121 Z2525 121),Z3432⟩,⟨Z1080,Z2048,Z2764,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1102 u18 18),Z2053,Z2772⟩,⟨⟨Z387,Z3924,Z387,Z387⟩,(R Z1390 u92 92),(R u60 Z2233 60),(R u121 Z2942 121)⟩,⟨⟨Z581,Z4034,Z581,Z581⟩,Z1589,Z2369,Z3253⟩,⟨⟨Z761,Z4109,Z761,Z761⟩,Z1845,(R Z2564 u18 18),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),(R u121 Z2100 121),Z2836⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,Z1472,Z2258,(R u57 Z3013 57)⟩,⟨⟨Z635,Z4053,Z635,Z635⟩,Z1627,Z2395,(R u64 Z3272 64)⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,Z1870,Z2640,Z3578⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3861,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1250 57),Z2156,Z2889⟩,⟨⟨Z497,Z3963,Z497,Z497⟩,Z1514,(R u101 Z2304 101),(R u57 Z3123 57)⟩,⟨⟨Z685,Z4070,Z685,Z685⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3323⟩,⟨⟨(R Z833 u18 18),Z4146,(R Z833 u18 18),(R Z833 u18 18)⟩,Z1905,(R u60 Z2661 60),Z3653⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3897,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1346,Z2205,(R u57 Z2921 57)⟩,⟨⟨Z538,(R Z4000 u86 86),Z538,Z538⟩,Z1554,Z2342,Z3183⟩,⟨⟨(R u7 Z716 7),Z4090,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1765,(R Z2484 u128 128),Z3382⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1971 7) 37),(R u101 Z2736 101),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1139 7),Z2057,Z2793⟩,⟨⟨(R u65 Z418 65),(R Z3928 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1400,(R u60 Z2237 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z595 u92 92),Z4039,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1597,Z2373,Z3257⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,Z1852,Z2594,Z3477⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,Z1184,Z2112,Z2843⟩,⟨⟨(R Z465 u26 26),Z3948,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1495,Z2267,(R u121 Z3037 121)⟩,⟨⟨(R Z647 u69 69),Z4057,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1653 u92 92),Z2409,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z801,Z4132,Z801,Z801⟩,(R u37 Z1880 37),Z2644,Z3593⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3866,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2166 u122 122),Z2897⟩,⟨⟨Z509,Z3967,Z509,Z509⟩,(R u90 Z1527 90),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨Z691,Z4074,Z691,Z691⟩,Z1724,Z2457,Z3331⟩,⟨⟨Z935,Z4151,Z935,Z935⟩,Z1931,(R u84 Z2683 84),Z3663⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3906,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1358,Z2220,(R u57 Z2925 57)⟩,⟨⟨Z545,(R Z4004 u86 86),Z545,Z545⟩,Z1564,Z2348,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4095,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1799,Z2488,Z3388⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),(R u101 Z2745 101),Z3721⟩⟩⟩,⟨⟨⟨⟨Z88,Z3784,Z88,Z88⟩,(R u71 Z1158 71),(R u57 Z2067 57),(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R u65 Z427 65),Z3932,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,Z2241,(R u57 Z2952 57)⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,Z1605,Z2377,(R Z3261 u128 128)⟩,⟨⟨Z785,Z4118,Z785,Z785⟩,Z1858,Z2615,Z3486⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,(R u84 Z1215 84),Z2138,Z2856⟩,⟨⟨(R u90 Z472 90),Z3952,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1499,(R Z2274 u124 124),(R u121 Z3041 121)⟩,⟨⟨Z657,Z4061,Z657,Z657⟩,(R (R Z1657 u92 92) u128 128),Z2415,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z805,Z4136,Z805,Z805⟩,(R u101 Z1891 101),Z2648,Z3615⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1277 121),Z2170,(R Z2909 u128 128)⟩,⟨⟨Z522,Z3971,Z522,Z522⟩,(R u90 Z1533 90),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨Z699,Z4080,Z699,Z699⟩,Z1729,Z2466,Z3338⟩,⟨⟨(R u84 Z950 84),(R Z4156 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1936 101),(R u37 Z2703 37),Z3670⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3910,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1365,Z2224,(R u57 Z2929 57)⟩,⟨⟨Z568,(R Z4008 u86 86),Z568,Z568⟩,Z1580,Z2358,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4101,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1818,(R u57 Z2499 57),Z3417⟩,⟨Z1038,Z2022,Z2758,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),(R u57 Z2080 57),Z2824⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,Z1468,Z2251,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4048,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u64 Z1616 64),Z2385,(R u64 Z3268 64)⟩,⟨⟨Z791,Z4122,Z791,Z791⟩,Z1866,Z2632,Z3534⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,(R u84 Z1227 84),Z2143,(R u64 Z2867 64)⟩,⟨⟨(R u90 Z485 90),Z3956,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1504,(R u37 Z2290 37),Z3105⟩,⟨⟨Z675,Z4066,Z675,Z675⟩,(R u37 (R u1 Z1677 1) 37),Z2427,Z3318⟩,⟨⟨Z809,(R Z4141 u114 114),Z809,Z809⟩,(R u101 Z1898 101),Z2653,Z3632⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 (R u82 Z1322 82) 90),Z2194,(R u57 Z2916 57)⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,Z1542,Z2335,(R u64 Z3160 64)⟩,⟨⟨Z703,Z4086,Z703,Z703⟩,Z1749,Z2474,Z3352⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z4161,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u101 Z1940 101),Z2722,Z3707⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3920,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1384,(R u60 Z2229 60),(R u121 Z2938 121)⟩,⟨⟨Z572,(R Z4012 u86 86),Z572,Z572⟩,Z1584,Z2365,Z3231⟩,⟨⟨(R u71 Z749 71),Z4105,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1839,(R (R Z2537 u81 81) u114 114),Z3433⟩,⟨(R Z1097 u18 18),Z2049,Z2766,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
