import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (lf 286725) (lf 16980123821) (lf 9445746397716005191840) (lf 3416479)) (node (lf 100615985488019) (lf 15436677319) (lf 9150634525732254580904) (lf 3490135)) (node (lf 123708011454609) (lf 102762974726248130400632900) (lf 111225898279995991999184976) (lf 100065759117336)) (node (lf 16040452267) (lf 53332555817045) (lf 14020088513050675347548) (lf 117661971955796))) (node (node (lf 110512261177481) (lf 106115691405495) (lf 130307766132933) (lf 3522841)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 68727060930661) (lf 3457381)) (node (lf 56628003282983) (lf 1777753) (lf 9445818464106941382832) (lf 138549740404776)) (node (lf 132503030849709) (lf 139103053766869) (lf 1153061708313116862) (lf 131956697071716))) (node (node (lf 5435957257) (lf 9371810785588751483038) (lf 57731273498697) (lf 3440955)) (node (lf 6375596059) (lf 14832771277) (lf 139104396091565) (lf 3375473)) (node (lf 11879653543) (lf 66526426865689) (lf 8389566549) (lf 1884262)) (node (lf 3959840803) (lf 69825364451415) (lf 70926621089889) (lf 3959840803))) (node (node (lf 14295474323) (lf 55530236715013) (lf 128108608659625) (lf 3342667)) (node (lf 53328528777233) (lf 132506252353741) (lf 132507192090855) (lf 3187075)) (node (lf 1351139265060642828) (lf 119311307448473) (lf 13872528070710125199448) (lf 116561118134336)) (node (lf 8120623145) (lf 106390194929471084095537232) (lf 141304224686305) (lf 8120623145)))) (node (node (node (lf 872488965) (lf 1564735) (lf 6913040483) (lf 3522821)) (node (lf 2214797335) (lf 48933703852103) (lf 7449960547) (lf 3277151)) (node (lf 10699552943005631823907) (lf 12544308438262711230532) (lf 132507192107241) (lf 136349643374616)) (node (lf 8781505959783715651750) (lf 68725718605853) (lf 16980484317) (lf 131955623329876))) (node (node (lf 109962438246537) (lf 106115691372719) (lf 1892455) (lf 3211559)) (node (lf 1279072873855819788) (lf 1794253) (lf 62129722466349) (lf 3408231)) (node (lf 56628540203047) (lf 48934106603545) (lf 958547) (lf 116559775957036)) (node (lf 106114751766697) (lf 139103322218701) (lf 70927023841377) (lf 131956831289446))) (node (node (lf 11879587985) (lf 4362592289) (lf 62129454243881) (lf 3547567)) (node (lf 12819112095) (lf 15906611405) (lf 8855504637150434525356) (lf 3482023)) (node (lf 128104984289447) (lf 123709622509781) (lf 2040023) (lf 2080894)) (node (lf 3691405335) (lf 12913288357932669026334) (lf 141304359002353) (lf 3691405335))) (node (node (lf 14228357272) (lf 117111747322053) (lf 128108608430249) (lf 3342673)) (node (lf 123705863954589) (lf 132505178546321) (lf 132507192058031) (lf 3416479)) (node (lf 15906218125) (lf 136904298930329) (lf 8389615707) (lf 126456722931776)) (node (lf 8120705049) (lf 123710025212121) (lf 141303956250817) (lf 8120705049)))) (node (node (node (lf 40133315338245) (lf 69823350956063) (lf 6913024035) (lf 3162383)) (node (lf 119307817394327) (lf 99135754527523827993837576) (lf 15906726059) (lf 3408225)) (node (lf 11611218083) (lf 1761367) (lf 132507057856721) (lf 131951865233436)) (node (lf 62126769446959) (lf 68725987057693) (lf 69826438225983) (lf 123159664394326))) (node (node (lf 112161730035853) (lf 140200686117023) (lf 13208364209916567371814) (lf 3195179)) (node (lf 1319069) (lf 5436448837) (lf 132507057873125) (lf 3539303)) (node (lf 127004935774371) (lf 66526426882121) (lf 811091) (lf 1490998)) (node (lf 132504104607917) (lf 9298167940976811278492) (lf 70927023808577) (lf 139654083887216))) (node (node (lf 1204243) (lf 12953575585) (lf 62129454227529) (lf 3293511)) (node (lf 12819095703) (lf 62127843418185) (lf 69826572574827) (lf 3252619)) (node (lf 32438747504683) (lf 123709622509721) (lf 2089143) (lf 125356540198966)) (node (lf 11437260579116744491030) (lf 140202833862871) (lf 141304358969569) (lf 11437260579116744491030))) (node (node (lf 47832447000599) (lf 125358017413317) (lf 136904835899593) (lf 3391829)) (node (lf 88521223381137) (lf 1080987069898653840) (lf 1144046262788341934) (lf 3359103)) (node (lf 7449468967) (lf 1794139) (lf 8523833403) (lf 139650862661696)) (node (lf 11585104751532957909018) (lf 141302345474265) (lf 9482770506746634698944) (lf 11585104751532957909018)))) (node (node (node (lf 40134926016521) (lf 69823216705567) (lf 13134604257418583777378) (lf 3293455)) (node (lf 32437673631771) (lf 128107132035209) (lf 68727060930667) (lf 3195235)) (node (lf 15302230178) (lf 12617996333166656897046) (lf 9445818464107210014928) (lf 109962437656616)) (node (lf 62126769446929) (lf 68725718491165) (lf 14093889002892771967038) (lf 138552827412566))) (node (node (lf 1433745) (lf 140200551866527) (lf 1071984270166769830) (lf 3178801)) (node (lf 1302559) (lf 7315497029) (lf 139104396091621) (lf 3211631)) (node (lf 1035923583082487970) (lf 66526963769429) (lf 8389599349) (lf 1736788)) (node (lf 132503030800529) (lf 69825498701915) (lf 70926889590897) (lf 132503030800529))) (node (node (lf 1269907) (lf 46734412161093) (lf 66528037642313) (lf 3490121)) (node (lf 1318945) (lf 62127843385361) (lf 69826438324327) (lf 3449251)) (node (lf 837765199746654370) (lf 123709622493385) (lf 1144050660230742198) (lf 117660227125306)) (node (lf 4362526761) (lf 1144037465621446814) (lf 141304358772929) (lf 4362526761))) (node (node (lf 100615582834835) (lf 179226167279687) (lf 136905372803241) (lf 3359063)) (node (lf 123708011454621) (lf 6107619411) (lf 62129856946225) (lf 3473791)) (node (lf 12819243183) (lf 14832853147) (lf 114852675792889672658419804) (lf 125357748158536)) (node (lf 12953542813) (lf 123709622460577) (lf 3252619) (lf 12953542813))))) (node (node (node (node (lf 141839281831940) (lf 16980123805) (lf 9445746397716005126304) (lf 3449251)) (node (lf 963857191877664914) (lf 15436792007) (lf 1925227) (lf 3539287)) (node (lf 7084274890716363292816) (lf 12544200349672429731908) (lf 111225898279995991999184944) (lf 109961363914776)) (node (lf 12819226791) (lf 53332555816989) (lf 14020102025498824900700) (lf 123159530176596))) (node (node (lf 110512261243017) (lf 106115691405487) (lf 15906709733) (lf 3522845)) (node (lf 1286173) (lf 8560262142083443769480) (lf 62129722662957) (lf 3506533)) (node (lf 56628540153895) (lf 53332287348821) (lf 9445818463007429755056) (lf 1409068)) (node (lf 106114751783081) (lf 123709890928845) (lf 2105473) (lf 136354743648356))) (node (node (lf 5436088337) (lf 9371806279240076607646) (lf 57731273498665) (lf 3277119)) (node (lf 4228112407) (lf 15906513101) (lf 132507057627309) (lf 3408241)) (node (lf 11342766217) (lf 66526963769417) (lf 7852564565) (lf 1966192)) (node (lf 3959840787) (lf 69825364451359) (lf 70926621089857) (lf 3959840787))) (node (node (lf 14295474329) (lf 55531042086981) (lf 132506789404873) (lf 3440973)) (node (lf 53330676293661) (lf 132505178579089) (lf 140203907735787) (lf 3219847)) (node (lf 11879686315) (lf 136903762026649) (lf 140754200363224) (lf 117660629778496)) (node (lf 8120623129) (lf 106390194929471084095537184) (lf 141304224686273) (lf 8120623129)))) (node (node (node (lf 4630585349) (lf 69823350956091) (lf 7181475939) (lf 3547567)) (node (lf 10330573015638421454856) (lf 57729796874311) (lf 7449960491) (lf 3318163)) (node (lf 1368227) (lf 14832836821) (lf 132507192107217) (lf 1277980)) (node (lf 1450033) (lf 68725987057749) (lf 140754468831452) (lf 136353669906516))) (node (node (lf 24740957921293) (lf 106115691372703) (lf 57731273482311) (lf 3227943)) (node (lf 10805813403) (lf 1925325) (lf 68726792429645) (lf 3424615)) (node (lf 10846928735012546469922) (lf 53332287348809) (lf 1007715) (lf 117659287601196)) (node (lf 97318390276241) (lf 123709890863261) (lf 70927023841345) (lf 136354877866086))) (node (node (lf 14027071633) (lf 8657575985) (lf 66527500755017) (lf 3227973)) (node (lf 14966595743) (lf 14832738445) (lf 9298226494919463764140) (lf 3359091)) (node (lf 11879653513) (lf 119311441764553) (lf 2039991) (lf 105565330604086)) (node (lf 4228309031) (lf 123710025195735) (lf 141304359002337) (lf 4228309031))) (node (node (lf 1237015) (lf 125908377215173) (lf 136905372803301) (lf 3195219)) (node (lf 106113677910169) (lf 132506252353681) (lf 140203907735727) (lf 3441021)) (node (lf 1433647) (lf 136903761928345) (lf 8389615675) (lf 131954281152576)) (node (lf 8120508441) (lf 123710025212113) (lf 141303956119745) (lf 8120508441)))) (node (node (node (lf 40133852209157) (lf 34638576148511) (lf 13060772241828668530722) (lf 3211535)) (node (lf 14563942553) (lf 99135754527527676485877768) (lf 16040943787) (lf 3440993)) (node (lf 15369314467) (lf 48934106587207) (lf 132507057856689) (lf 1376296)) (node (lf 62125695672361) (lf 68725718556749) (lf 14093889002893577404510) (lf 125358687682646))) (node (node (lf 253969) (lf 105015911309487) (lf 13208337187768711561254) (lf 3522861)) (node (lf 1286285) (lf 6241787981) (lf 139104396091627) (lf 3359083)) (node (lf 100617059377319) (lf 48934106505241) (lf 811059) (lf 1523770)) (node (lf 132503030833297) (lf 9298154428528259072156) (lf 70927023743073) (lf 138555109113976))) (node (node (lf 3422740499) (lf 17248559295) (lf 62129454227497) (lf 3342663)) (node (lf 14966579351) (lf 62128917192781) (lf 69826572574823) (lf 3375481)) (node (lf 32438613270563) (lf 136903762043081) (lf 1892567) (lf 136351656640566)) (node (lf 12819292327) (lf 123710025162911) (lf 141304358969537) (lf 12819292327))) (node (node (lf 47832446984211) (lf 125358554316997) (lf 136904835899561) (lf 3424597)) (node (lf 106113677893785) (lf 5839167571) (lf 1144045712696983726) (lf 3383707)) (node (lf 7449600047) (lf 6376104027) (lf 8255266875) (lf 116561655005256)) (node (lf 12819325099) (lf 123709890961569) (lf 9482770504547611443392) (lf 12819325099)))) (node (node (node (lf 9740061028098951421956) (lf 69823216672815) (lf 13134568226422340206660) (lf 3326223)) (node (lf 32437539397651) (lf 8560262142083443769540) (lf 62129722712109) (lf 3375461)) (node (lf 15302230184) (lf 12617969311018801217558) (lf 9445818464107210014896) (lf 116559507521576)) (node (lf 91880723694654925561987088) (lf 123709890978005) (lf 14093884496544365527102) (lf 139652339056726))) (node (node (lf 1433759) (lf 140200551833775) (lf 1908841) (lf 3359031)) (node (lf 2214846487) (lf 7315628109) (lf 132507057823949) (lf 3244399)) (node (lf 1035927981531652258) (lf 53332287332377) (lf 8121131109) (lf 1753174)) (node (lf 132504104607889) (lf 69825498701911) (lf 70926889590881) (lf 132504104607889))) (node (node (lf 10403111059) (lf 55530505183301) (lf 66527500509225) (lf 3195211)) (node (lf 53328528793629) (lf 62128917192721) (lf 69826438291503) (lf 3473785)) (node (lf 1417261) (lf 136904298930389) (lf 2039929) (lf 125356808634426)) (node (lf 4362526745) (lf 1144036915530088606) (lf 141304224751857) (lf 4362526745))) (node (node (lf 100615985504407) (lf 179227241021511) (lf 132506789159081) (lf 3408215)) (node (lf 106113677861009) (lf 5839151123) (lf 70926084202577) (lf 3506559)) (node (lf 16040468655) (lf 14967070875) (lf 14020102025499227619436) (lf 131954818023496)) (node (lf 16980123835) (lf 141302345375905) (lf 3285391) (lf 16980123835))))) (node (node (node (node (lf 1335443) (lf 105565599924380) (lf 9445746397715736690848) (lf 3490053)) (node (lf 963870386419851410) (lf 1646665) (lf 7449976939) (lf 3359067)) (node (lf 1335331) (lf 12544308438262711230546) (lf 111225898279995991730552880) (lf 117657945423896)) (node (lf 16040452263) (lf 68725718605909) (lf 17249050861) (lf 125358553464916))) (node (node (lf 92369178460297) (lf 106115691405471) (lf 15906676933) (lf 3211553)) (node (lf 1279039888305635340) (lf 8560262142083443753096) (lf 68727060930637) (lf 3539301)) (node (lf 56628003266595) (lf 48934106603593) (lf 1007733) (lf 102266124582956)) (node (lf 132503030849705) (lf 139103322218709) (lf 70927023841401) (lf 138553766936676))) (node (node (lf 5436219409) (lf 1581121) (lf 66528037642343) (lf 3350935)) (node (lf 6375596055) (lf 14832738501) (lf 139104127590605) (lf 3441009)) (node (lf 15637749927) (lf 66526963769369) (lf 2089209) (lf 2031736)) (node (lf 1499191) (lf 69825364418591) (lf 70926620958785) (lf 1499191))) (node (node (lf 10470228114) (lf 55531042021381) (lf 132506789404841) (lf 3457357)) (node (lf 53328528744465) (lf 132506252353737) (lf 132507192090799) (lf 3375485)) (node (lf 1417357) (lf 136904298930377) (lf 8523849851) (lf 123158187999296)) (node (lf 4362412057) (lf 106390194929471083827036192) (lf 141304224555201) (lf 4362412057)))) (node (node (node (lf 1170973287317045253) (lf 69823350956087) (lf 6778806307) (lf 3178761)) (node (lf 10805780631) (lf 48933703852101) (lf 109412288176133265261609002) (lf 3342687)) (node (lf 1400995) (lf 14832804037) (lf 132507192107185) (lf 117658213859356)) (node (lf 26941189365801) (lf 53332555767837) (lf 2089087) (lf 138552693194836))) (node (node (lf 24740957888517) (lf 140200686117047) (lf 61029942616135) (lf 3309863)) (node (lf 1286299) (lf 1925339) (lf 68726792429613) (lf 3457383)) (node (lf 10847144907794660253730) (lf 66526963769431) (lf 1007699) (lf 131952938975276)) (node (lf 132503030833321) (lf 139103053717709) (lf 70927023808625) (lf 136355548954736))) (node (node (lf 14027202705) (lf 11806492703664705503264) (lf 66527500754985) (lf 3211591)) (node (lf 10671579287) (lf 1712209) (lf 1957999) (lf 3391859)) (node (lf 15637815465) (lf 119311441764505) (lf 2089191) (lf 116560447045686)) (node (lf 4228309015) (lf 140202833862875) (lf 141304359002305) (lf 4228309015))) (node (node (lf 47830433718291) (lf 125908377247941) (lf 132506789388489) (lf 3227987)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 1144046262788374758) (lf 3473789)) (node (lf 4228259887) (lf 9150593986187843240136) (lf 8523833451) (lf 136352327729216)) (node (lf 1531963) (lf 123710025212065) (lf 141303419248833) (lf 1531963)))) (node (node (node (lf 40134925950981) (lf 69823216705591) (lf 1876069) (lf 3244303)) (node (lf 972865490711134344) (lf 128107132035269) (lf 130857723322538) (lf 3490145)) (node (lf 15369347235) (lf 52232775721031) (lf 132507057660081) (lf 100066832859176)) (node (lf 62126769446957) (lf 51132995575837) (lf 14093889002893577404478) (lf 131955757547606))) (node (node (lf 148437157003280) (lf 105015911309471) (lf 13208364209916567142438) (lf 3440943)) (node (lf 14832345229) (lf 7315529805) (lf 132507057873069) (lf 3441003)) (node (lf 127005338443943) (lf 66526426882073) (lf 679987) (lf 1572928)) (node (lf 106114751733905) (lf 1826911) (lf 70927023743041) (lf 139654620758136))) (node (node (lf 10109185075051814371347) (lf 1153027620231053472) (lf 66527500738633) (lf 3408201)) (node (lf 14966841503) (lf 62128917192777) (lf 62129856897071) (lf 3408249)) (node (lf 58827831877675) (lf 119311441666201) (lf 1892535) (lf 138550679928886)) (node (lf 12819292311) (lf 140202833862815) (lf 141304358904033) (lf 12819292311))) (node (node (lf 47832447049751) (lf 1630279) (lf 128108474212521) (lf 3473749)) (node (lf 123705863938201) (lf 6107603027) (lf 1974385) (lf 3408255)) (node (lf 91277957943850287122169894) (lf 104576584825608357357961242) (lf 8255135803) (lf 117661166649416)) (node (lf 104466155389082) (lf 141302345474257) (lf 3195139) (lf 104466155389082)))) (node (node (node (lf 92919001391241) (lf 69823216672799) (lf 13134604255219359170628) (lf 3522835)) (node (lf 50029725442067) (lf 7969930299079227113608) (lf 68726792478821) (lf 3391845)) (node (lf 1368103) (lf 12617996333166656798742) (lf 8892402629997261095088) (lf 117659019165736)) (node (lf 97318524526761) (lf 139103322218715) (lf 17114718399) (lf 125359358771296))) (node (node (lf 11678236816) (lf 140200551833759) (lf 62129454243941) (lf 3522871)) (node (lf 4228128799) (lf 100344827939109294114897932) (lf 132507057823917) (lf 3285391)) (node (lf 1384489) (lf 66526426865737) (lf 8121131093) (lf 1835104)) (node (lf 8855234388183685070992) (lf 53332690001951) (lf 70926889525345) (lf 8855234388183685070992))) (node (node (lf 10537345171) (lf 55531042054213) (lf 132506789404901) (lf 3244363)) (node (lf 18143888220177) (lf 12396716465226405969936) (lf 13503521126143666995246) (lf 3506553)) (node (lf 1351106279510458380) (lf 123709622493337) (lf 8658034793) (lf 131953878499386)) (node (lf 8120705079) (lf 1843297) (lf 141304224751841) (lf 8120705079))) (node (node (lf 118208171548823) (lf 127008023060679) (lf 136904835670185) (lf 3424599)) (node (lf 123705863905425) (lf 12470404365078758055954) (lf 62129856716849) (lf 92369177608216)) (node (lf 11745452199) (lf 122060556427418) (lf 14020102025499227619420) (lf 136352864600136)) (node (lf 16980074653) (lf 9445746397716005191888) (lf 3326211) (lf 16980074653))))) (node (node (node (node (lf 1327250) (lf 138550948757660) (lf 9445746396616225063072) (lf 3514795)) (node (lf 1253401) (lf 44535120453701) (lf 7315742763) (lf 3211615)) (node (lf 2886000675) (lf 12544308436063486623812) (lf 111225898279994892218925104) (lf 131951596797976)) (node (lf 16040583343) (lf 51133398294557) (lf 17249050845) (lf 126458065109076))) (node (node (lf 109961364504713) (lf 140200686117051) (lf 129757943210180) (lf 3359011)) (node (lf 1279072873855819802) (lf 181426532859980) (lf 68727060930605) (lf 3359079)) (node (lf 56628540137507) (lf 66526426882133) (lf 958563) (lf 105564659515436)) (node (lf 132504104607919) (lf 123709890928797) (lf 70927023841393) (lf 139653278580836))) (node (node (lf 14026940553) (lf 4362592305) (lf 62129454243913) (lf 3375425)) (node (lf 6375858207) (lf 15906480325) (lf 139104127590573) (lf 3457393)) (node (lf 97318121824393) (lf 66526426767385) (lf 2040039) (lf 2064508)) (node (lf 3691405351) (lf 12913153249393756520478) (lf 70926084087873) (lf 3691405351))) (node (node (lf 14228357266) (lf 11953940565911115702276) (lf 136904835915977) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 123709085524113) (lf 140203907735783) (lf 3391869)) (node (lf 1941677) (lf 123709622395033) (lf 8389615723) (lf 125357211287616)) (node (lf 8120705065) (lf 106390194929469984315408416) (lf 141303956250849) (lf 8120705065)))) (node (node (node (lf 1122313) (lf 69823350956079) (lf 7181492323) (lf 3293449)) (node (lf 10268893321) (lf 99135754527527676485877828) (lf 16040960235) (lf 3375457)) (node (lf 11476983971) (lf 120960776315076) (lf 141303419347177) (lf 125354795368476)) (node (lf 62125695688749) (lf 53332555702301) (lf 69827243663455) (lf 139652204838996))) (node (node (lf 42334217805837) (lf 140200686117039) (lf 13208364209916567371846) (lf 3326247)) (node (lf 14832345243) (lf 15705260236) (lf 59930162339885) (lf 3506535)) (node (lf 100616656707747) (lf 53332287348761) (lf 1007667) (lf 139649520484396)) (node (lf 106114751766673) (lf 8265136760400524181660) (lf 70927023808609) (lf 138554572243056))) (node (node (lf 7674638256168252833928) (lf 12953575601) (lf 66528037642341) (lf 3227975)) (node (lf 14966579355) (lf 53331750395977) (lf 62129856929895) (lf 3506547)) (node (lf 1044931881915957384) (lf 136904298930391) (lf 2089175) (lf 117659958689846)) (node (lf 3691307031) (lf 123710025195679) (lf 141304358969585) (lf 3691307031))) (node (node (lf 47830836387863) (lf 116561924391109) (lf 132506789388457) (lf 3375445)) (node (lf 123708011454623) (lf 1080978823225868432) (lf 1080995317913796782) (lf 3506557)) (node (lf 7449468971) (lf 9150562459341049888920) (lf 8523833435) (lf 138551351017536)) (node (lf 11585104751532957909034) (lf 123709890961617) (lf 9482770506747171700960) (lf 11585104751532957909034)))) (node (node (node (lf 40133852274697) (lf 69823216705583) (lf 107598678076773038304280644) (lf 3260687)) (node (lf 1269787) (lf 128107668971721) (lf 1941613) (lf 3514795)) (node (lf 15369347241) (lf 12617996333166656897094) (lf 141303419117745) (lf 105564391079976)) (node (lf 62125695672337) (lf 68725718556701) (lf 14093889002893577273406) (lf 136353804124246))) (node (node (lf 1302673) (lf 140200551866543) (lf 13208364209366475784230) (lf 3522863)) (node (lf 1810589) (lf 6241755205) (lf 139104127639781) (lf 3162479)) (node (lf 127005875314855) (lf 53332287332425) (lf 13651140117477859147826) (lf 1638472)) (node (lf 132504104607913) (lf 53332690034775) (lf 70927023611969) (lf 139654889193596))) (node (node (lf 1237139) (lf 1613893) (lf 66527500738601) (lf 3457353)) (node (lf 8191210140627843104918) (lf 53331750363153) (lf 69826572574767) (lf 3424633)) (node (lf 10994736874783114616866) (lf 136903762043033) (lf 1761463) (lf 116560715481146)) (node (lf 104465886920854) (lf 1008928926708973726) (lf 141304358904001) (lf 104465886920854))) (node (node (lf 10256632915856673923090) (lf 56630687899719) (lf 136905372803273) (lf 3490133)) (node (lf 123705863938193) (lf 5704933395) (lf 62129856946257) (lf 3441023)) (node (lf 11879702699) (lf 14967087323) (lf 2072701) (lf 123158724870216)) (node (lf 12953542829) (lf 123709890896033) (lf 3227907) (lf 12953542829)))) (node (node (node (lf 110511187435657) (lf 96111964126363120197550110) (lf 13134604257418583777348) (lf 3211543)) (node (lf 50031738724379) (lf 8560226109437932765320) (lf 59930565189677) (lf 3424613)) (node (lf 56627600613411) (lf 999917878962077846) (lf 9445818464107209818288) (lf 125355600674856)) (node (lf 106114751783085) (lf 123709890977949) (lf 140203773386943) (lf 131956428636256))) (node (node (lf 1187857) (lf 7084410014100092207262) (lf 66527500755045) (lf 3359035)) (node (lf 6375612447) (lf 14027432133) (lf 139104396091597) (lf 3309935)) (node (lf 3288670247) (lf 48933972287513) (lf 8389566565) (lf 1867876)) (node (lf 3959873587) (lf 69825498701855) (lf 70926889525313) (lf 3959873587))) (node (node (lf 14295441555) (lf 46734143692805) (lf 128108608659657) (lf 3260747)) (node (lf 53328528777241) (lf 12396716473473078755344) (lf 13503584177088541573166) (lf 3539321)) (node (lf 1351139265060642858) (lf 136903762026697) (lf 8658034777) (lf 109964048269376)) (node (lf 3691323417) (lf 53332690018385) (lf 141304224751809) (lf 3691323417))) (node (node (lf 118209782161559) (lf 14362935495) (lf 9150666052579048063176) (lf 3473751)) (node (lf 123708011454617) (lf 1744981) (lf 62129722499121) (lf 1245208)) (node (lf 12819226795) (lf 1810525) (lf 14020102025499227553884) (lf 138551887888456)) (node (lf 12953428125) (lf 8302034753247350751392) (lf 3350935) (lf 12953428125))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182637086088c931b8435b41758c9205d202ac64900a90036324800c8c67192431946278dd2189a2fec6970bf9198e34b86808cb31a5c32c46158d92185232bc6c90d8d18de36486ac8c6b1b2432b461d8de618721bac6f306e9042637981088a6f1b3c29b46278d9a14da246c6b509191876359848c88271a6420943758d0a0dd217ec66d05f9186633582fc857b198c15e46158cca0af20bac63702e9184631a81748213189c08440558c3a015201ac6190069182630880348c0b185401a400d8c1200322fec6050019000e2fe8002912f096444b428786560a1a43ec53f10f9221e2a088b88c2f0ca430b487f865a22c2438c543110d21be29d88ae90cf16cc43848378b5221fa184c53d0611207621f886e8f7f14f440e417d8a7620da087c17d021d1e463c887be8f8f0b34282463f89a6219a30bc2f300e20c6210fc617043d17d62fa800282f31bcc31f4049809205e2373c6e70f8e236a365c6f30d9506860d981a10079239e37886d291cb0c9c1a085570e09238e2ab871c91c313ac28f48df80fe0c7a46ec7c90af1236e222856091b3059445d48d7878a0f04401428787c20a1c18b48d5807200dc12148d38f9215f2468c12309a610d230bc6170069233e24b85788f230ce41938790919b095c1668275053d130e261851e910300dc08081f7110121ce2b285968db3028c1d946d78aca15f2338c5610dae1b5436c86e90dd619c4439857c9083210437348cb91760b2c01848c98a42148c164848f055d231e1798304918b0b14160829a91870bcc1938304918308ac114803c904f06d4413423d847608f401e48bf80fe025245ec6790da522ee00e804e91731b5c36a86d90dd21bac338857d0a5a0c0245bc2f3063522d612b82a4916700840a743b785f20edc18b48b18b761582325c6d10c9522be2278560915b03641f348ab8046053a454c6d70db21b1233ec07101be0c64301c3e30c0619f2453c4bf0b15229635386e4914711e42ed8562914315ac330c3910af90a9e33082a6913f0bcc44a489d87420df244dc6a1083122661b5847d00460a8244bc44704be225c219842f024e133c3e84897881e10443e848958a820e2c182488984ba222231cc57b0ff6141a0d7c2770865067e0d7819f0079066e0cd86390069224e35084169073037c1f346a190721a82310c53f094215ea305c60b0c41184e3098034912309dc447c409085d22362b0869d10dd205e40b83049117107441883068cbb197415348898812105a443c25d08a2107a442c38d11070cdc441481b84ba206a441c25d0605197e23d85228bf70a9c2fd865e8fbf03b43ef48538ad6169c10a88530af5220601c81af0486095243fc5410aca0eec1c5859710a215f241fc4190a5615ea35ec53f107d19e637986788c8703ec0da82548c2f185c35e864290fb113c25085610f9215ea43dc4b30a3121e62f680ff080d1f8e3f1863e834b069401e48778962109a43ac1bb034e00f2439c52d060921c626983bb0b3121be29d87d290db0b6c28344898aca15ea242c4850912105a435c2f3063121a61488041051d219e204843090cb15c40f7452f8a5e165a431c18502f6053a430c6eb0ce71b64339485f8306053a32dc26b084d180626985008473196c15342378c0219c41834225846e08e401e42238446089242ec3bb0b2d216e05681f490b304cc11981d690af11f442540b18162025242ac1130e7d214e2cb88518de21b92427c22f046200f2426c10b029d212e1b5856290931ce42a1873e908f02a424b884586fe162a163c2c7058a162a421c3691025210630086d50ac120fe2b284ad0af51f663ec8432907b15ac2be483b8a8e152414148398d921bb241bc409087e107241ac0ff06d20252419c53b0e7d0896112803c90631a843648674905f04cc415482d825e075a0bcc179019200f2415c22903ad20a60d18133029d188e30586228d3b1f1c34e4827834600f2412c6c310471ba434e4821829e042c08c481f85460a8415f82728c07180c349481d864e206e179830686130e3419c83088ffb0d8404a472d8ffa19c2393c727035206b43b547278e4e06dc3964819800a019a318c6e30c61205e3ea86d4902b0b9415148138bba158a408c5df0ac51a7e36c869e901f06dc28d480d8e6a1d1c2ef8744901706dc29048098de21a3a403c2150b2d201626a84cf100700d415386130dc6196a34ac6970d2920061f187ff8dce1ff637486908ff71f6c36147f98a06164c3fbc6f10d811aae36c86aa8c7b182c31e47f5871a038c1f147f38d361bc637986f08fe31aac36c86f68fdf1b6436b47ed8d4e1b4a3f5c6f70fd31b6433e47e78a4e1f9609184308eeb0cd43ba47e38de61b923f0c3970af91f7e07e803c8d971b2c29b47dd836e03ac12a461b8ca617fe01a85ff0c3519de1c883e2821f043c09d46078c0e19da3edc6e90dcd1f6634d86a78de61a9a31dc6f30c7517e600180350bea1b8c30945f7800617e42fb47d78d921a823eac6e90ce11f4e20484188fa3000c15385f70da219723e7c56b0af51f3617581b90a411f2e36a86010d3a10623e4c6e70f8f1ba436a46398c221b8431c4303860614a418447c58252135421847c385a60e3c1f347c187060edc1f147778eee0cb41a187748eef1e4419887768f7f1e0419687828f7b09ac18747bb83ba1d123dcc1db0dfd) (ReplayFast.packedGroup 6 0x1d8c2f4879486a70d4c089860b133e174c3a485e90e8617ac39e87b90b46156c40689a90e7e128441b85650a8e1d0426987d30fe6246a1a9c60b133e174c3a485e90e8617ac39e87b90ab620344ca832106be0d4c39c873b0716150427c49958dfe182c4cf85e90e8617ac39e85d3132a1ce419d838b0a821d2427c89a98a921cea4cac6ff0c16267c2f487430bd61cf42e9883b0a921cec19780210e9220dc27c839112c7001c030c0610e1520de29f873e804311f4135865b0f7a0a8414d82c9004226523bac2150e05182e23e856306be0d941a9860b0eea152c4b187330e761cf439c85450e621d2410a883692c707e44cf47758a961cc4305847d0ac60d4c1b2835f0dfe1ce439d873d0e16150417987750cde19e430b83bb117315143a4460b8a96267c45c89a90dfe15140c58747011711f42b1835306ca0d7c19087390e761cf43a4870b05e601c41dd81fb01be0c643998683042a06fc305863d03a2022c08e89629353152c3a38203133d269e29f84a10fa50c1618283e2934b053c4d1c84d027513fe0fd873289fb0eec33c86f110d6073442e44f98b7a15941dd84ff123613f427c87fe89ff1bd437d87db0d2a15e427f83e0932f12842b289968f3f174c2f487b08ecb1d942f4879e93431d842f48788922b150448a4997932e15e24cfc7b90e6926762918521030a266e24784f28cfb0e3433e499789a61b943538996933306fc10a81d0932f102421e8430932b25e42f482f08f731ee439849938b6e2172041c0cd01050f7e37686570dca1bc421e84d30c020f7c2c949918052025234cc85110e5091e2b284d30912248437282470d31263e071856510030e4440046618aca198249ac27706560eec49a852b0a621bca4c6c5e31015262e25f84b3055d016602c837c9313159c24e857a930f0e0c1dc83e29137226c35e4971871225c24c2c38307720f824c1c7c909111c962518724930301ec04a445d88ba109a4bfc7ed086925f636a8823103925ee06c825492f317ac2b1497786760e2c1f149758b2e20241f1497380e209dc45b46558caa1652121c6f51046105a068c0d1048523ae20b88eb051d224e2c18531112525c62b4857c92b7134c4ad496f8c6e19d24b6c1670a4525ae34f86eb091125a62d384888fa710f43e9496785f20f0426982770de5259610888028d0312644b2419183221a0440189658ace15ea268c4d709a2200a400c8010af9258e007814e92c30b5422386008cef037c33b495f823a10d2182c3050d21257625084510c71256e36787f1086922962508891114a12224acc44704ee0a4a4abc695050e0c023ffc5790ffe0f8231fc43d0c7d2246269889091bb23742b04955924e0c724a9c5930dea1f6c244495185aa0f92139c2c504e5253e367852b085d253613784269297015c04249458ada25124a4c2f3062d251e26986cf0b3215b436349458ade200a4a1c531085d25062b785928d5b0b6c356417b88d6109c15f85230a3205ec279493f84ea0c72425c477109524f62208409126d24ee2518502860b1f54182493987760f8249bc67b1046107249ac42f0d5e1aac33186f7062e14b448d46018b661802499c2f3060a0c5c498c7d50cf524be20b892d90620c02495c2c704dd24a6378885c924f198c35749258caa246a050c1f503f20282326c64d04f106960dc81a491e7065443884168c3709e4327865c8bf310c421781210c3609e2261c271061d0b8e24f88f280df0be417d87d080db01bc03685f8836706cc17184c292471fdc280492189121fee3fd8502923f245c256891d8fae1bb42bd491b8776164a48cc57b0ff6140248bc4ad08312016283850305b60b4c40244678e6e119c3a040bf813e02fa05dc0bb018a0f8a48ac56b0fc1244e39181ff0e15244610a8594921f13442ca490d88221c4a485c4cf085d242625c858a920f241c26282ae920f1e84482c4bf055d240e3a184b90e7d184e10e821b0c25104620886fe8da3141c36882db0c25240615982b1060523fe18282b7060d0e1e17a809f070e0e041ba48fd87020f1a208c1eb08210e0617a8373060902fe17a838107720dd205ec0bd017e165a478c571077e23c2368c5070a060b4c36848fb8ae2085c26b85948823104438948f98df218dc21748f7892e162a208c4110e8923d6269859291e7102c20c48f18432165a3fcc44909a61fe204bc097076a0df232ac7f70a0508de11b865491df1024221841891db0a4420e88eb90461952474c6a50839220e3ea88828823104445cc54b0e6122c626284b7055d22be2b8820b10b921fe24784ee90fb015c0414871904a140a3bac33b071a0c12382c57110b91c0e2b886ce8de7164c374c7eb062d1b8e0bd84ee8dc30b5c16786c68da3134411c46cf89a61652366c6050c9e09ea364c40908651b1e1dc83bf100510460ef86fe8213054c20881088d6f0bdc18246b584061c2a359c4a310e11ab616988028d331bc42ca46978d120f1a345c1510bf11a160ca850683b707640ed86fc837b00dc0de4681832212644014347868e1dd4381434786620d1c382466d863e154c140466b803e0ba402746658b7221f2322c53910fd000e32280028c5f191431740358d1600d2307c68b0c1d1946345865085fb1b4417e462b8da218aa327c6d10c9d104e37184128c331b8c30c42398dc608e22fac6e30be9)) (q (ReplayFast.packedGroup 6 0x104609e84108033006414940eb81f603ac01e49ed8226001a4f5c3570ac527a6026851a803f007c01e47fb8ff615ea4f3c9e70f4211543bd49e788b2113c3bc49e5826600f24f1c45b08ae1de216ec2dd07c109b613682ae93c3015c03249df823a277610481d693b70e841d682ae93b30c3c163827093af1f5c20b49d5808e01340a749d388a61062159c3e305660f922f3c2770bcd274608e806b03ad273e2dc85390942113c4a349cd84ee0c5a4e5c56b011527262528088938f12941cc80889383129c2bd49bf824618fa4dec2f3060b0eec18248618a820974250830110c215e24dac06b06391f2e3e58560935f208c27d47d9881209dc3ec84fa935b1bac34f881c934b1cfc38984570e8921c643887d2933f1bdc36741d98e6a0764398499783ce1cd24c4c56510b925d63a186cf0e8125ce250841e92df239c42e487189a621c24b5c5210586146a4b3c7c90d79257621f8560928f0e2c19c88dc922f1fbc2b041738b2e05cc2c946bf806a1afa327c39101c60eec19589748c0b11dc2b1458586d21612248c49103e916fe1d0858a832316fc0c8417b897605ea143c5a7122d06661c585410b5215942be86e50de2246c191867905e60eec18b86eb0ce60c043778695050e21740b9886b01860f8c1f080430c0a193c13d82b10c12199c26982dc832306640c8489f8b66251a123c5a7048d0f7e2d983de86a7111c1a9457f8646227a199c3330afd13f619184fc924314fc4ae491f8a7e247a2bac5a712410e1e2ba8386811714fc045491d8666247248bc53f132d15be2b789668c17169c3054891887a2242485c32512e522be29f8916817f15d405f4109838204223b2c53f131113ee22084fa8ca716dc457445d864e21aa17bc7a90ec90bd64d7871284f312e422e417f82fe061c24a400385ea0bdc0018653054e09e4485494386ee0f6a445c05701290c1e4b7830690230c9417985430812110412e888a8ee31ec43b8876b88f2158a012c47104d60a6c150804700491b4624f84de8c3711cc40845e785aa111c147458588f2179c2b1440b806e0074042809487b30e6c1d182ae8707098420e434b8a960806043899e819b25ac39b40a183ea0334050416d888e09dc040c6790d4e250c18d4061935a26bc38989a50e8a07a439a89b50e6e0204030414787760ee430d40818e8a125c10087390a7a02041a285b30aaa1d04222834b11b6047436986a70de210c4295891b1365018639b80810e8a0d142d981470e7e15543a0844500c21ce429e88db0da61b6c35386f10cae0d2c2808503023a0b4c16d84310a56103c2c9859502da1b1a1a5c5b30a7a236c36986f10aae1cec1dd834b00d61dac0eb40618e8a0d14043806104010d2e29e886b117a236a0a3c9b70b66113c29d888c8103134c4db4061892e16cc04087470aca14e4089800700c215e437587ef11b626da065c7db0af1020645883a10f7a0d2c13584c508ea0f7427a858d0b0a044c003805901020f642aa80370456032c14182f104aa075c0a3829e84031d141a289c10e16037c4df81fb04021ccc39189bd0ae216cc29d844f1376271c2b08383071e1b4c36d86f10cae23c447d86d1032e1344401840b0c39271e2d9853b089e158436e869507c60eec4d949c58946063c28149c388ea109a4dfc9bf0e8927063a28203137f1d1c2b28665137b1cfc23a865a936b26944da89b69377128425189b993561d1a4dbc5550e8126d649b89b38aae1cea4d8c38d0d6926be0f58744935b152c4d248298d561bdc38140278072009c41449ab84021c8a412c825134d26960438993133a00844bb8736933b1d144cac1e30e6101861c8806093271cc44bcc1df0e2525de2a385490e8225ae39d8937888e134c2d989348d932144381437d88821b22040c05b01020f641be461d82aa187216bc2d707c906be2208409035d24c60e78432924b096c13087d0923b1024220825d0a8624dc4b9488984ba150c20e47f38776264c29683168edf1dbc2a5899e8edf11e42a280210bd206dc2b185470a961dbc3f9851b0a420b0c176803912391fce44485230fe613cc15582ed123b011c4d24889891e13cc3f9c039004e218a3e6c51b0a420b0c02582ec8edf06dc3b7814f004e00e43e682eb09e6123c291476f836e26741fc82eb04aa060c09d802710991c360b384ca8a6f0c6c33185368cfb133c0aa848c8b07198c351457f84ee01c44aa842e83ff1c340ff872a89f7150c444435384ba150c20488890d3623ac35384fb085d022e250891d134d02262c185250afd008645c80210aca15c439987470a9607ec4cf40218dfe152c4cf87b90ede0d4c23e855b0a921cec044873906be20ec2b185470b4617a440680210e821d0c39f84a10fe50226398858d0ab602243a3880d0cfa16cc3a181b70406022a33ec0890e8e1cc41dd832f0cfa1ad2044c32f0b520222041c4a70911016e02d80828edf152c23e873d0ede267a3f9c43d09a62492107c20f09b61652182c0e3071a0c123cfc365102502261dd80888cfb0bcc33e476f86ca25e2396c2150e09182e29f876e81130bcc30580890e5a2252305c32f0c150d4e2a583528edf12844b589a68ed7082443345db8bb617a42ef87ae8bb71dac2ed876e8ee31e7c3b885cf0ed51ea62f385eb0ed51da63d485e90ed11cb6498886a8c17227c396897689f3) (ReplayFast.packedGroup 6 0x111c36782470dea129424c87db047221ae1c2857c84170834398820b0dfd216e0eb807914321fd608880068417082c399820910b6075c03c82ff0fe9216e2a58a190aae1cec0f2811d025e04dc09987df05fe145c3a287410e6e0c9c40447df8fbe28641b38023012a015c00348098422112c13b859112fe15823fac067000e043442d42dd8e821c8c16e87428fd7129c26985748f830c9413b88b7124e10d2334c4a310e1193e35e84ad13590b76253824683cb1cf42c6824505ba02c437f806103ca1d0c2dbc76f0e2514de030874285bb0b740f4874485bb02c437f42c58bfe1b1c33482dc84f324241628278814b00ac0524517943a1d12058c0b10e91107e26986a70de2253a078c2770882102431385370d5224c2058c73d0e6a1f04078886b0162275c1b185470a920a0c3a38731041a16dc42b802308fa107c1518517109a25922dbc5b70e761cdc3278a1e8f8303c443580b113ae0d8c2a388a3107615244ef841f86c60136011847d11320a8c134804c81e31ce450180f10a92245a1abc7bb0e6107f63dd875281e31ce40788734809b0bc401c804d13462752078ca0301e20c8c4d440f1883e08344358a0301e2282445185470a9216dc39d87430fea1d02078c41f041a21ac50183570a8e2024141870b114616dc0fe87c10e761ccc011847d11321fac151806b057e0bc4078809490131524501435786ae0dac3e0c70b0e761cdc0fe87c10df6198c4a48277140d1a1622884a305aa1a123fac86710121fd2504c0a306ae0dac5048a078a8e1d02501c9d70e69223e21f888e93af1eec20fc0b10e61106e20d8527083d263e50687448d23134c34848f789a225142ca407d80fa0c7a3fac3bb0fe922f609181ae90d702c40ecc1d90e25206e33a852b13ad205e132841c8f2309740be40b181621d22349c2f30a7a112c40b85608d231a9c37884310a5623d22f9c543103502c62a580b0849321ac51040b18e7a02c439a40e38ac2239c47a40b18e8a15540718557016209241a6c32d0e75092639d83bb141a16dc385898f0e8d02c62ab80b100c61e42058c06301c6155c503873b077602c400e8023069a22f40358859007a017411a882d000d02c607185570e760eec50685b7140e0174058806b0e821a4c39c40b1849202c2159ca030e71038e07187348423112c13b82b281c715543a28691144a155c14185b7140e092429d89b307760cb43a0870b0422102421f80e30046158436a86dd10461a541f283e3059a0dfc151829d08f6095c2f988f7082d1a46348874493ef008c4fb49bd82262592348ca250aae0a0c50382490d2226f4011873f13ef09ac23a82a0937b155c108873a8d2328942ab8a0704921e444de89f70046044c0038079012a0364348873893ef1cec1dd8a1d0f2227da512c063144a1d1420a88490aae16dc3c88741087e158436986f103fa1f02512ca0700ba10b2511c9ed0f450b5e22582d694430c7413b87728fe711ec3a147778fda10ca16bc27707760ace510856084230eec2db87450e821cdc3858777089609dc50580e30fe624d44da852509b2136c347859705ae08441594a21936a1b4a4efca130e811fd619187f4936b19e44da89de92ab06bc195827712a9287e031870a8187030c18c4a1d8a7a1ce23e0c7330ca61cea159c2b30f82200a50dc409088622ba50cc9f50e89285e1dd8318849309243a44a15908215f2124c54b04910c1e179825d060e2242504c5b70e761cdc39c870b07762822509c0cd0e8526f642489bd0f090926124873c93bf1bc44ef4a0f887e2102124c2490e69277e33c86a7062e14b4298859713be10ca124c2490e89259602f8006917b259450685b70e821cdc39d844b04ee158445e831c941b14e43a34a0b889609dc50549f78fe61d024b2c3bb0e750d365068740849309241a683610e710d36124834d0776283c39d434d849216dc2aa832112ca149429487410e6e1ce4225834d0e7609dc49a806314160c5c26c84db0e16165c33c80e304221a3c159898705ae200a4b2c5550e8209244fb8a0f06421fce2db87370e161cec13b844b01c6282c2b089350da61b7426c84db0cf21a543f983b705ae0acc4b24a0f869a1ce24fbc55713ed28362db87370e661cec13b844b1416194a124c249141e0d5448b469388ba22f4349491794061cea349c561087e10b64f6873e84931d145088a0f06aa155419089170e761d0421682490d231cec17983bb0e8228442db870b071a0f8c34886930faa1fbc180856111b6095c21d843f0e7e240c213442d885a038c385442d8b6e0bcc1dd842d141a0f8a48bc5550e82281c5088a0f06aa16dc190805d03fa001c08987330e761cfc329843f122e1bda4f2c9e503ad10b634786930cf21bc43f783170b3210b42b04a118a7a1d12507c2ff0aae0db2506c38d0e1524f62a1893c925b102412e892d0839282e37d86f70cc61fbc18b85290ac1282613b80e3071a180c4a44a07940228162a58744940706643a3493d84ba24f2500c9f50e6927fe29d84570ac127f61dd845c93f716542cc856507761e624fcc6d30ac127de031836c85af038416b46518ca218b24a4c3bb12910b1616289f293eb079c38949f384de09e2327c5650c9d1fae1dd87050fd621aa4dec5b70f2626f4387495785e61bd437d87d50cc6255a4f8c05d000d27be14888690035))) (q (q (ReplayFast.packedGroup 6 0x924187805f0876151439f84090e76001c39b871304ee22f435486af1046198c03982f70e8e03fc1ec88af0e4622040d884b50052095441a81f702fe0342039c105074a0eb41d0873d055e0cac1dd84830d260edc18b80730a52249420e424984e20c3416382bf10f21d0417b87a50f261c3c3ce883704910bde3a3873d0e761cdc38988bd0fe208da124c2370dea1f6c137404d848a092421b854705f21da42f485db0f520bdc026854909f1013612283630a8a1dc42a38311077608dc14186f50df61f6c331804d0ef60cac13b83170a521612026c54706c6152c026458580c609bc38842f986c6158c23c874280df0bec17c806f124a1a3221bc24513421e2442b81b708f2161421b896b0a420bb401c89d5003a21342a3854b027510de42b84790b0a1e0c4f584cd0a8a1e043c6878f0b5227ec37a87db0f1e0eec2d4856508f2158c19087730a8e1e1c13b89350de611042948785091205ec24b894c8493177c42b854710b2199c3c487730f0e07142a288a3036e11e42c2878f0a920c843c18781077609dc0fd87570ae21f34266859b0df61be43318637062e092429881cf086d1f364b587cd0a42095446a82ec90b723e42cd485986c6228c3a1484983ee1cca421c99d0dfd20fe26a8121086920ee2b8891090630c8c44a4817894e02222b3c567093a15e2349c3bb0639030610c81f10182165a267c4cf0d25091e22782468d3b1a7420d416f842e07bc0b7859489930aa415684c88adf20c42b745f38a7616b425185f2902b0e442dd8a148b1f12b42c746a18d42106a3d9c5b911a6236a058c0fd01d602c2380c2d105b223da15bc2b7082d1afe35f84de897712ec291426d84da1c02249c7b309261d2232fc2e90cbd124e0f48492902722c448384b30f4108fe064823e879303141e447e1858e131421347df888a10c2249c5450e890606249818109dd042608f81088ad315042b447d9872627222b4c56910d51ece0f481fc82a707040a988648f570c9c39d435f8a761154198856084fb1d0413e873a80ef01dc39c402586be00923cfc30f04d20aba384c5650c41082e21e820a8a5f15c404c83bf0a5e07c2333c54b0e990b7e304866705bd1c0625d84268d27103c2174619878e18643434065814601922eec53f095a226a252c47b034a21320fec1fd0e890b762698447085d07f62c682450d261c0438381fd0e12151c239883b0162161442189f70e8211cc2b185a30a96152439d87310e8e1cdc106856512ea1be431b874309a6111c13b842f0a4e045c16e449989a6159435386ab0d821bdc281850511ea126425282d911ad07f63498707048a1634380873f01621e7c3a385dd074a1c240fe89d88f3f1c242c28a070c17182c3a14709848a152c0ec470780261ce2380c36901611a4e2a587b88d1b12ac20b467d814601a200fc01f0539000e17980028c4b14fc31244438326110a183c543060d16d622085b48b5715042d546698662282a1fdc49b07f519861918948801b098400646478656255a312c447114917ce21e88708887110c3344307864a0c1a2dac543125916ae2dd89468b1f14fc41f45558b5a268a246c4410fb10fee2b9867c86af14f44a7434b8a86205a137c5a90cc1091e29f8972848714f446142378b522622105c6cf0812090a0fec47d0f3d05ee155817a83cb125c24441db8d1a0f1a009c07703d2076c3a2400d805a004c00688e883b709141a5807681cf1aac4cf407780ee16c407381fd0aaa039c0f280770b4616c42da85ab0f6628643d6870905fe076c20a8247058e189413741db81ce079403b85b10b6a28643d687090f46076c3be8367004620542ab828283b701dc2d880e70f56155c408873a832b136424640e780ee16d40f282450a96039c0ec85850e85039e0ca876f0e0d01de03b83570a8e01dc1ab823703b607942c287430e82082c0ed823703ca0da42c784731026158c2a4883b01ce1cdc01182a307f6025402b89ec81cf1d1c2a0873b064a039a2c7c1e505fe212439f89270e8e210c2c7847d0e6d163e39f85490e76111c13b841f0cde15be19285f2849b0b4446b423780ee1ee20edc077048a07620cac1db0e0101de2aa8a050a7a156c4d686ff041607943a085570e760a0c19380770e6e0d9c01188150e86134c22289a311b614ac2b886d30db61a9c32b8431023a08dc3918195041e141439f82cd08ea0a8a11bc7330b1e216a107c195127501de50285570e760c9c17987410a7a26b410581e505fe0a1422582770422253c36986d50de2107c12687d510461d0c107859509b201dc3a3856f0e7e097427d8301057608da03bca050e82082c29e844b129e1b4c37885570e760c9c13b824d0b2a13641078679116e08441e283c1135a07143498393046e097403b873e8c4b09143d18a23000a01e402e81170fbe187e42c82048b1f075408888590fbd15be2f0892b048d093629586a70b1e26d2123c46f0972109a11bc2f311ae08dc434407784b208e4089861f000e014403b40e784ee0bcc2b2820b03ca0f74073419190221e62073c4d3088e091c2b78917083e1bcc25286250c8e1b0437283c50fc2064412685050086039a4d6c54b1431268e36788e711b525fe24b881c8b1f163c217481588f62052493c43d124d1f862a087e0929f0cf42b0493185e60c944e649278942091a48bc5650a82) (ReplayFast.packedGroup 6 0x78c37f85af065a07743b48131085a1d1c39a84fd0cde26c4463442d85e60eec2b28873071613f437d86470cde1a3c331873706020f84330802308d22332098c1dd03c2078c2d787390dfe1c4c39a880f02621cdc42a835f085921560ee87350b5e1b4c378872d046e1ccc0fd874682630cb42d780070262044439e89ed0e461d0c39f886f0946113c369879f1251203e0f1805f0dfd1da629d853d0e721bfc389885512c9010e02183e08d2f17b407f82548bf717ec34b46898bf61a2235fc3430ac113a6288858a887317b4407413588c2040441f80ef05ca00f42748135087213ee2a9827e89ef16ec1a18455142912162f68768818b09dc204825d0a861b4c36a86dd0cf21a9c4118659126222dc0d7842f09f621a414780c502e2121427b86be925711ec17282a4924f0e942c5420582b60812491c4d311ea14041da82cd07f90f4e07783d308090ba60dc82e882ef05dc24a48c988f606dc46449178752162a16bc3310b5e0b5a488c4d312461c0a3fbc5b30c021fdc381490788fa0d942b148ff894625f247cc09b013e1f4247bc5a50b2906860d0851e91d303bc080803c91cf239c2c948d587960ff2469c2e50545233e17584048ed30bac1fc8768803309dc00c485988f62162461c39d100f0ea415742798bc209e201bc037100d22fe0238404915f0b9441fc5ed020203bc41f48a587361ef2325c64b0cb9228e1d1839b055d226e3838734912b0bd437f489385c2101a440c2f311fe235a0dec03b037918460a8818d0242085c26d86108e2f27d438b487f83c21cc226ac4d5031e1412338c3390a7a16ec1c5867090f70d4446f487990ea2322438c2eb109d012e200804b07f9177e2ef84b30b15170e2e188da90d70e941fe82e50972276242cc2e50a4520fe01e887509d214823e5c36701fe101a037c53f00dd12662d3849885ef15ac17b416f8ae205ba060c57101811e7e29287ca84db0aa413646258b4e18922efc3590f3d10862ef84208d0b112441f45c78b8e1a1239ec47b10b11b8e07d86e28acf14fc2b347098b4e1c222dec5d70b7902c601c80b08be315dc4c743dd87ba17c22f7c3dd0bdd0db61ee836c87630f741d843af87ba0eba176c3dd05d90bc61ee82f087af0f741eb4405880a1cf21ffc3ff0e79100e201873c8803100439e43fd87fa1cf2203c4070e7903f607e873c8203040439e40e981d21cf2076c0ed0e7903be077873c87970f2c39e439f873e1cf21cec39d0e790e6e1cd873c87e70fcc39e40ff81fe1cf21a4c3490e790d461a8873c86cf0d9c39e43f587ea1cf21fbc3f70e790fbe1f7873c87f30fe439e42eb85d61cf2173c2e70e790b96172873c87db0fb439e43eb87d61cf21e9c3d30e790f561ea873c879f0f3c39e43cd879a1cf21e8c3d10e790b86170873c87470e8c39e43ab87561cf21d4c3a90e7917562ea873c874f0e9c39e40f581ea1cf207bc0f70e790fa61f4873c8bdb17b439e43f187e21cf21aec35d0e790e961d2873c86d30da439e45e18bc21cf22e5c5cb0e7917ae2f5873c8bb3176439e434f869e1cf21adc35b0e7903e607c873c8ba3174439e45e58bca1cf21acc3590e791386270887a86cb0d9439e48618ae213fa42dc5c10686236a42cc1b7115506ae1bf88ce833b06ac0ce803c90af0e5c50a4839887e26da41ac18502751f2e29587ca885315ac29c85b913821f24214464f8b4a193a40dc5a512ce0d7a40bc5a50dad201e03d89908fe3159422484a70326134c2d386548fc7119421c479f93b61e7a3e6c1b70a3d1ea623285e3036e12cc270851a809b054c026479d8b0e09523c3c0eb01291e0e2f188a68ef70d843de47738ae215523b8c44b136d1da646082548e8301ec0eb441f8d4e134c222827712be107a387c7e90d5622dc0e7843488430d8c210856e8dd3085427f458384ee22dc2c184fa80e715c410b84db00e51b8e0da88ba8d67042c09c4621826210e205ec3bf017a0f8a20fc2770896134c0b6806b0b5a277420f45bd89d608bc2d04337871616f42a0845104ba12844498336885316e431042e988520ba2349c4290dc5060621481808d1b10a443f427984f21d02345c9f30e81199e214897482f710a40bd4135826a1d02098c1310e8113a6274874089c313843a04137826e1d022a6c54d0e81154e2a9874088cb11943a0446188c21d02234c4690e811206214848088bf117c3a0446388c61d02087c429021d04e6214813889df10a4277413b885204ea21cc4390e8113b621484ec89cf139c3a044f1885213c2141c429050513ce21484f288ff10a423f428188520a022acc4290ab10cde12e8543066e16f41c5886110360c0232fc7db12d119460db846f0a4509ee13d86510259039607283e68c4311641ab45db8b12147a2e4c4730ac515ee2b589c080ff008c03f857b105e03aa2c7c32d142d02460758091105d16161b089f68af70d5445f44218b16108418742e985d200e423d85211336197a2b7c3630ac5151e2e4858a8a5f11b432d44f98ae2201a23bc56f0d6510de1c6883887b30e5c12142f9843214ba17bc1f10fc615ea163c5b90c4109260fe88b882ff208c3ed858e81131f2404440d1872216f440b407390b6166c29886e8809b15c40f888650132026c3454029809a1d0c39c854b0e62151c3a085e906c615242a388b90ac611ac23b80630a96)) (q (ReplayFast.packedGroup 6 0x1fbc02f8007136e0a0c33487370856008c252886f0e8502c610489b3136e152c2a8874502861d242e283bb02ca08d401e801d016202541b0873705ae19a4292885c82cb26cc3a483bb0b8a017439982410ca60324334873700461ff20a1c7390027004c3a44141803a03f404a411984ea1dda048c25d110a19d43eb817c811f27c4385407f82b6046202ec05d011e050a02ec55700ba1e1c03c800702820514413814f02ca11ec0898111140a01fc048833900ba1e1c03c806b087614f417f89b70ab60234033829503f20824116834d09da0ad440e87490ac2161c36987950cf227f20b2c141028a209c0a789b7140a01fc048805d0f0e01e421d811305fe019c33882030f4a06443bf409180ba05040a28827029e28142ad89b701fe0244089816508fe15443d786970bda08361ed83771182074e175840682cb01743c3807900fe0bfc048806703a6059439d41d381fe15a446080b708bd0596502807f064e05040a28827029e11ec17f8113087626dc2ad85a30bca176439f840905721d0a048c05d03a61e1a02ec141028a209c0a78a05136e156c14e800700f220bc0eb855100ba08840b284f101220d9c23f81170846056424a82070bca0832048c141053a001c03c8145105e00f40488827029e281403f82ff0ab60db423a829711b204620b2c29d000e01e42a8814103ae01fc17f8a050ab61cf41b68164853b05040a28827029e01fc17f8a050ab626dc089829d0e7a15441b6872503aa059214ec11301220c840a08145104e053c21d8a0500fe14f44db855b08fe0d9c14a8209045a088415a85610da61bc41e487490e0a219c3ae42958a7a075c12a806b0aa2168c2b086d30cf21cec4fe874884d30bac23f4141828204bc0e9c079000d05060e98140841b230c2c541ff873a0aba0a0c551026603ac0a082550b460254190811d00fe28144db85570e7608343ac86970bca07fc39b420d8e920bfc2ad81990e221d1c2f1874280ff01fc39c896502162134413814584561d0203fc9b70876083403f847b08ea0a0c39c836100be051414e82cd04d2154414a8007140a156c15a8833136e0444178820904420d341fa84ed0e86128c39785878946134c395832d0e1113b63d387930f421d6c196877287eb20743d387a10fee1d6a1a6c55b056a1a6c41186f10daa1e6c1e442f1940a156c32185ef0b0e0c3a14ac2f105820c3a134c9b700fe0a0c1b0829d01fe0b9c460856907ea0c3a0a2c05f06c211d423d807f028a053421d8257000e0a54134810d022213b42a88a050ab60ad4419807f136e193c1a685608c9f1b54411817d0e7d13b64db80ff13020c34031840707fe00c42ec83db0dc60ab4460803d09da0622106c1450e6e1dc43ab8a05143a05342ad89b7000e044408985570e521e1423f87810aa21e3c16b864f01fe1a5c2f6878d1182080c175820d0dc51d5e50289b700f2155c50e882f03ae15443c080eb041208843c78331012a1d5c16b857102ca15543c447718ee21eb62a887488ee3155c39b873b00be1dc41ae80630f5a001a3d7c0ff0d2e17b446788c08f5b03fc0a68a050ab626dc088811308fe1a5c2f688c105d6232c2034771940a26dc49b82d70a761dc23cdc32d0ac11e1e41787868f3310242208888836b101c05b88ca82cb23040da882f01d617b424288bb02ca02cc10641438286007446081d6841b00c4165820c8ee31d0c237873e8eb3008c1b380948e23111427a82b50e221b4c3a483bb0d211c4628b85608ad309544c0882687931e543cd87030eb107fe29e8557136e1dc41ab86d30daa19e43cc87db0792122436b83970ad21e5425381fe8ad319e44db8277083e22dc388806b105a27c21e4c5690f361ec449882770fb21a0411c88b70d0e0f223ccc7af0f6e1dfc20f87988e4b1a5c1b3847e8e13158436986f10b2a1e7c2b887248573145c3a384a108321a7c41186eb0daa1c242b087b4856b0ad42e085b30f690ad63d685af0f610a3e15c82b5051d1cb607e80ed007913f607e82e70809117e1738406876702dc1d943e188061004172836e85170d641728406841b0aa4170840301aa0f6a0e6c1f90e1504c622f873709fa1d1c098820d0e6a08543998a0d039a15941dd832d0b5e07e4385839104de205437286ef0cf21a5418e828b07c1117e27e87470aca04c41068735042a1ccc19681990e72117c39f81e103c61c4c37f80230cca1d0c0db847b03ee208222fc415050a13f43a38565141a04c41dd832d0b5e0bfc407845f0e5a196c1bf84970af207840e681e30dca10ac33c893e901f0c4414181e103c610aa3b4c1e10e251cb63bd858583c61bfa27ec131041a0854216445d8d6a1cd2021c04307c510b639981c983f61cd2098c3bb0b5e0c440f081e302620a0c0e4842d0a4a14ec42e8669085510b622e8565085a1d1a22ec1c9062204c414181e303c20eec19685af10ba1bdc33487ef0ac210fc215c7390dfe1c4c39b85850e7d072619685af0a7a1cb43a3856509fa27e4179853d02620eec2d7885d0dea1bec331845d0cc2072421586268e5b14f4216c13103c607840ee832d0b5e1bfc38987350e5a10b4369472d838a158446d843b089610fc3a189030e6e191e0db873d0bc6146c011884d106910b6378872d09fd04c60f087130b5e0cb40ee81e30ed204c437f842d0e8e1cd443081e10e26) (ReplayFast.packedGroup 6 0x15143a481fd0391008639b80250dfe152c0108992804b1cdc1b5802482ff05fc36141b183621c8a0d5c3ad0f0504ae1b48028820f152c4c940e7804a1cfc27a80e70ab6041a073c55b01ce00a437f812b0e6a174c3a481890a6d04ae0d581890aee09142a283dc8053152c2ad80290256039e2f585d101cd04ae2a280250e7e00a40d581890e860cdc39c82d5094220dc2d187490aca152439d832b077604ac3ff41b583ee1c8a0c4c55b0bd2173c073c73503fa1d22014c731031222e4503855b03fa1cd43b5871301ce1d1c374802881cf1cfc2ad81fd0e6a152439d8025117a1aa44118a1b01ce1c8c10a884883131cfc012855b0e8622e4083c1fd0e6a152439d8a07020e18943a340298e7e00942ad81fd0e6a152439d8a070052041e39d873f050a1d0c50981071122062435489af0e7106ae2ad82491019039e0128549140e22e439d84090aca09dc0d5874305ba169c07341ab804a00a627a8811005105ce50f873882570e4450f4025804a1cd42ad8248804b1cdc09580248087010c0b982c482bb0ca44404025940e1d0c0ae85d30e92134c122855b101a15942f585a30a961cc439b89a90622246c0da82830dea1ccc3ea80250e26272c0d58020836b1d0c0ae85d30e92134c122855b101a15942f585a30a961cc439b831112360a0c37a86fb0faa208c34a8025134e17ac2e98749077609142ad880d0b4606ac37f832f0cee07320d5c7130e6e021c44c842b04ae1504179838b02bf0c8c180402589a6159448d86f90c6e057c37d86630dea1f6c3ea831105060eec09e89bf08921f9c3f2873f0a6200940d588310e7106ae3bd81ab0cb5009637f80250c2e1ce20afc47d08e21c4c4df873e82bb152c39887430e6e158c233847d08e21c4c39f85490e7622e40ae874710c2158c23e871308e21cfc39d88b902ba1d1c4df86ab0dee1ac431e84d30246057c0fd8733042a077c4cc859b0dfe01ac1da80ff012a0a64202415f8b66246a0aec9bf0d561bdc2698565036a169c48d412b8bd21812092c8850cea1f5c3cc4107894626aa001c40904ba098c0014015885a1d1a004c64b04cd000613b8331081214ec22a810700020c0c12588ed0d361a9441180150012077435386330daa04ac0d7842f0ac2170c31581710b621aec0ae8161090e137a083c2770662102429d84550496107434d86a50d46208c0ee81e703d21a9c31986590daa0b644f781af085e15842e181070c1a04942d8815f0c921b42125c4090a76115420e882304961b541af43038a7611541c142f187722502029c05306350b6609589ef0c1e18b215cc5510a9e1d3a15ac57103e2054c47c42a784ba0cf418186750fae1e42151c9e905d90a760cb886c852f08243ce429589521402143c73102621cea13ac2d90a0d09a641388aa812f06fc10a857103e2025c27c424186f6033c1eb423b89ea1c9c23d851a80df14c403742358bc60e94457828a84670d6445242218ace15e425582a6843703ec0dd804e8337115435f88830da904de281819b0a01023609b84690119083e2f68858833701140cd41f98bae16f44748402825710bc21981710255075622488d08373281c4258164836b048c25084530aca169c4df82870d4e1aac1bf86c10dee248a0cec3a113b1064626985a70aca09dc21a895b0412086c12a818b093106261d289d882cb12e4235817b1299023e2d3808e828300b40158133837e0132097c5ed11d20952076c8c104a60ba2058c3f107e60952047c6c90af5023611588c1104e22ca03cc1ad0bda25b203bc47b00f1018e1e6839d0805017e07e81b48027021c00980770f59004e047873f002626cc1ae805f000e018c04681110e4602c44db8409140a156c419843f01da04bc2a887490b6204cc3a383a5080e0c3c2f082570e86128c26988f2825f0b9c13440ed811e20cc4d98311136e0a0c058819d00be001c0888723025e1cfc0a7816503721cdc3a1833111fe170a058c9b7002626cc047873f033a017c003806300f6044439185510e9200f40fe80b102661d1c1d285b1025e0d740ea830f04ae10ec086814d02fa062434f8823099a1b1436a820f06be0642031c19d00be001c031801306ba01740a0809501da00f4088861e833b017c0038105011e1cfc4d981c5027a003c01187370aa226dc3a48409088209dc0fe85b110660cc41af82110da61b741e086a70cb20df4217829109b6136412d812b0c5e0a9a099c1fd10361cdc23d860b08d1023e3d68113000e017c383407980460d9c4694013811e01e44f6808f00f604cc01e819d002626da0cec9b30aa21d241dd854b0e8a20cc19685c5011e01ac0ce4133936615443a483bb0e7e152c3a28833065a1714047807b00d604cc0cec43b0ac21b4c33c86f1063214b448d89b705ae134c0c8c7f30e6d04ce4d980b100461cdc16b89b6816304cc0a7818b034a06743a187230be626da009c01d0e7e152c3a2883313660cb42e28013011e01e41888283087e158436986db0d4e195c0b28737035e0474058814f0e4606e42e3874282cb00741b082a3000e04bc4ea40b180f21fd2009c7390aa2004a047c0b1105a023c4d981650e720c8c179854b0aa21d1428b87490b8a0c120b2c0b1105a25920a1c09f0132200a058c9b30622021c09e80b1007608cc11d873302861d2432982ff077607f42d886f7065a)))) (q (q (q (ReplayFast.packedGroup 6 0x178400082cd05ca0fbc2a8804106ba1cdc024873900eb1784484854d004216742c581bb092e09dc03a87a30ea207743b34075881211042a1825d11d501262d0850b0b1501062a7800105c2043415785e107de0bac1fc802107c20dac0a7889d0a16168411280ad040900062f0810d008200042f085a1009213ac2a8872d0f71012627585510bc20084086876d11861d2c201872d0b09000639a80010bc2043424986ff01fa01062018063100d000608685e100021ce41d2836b06ba100c25f80c9020602ac44e82ae8003043446185e10a9a00840ac84930dfe0d9c39b823d044a0c844848403009208fc07a859d0a3e05ac38581bb0a42125c1a6843b00021e8c0ee8750800309dc179802109ea150c204825d0b0616d447688eb00020e54020875300ea0b7a0acc23d0bc21534190810d00421db43a581590ece230c20180490a9e167428f8763092e078c37f83670ebe160c0e7848c82b304342f082db04ca07fa086c5e109c612cc0ac858b02c60fbc086416389c617840ac85a102c60e0c42741638aa205720acc55107aa178427184b302b2147c43a81a503b1056625983eb0a8d04362f084b30a3e05dc2d0849503e6058c0868158837717842a7840f0b420ae43b1884f02020bac0dd84030a3e12cc461440f879a0f5401085e10a9e1e5c20e82af097e0b84207441d8966151c25980210bc2153c3cb83d507d6103e28f81a510ea1c740f38762857300842a7879703ba0ae21fdc3a9114d0fd6010874482bb057439843f38a7216e42bd845910810fc619388e287bb21d434b43d7864e1c3a1e4c603062d0efe2a68748800b0bfc051841500ce001403f43bd881226da0eac01d03a904de06381368773101c4a1840484df09bc50f43ad894e045a182c39d06090e9e23d836287430e9c385432b8656179a07cc0f90e150e0e08088ce86fb1794493437b88aa1afa1b5c5cb124d0da62f681f6861b0b8425d4027836e11bc013812e841b03fc01b88750d2e08343d7414f869a249a09dc13b029d09ce186827284cb131448b400384ca000a03cc0790e45056e0ad84c880bf056c02f41a183421c8a0dec15b0379067e0cf872286c7056c410416382c61c8a018c15b006105a60b4872286b7056c26541a983521c8a0acc15b02b1046e0ad811a840f056c103434f896a1c8a1a6c4c10e45059e0b38722835b06b4391433f867a115412e888706ad0bee1a8840080ab070c04d82fb00aa1a0c18d4337880a100416082ee866b20a431f411182221c8a199c4d3088a099a197c56d121d0ca601486fe81cf15ac073432385ca11b42914307892e131c183850280a30e94028430783261c8a071c4450b820eec2b880e285d3178c17489b6860b0f2c2004275832e09d2076c2e508c620fa046c0ed01190c06237894c836706cc39142dd86b21ef216dc5e112110b6625e872282530b9409442b380421d140f486ff00421d140ee89f50533004c398426791ce1582131c44909a60b5416d82d30b6619e435386f105e2098c34885990b260484295852d0ada2514217823901861932131c44909a60b5416d82d307760efc2fc840f0d8e051c342424b875213840ff424985ca0d9c41f81f706ee10120fec1fd0e6907de17287ca83bf15942d480df07760cbc4004115822a1c8a0eac88b081507260c987ea822f045c39140478a4225ac01cc2ed13aa00e4023813b909a04ea0dcc5b9094e140a0c8c40f07f506262d28a0f0d7905ee22c86be82cb212439140c3877a030a0aec0210f761cd2095c2e50baa0ff2094c72d0809048e39f84550e6d041e2a9873a819706fc10a886480a30b9446a85de805300843a283350e76155c4ce4025887e154a010ca0700421bfc0128743019611e408340218a8a1d24028873f004204ac2a4802906c6048a065c0510e7e00842a28749004a1d0c0c480cb0dfe04ac2a4856f02471cec39c8277127a1982065c0250e8606242a587310042014439f80cb0a921cec0ef87130ed60d6c48e8738819726a401287430312156c2a2874903fa1cd42a5873100a21cfc204802108820a141dd81df00e20ccc3898955099a06dc08e852112d627541764051804a1d0c091876f00a215143a480250e86152439d83bb0312281c0bd846b00420a142b78739037225344988747092e19ec2b285a907161504065412380a215143a480250e8611ac0c48021050a041c37f85490ade281c0b282b30e75039e1c585410af90146012874308d606242b180250e86152c39883690dfe077c2db4025940e072401085450e92009439f80e7069e0d6c39d83070e71009609186ff0ab615143a481fd0e6a07242f580250e720d6c2a587310b9225e2012c1230dfe008422385450e92134c01287470aca169c2a4873b0a961cc448580710fd21f0437b81cb0b29009609186ff020e00840e48191069e1cec13b81230dfe0cfc22385450e92134c2a58731121601c433d867f0fd21f043ea86350c6e1bdc094802505ba133c39985270a56044c10a80070b3601441e0815d112e21a20c8c55b0a8a1d240fe87350c36152c09189930dfd048e01084470a8a1d24269855b03fa1cd40e485eb050a04ac1b480ff0a92158c2a5873b08e61cc413b8713024607540c886af0e8e198c0fb87390f8224c403583b5012a22fc4c841f7874a10820e4c5450e9225dc01040258ab6) (ReplayFast.packedGroup 6 0x1c2a103c58d09e508162c683da840716843a441ff87aa1d220fcc5d90e9107de118874883e708bc3a441e3844e1d220eec22d0e9107662758748839f138c3a441c989ce1d220e1c59d0e9107062cf87488377175c3a441a58b9a1d220cec54f0e91066e1988808832b0cc410841898a8624ba0c1c53f044105ee2a1819a82ef14ec27b416b8662107a0b1c5391429058629c881480d3094c034402780ba009a0acc4490391053e2f68248828714e40c441398a721eca036c57300d904ce29d837a82530d9c094412b8b8205ea091c56511ed043619d8436820716b447d40fd836e083a07ac36709f903c609183f481df00844d240ed8b5a22443f6835e815300043a140a7879a1d22016c0a7015200b447c40c98146081a056c23304d611b443b826d055d025e1e88748811b008c0db83a680e70a8c28c406d893e1872034c8c1049e0bac291405983c201564db873080a326dc026c7310262041a024c53d0b7215ac42b40419162249a008c3cb00b1003629c8816800b0f2c17d4001800a00340008068800b080c02d400187ea00142f0839d0b1600141ce805b0bc2242439f81f70e6e115400083510e76003439c84970021000602d81fb00421784002839d1212016c00680ff03ee0c1420083cf10ea101c17583f5007a09fc28b80010e921a5c114818703061cfc39c87330e761cdc3988571064e0bcc0df81e101e21f8c389400d80b61784002839d121200340fb835d03390036020800d07e901062f08005073a2424154834900a2130a006c0010dfe016c00285e104060e7401082f5133a0034145808d05d2278407789e4801b00043a480050bc20e7402d81fb0dfe1ccc2b8802105ea06dc39d89090e7e025c2ae855f133a20cc101870b06fa125c4d5819d0e6e012424283bd105e032400688e904122304201803f076a010420b869b02f219e4378804d0b3614d426689cd08ca2632020c00d06e2106434d817902a626dc2b8827700e601b418e80550fd2010449240978bc20084002839d00b6000437f8203012e0d64028828b13c2094407680c90ab1025e2f08005073a242402d80010e9207ec1be8497033a0d2404b80ac8193016c01082f5036e20bc09740ad8e7e1cdc1af873a812f20cc36986d502f21bc4411873f0e661cdc04b84550e620ef420c40ab8a66070c0e0800d0bed016e159873480930d7402d8049079e2272024c35d10f901060aa81948023097420d86a30c0e1efa007c4fb0c41001600285e1008200043a485e10966249c44d400587ea0014008800f089a1c4a007c0050022012421d85e101561f8413c800f055d02ae008800501560ea4056845708aa0abc0078718815b10ec2f0824b0e3e0b944f140ab802200142f080ad0e3e02ac4f140ad802200142f0845708aa1c64055c00f114e0aba024c43b0bc20e944848049046a278c38c84550e3d012621f844d0e3d004600285e109ea00441d289090092112c21f881301561de2024c5e1036e001421d87a9120a0122008c0110f52241400887a9036e001421d85e10093148c17082ae802306dc002843b0bc213d4225843f102602ac291877905c2032415740058bc20124259837d07ea001437f8011121a02ac064837d0bc202ac39c87370e7e2114153404580420bd2008c0210f520bd2002c049000a1ea44d584b305560df4007868b0235003e2f080ac800b03fc024820307ea26ac259837d055600043a485e1000a0d4400782e507a621d428f84e5007a00c4335400f8e16155c39c8731048a1cdc0f084830aee1c4c00a80c90e7e1e4434d86a50d461a7c0bc8633037e08540a0800f04ba15c40b0801102660ad4022804f872a0af2008c25d0bfa0a9c008839500e9003e12e8571095e0ad403a80110bf9001602484b306fa1ce402484b306fa00842f0851704060fd44d5800500ba1c4c07e87370e76000410680ff05561d2427a80f510ea0f741ed84851182100c28f837f099a00fc018804f001e09dc1938243126619bc33a83c50d4e18d421a82910526048412c82de81eb017407a40fd80ba03fc10185e109660df400082e506ce0ee407ac03b028a206409c40059356080c38584b306fa178443f80f50e2a1d3405580c9000a1d4207ac0010e9212cc1be85e10042145c43f82450aee03d438980150e7602ac2b881bf064e0bcc064873701e21cfa07ac4b306fa1ce2064c4b305560c02056c2e508c61382055c1b710b101d60f781f102a2050a031c18b12f501262f0804187f60aba000c04100020f344c5400180c600042f081f910e20122031c58900830434055800100ea03fc08685e100c6201c2f08001008201d4010890903f207dc1ea8875007a147c29184e70b3e190c240407580020dac2f08411015a010447480c903f201d41ea8875041e1c4a064c0ad0bc2000402088e900c6043440340ad821a02ae17081ff0a8d01d601081f9080e0f441b74041834e2382000c5e107f604341578001073a151a000c001021a178425f807501560acc46182af079a21ac09583fd0ec21d7c1668041009101d600085e10042262c1e6839d10d604ac1fe80490f161df4166850b0aa206ec1928074815712fc000810d015602b4461812a815712fc08680ab015b0f3415740ab80021784435873706620cf42a787808083154403a4001821a00041e6890500020fa42a340018642)) (q (ReplayFast.packedGroup 6 0xf8c06f86b480330fd400c801f83d61bfa00cc11507ea113400f8a0d0e8e15542d287430ac21b4c37882370246165c26c84db132e0ed41fa844d0b4a158436e86590daa1f6c07f85ed001a12241bf82bb06d2100c46b8737059a006200fc11500a60fd422683110506047c09885af07761cc442e86690df61be437b87370cc618dc32b87ef0ac2265c2938529143a0c64103836104d601ac3a184d30fbe047409f814510561414166801e823f0fd422680010e86134c2d685550b2a287437c8657060e0df44cb411580a60fd4194832d06620c9c39b899707ea1ce405687430b5a134c226806f03261fc432a8747092e0df2037c739022a2592029c05302420ca2029c73f0812052c1fa8833089a15543a180010e8e169411286d30daa1b7433c86a70de2208c3ed86590246165c26c84db078206040c1873704ee06bc434811f04c2249403780530d95060e1fa80010e8e169411286d30de2048c266873f0daa208c50d82e503061cd42f681b112fe147a0c1c1e707e906061e283c111ae17fc25582b7030504860a583f510661cfc19083310e6e048417280010e8e16940c08597076a265c0c6c0ff0bda10120c0c0010e8e0fd437a88230fb6286c4cb8369036a0dfc41e873282430fd439f874309a616b44cb86670df218dc447863f062a04fc4dd87f880ef0c4414183f50e26048439f88330812052c03b874309a616b42aa82b30cce1cd437a86f900ba18dc398888f0c7e0c4c0e3862682970fd419685af12de0892090c71306220a0c04383f5004210544de80bd0a2e15543a1807702620acc398805d0e6902f61fa8331064e10aa050c1f901fe0074097814b04a90216159873503f203fc188805d00461cf41b387591116102c042812f0076034c12a8203080206a40c0868d09de02dc15680a10192249c03340438da61bc436e8695017a010a051c5af065a24e2039c2ad0556084409e855b132e12cc2f18051089a069c2d781e101461cc40908737090201cc0bac4cd0aae24d439d4121855a0aac108899700a207ec39981a70b5e078439880a3135613d41bf8483050a00b4070c32d136500b639f88330b5e089436986df0daa1b740bc86f10212188c411869505f223bc257802d01c20b140a88121042e136c0c68174834f04f43d6823081470ab415580a3042212cc297899703f61ccc4d5848303c21cc43d6805103c21cc439b837f0ae2088c06c85570e760eec0d38669052e165a111c1e10e621cdc1a1844d0446158429485570e7609dc1dd83c884471b743f7869507ce0f8c30886e0840f12e42978736834f04f443a81a70d660514208407d86a207fc03e402f859e00ba0e4c9e70e861e8c228877c830f07740fc825482d3287c37f411b801e101428f8377040a070206ac415023502c60a283dc80bf1a5c064822305d6017a01bc697019200c411182eb0dc5003e007850d091e142426680b1006e0dfc00080211086016c34b8209016a07241fa87470246214400640b5830e081c09d801d025d003e01b805b026a00840588843006e000416480b500b606dc34b800f06fe0fd43a388a3055e083406a85a5001a1f2406bc7370e72112c1ab40d58002078c09780c905d605a437140b581620084421834f055a035c21d850f0a26144405880370592125c1bf800102ba1a5c07f80d506420d7436c80b5117604bc1fa81e90e8d04be0fb81f30079035610480ff080a017c1da80d5007a07cc1fa87470b4a04ba06bc037069e000411585ed036e1a5c29082eb0446035a115c0b102b904d623d82e50bda202a03fc367004609cc495400f801e17b402d400f84560d3c09a803708ca08f4172800f00fd08f62328521036e016a115c13500020b243864135806e1194164800105b212c402d85ed036e04d412a852105d6088c064820d055d07a629c85650b4a2372044c0890ac104be34c800c81eb112c11f40b1806e016c2f681b70162077412a812f07da076410140b1806e016c0b382c9000203d41ad8425136e11bc0db85ed045202c412a802707ee0a6c2ab828281eb00843a284b1136e125c1bf80cf001a1bac34f881d0e7d033e0008746815f07a437f40378e26243411e83f5046203fc2f682c9000200dc190807b0d2e0f740d88515080a0ddc06780b7055e1244064407b8bda03fc00088c105d610141bb80b7015e1b6201bc5ed01fe0dfc000807b07360d74057869707ba145401b8405015a07fc3a380ef047d02be1ae80ff0bda0774460822b05d610142ab820480f70b24000807b06ee0eca03dc5ed01fe0b241bf80010e8e03d434b83dd0a2a01ec05740f583ba230411f80f508b61cda11fc5a50aca058a11eca0107e9035e06480b6815f101406b835d015e0de436c4229918208a412782eb040e1482028c051077d08d61fa823190fe1c4a028c00100a20fd2117c9b7045d00be257838f005e096c30a422f8e6207841fa422d87ea16bc1128537044f178c484422587ea1cfc419895c84430d54141413789a61b9437686a70de2195c3e288f5026e1b3a0afc4cd040503a6179815e811f0854047404b8802012c074803c81ef03dc106840283430d3c0d040a381460eba108c0a30761019e05180668063028c01840e981d21c2a07bc0f70e15083e1d5870a841b0e7c38540b5816a1c2a059c0b30e1502de05b870a81e703cc38540af815e) (ReplayFast.packedGroup 6 0x14421f84090b5e14ec39b80e113fe046c36986d5095e127c08487d5104605f412b80bf0e7200b41b0837f061d02fe00c873f071a02fc1a586b70fa1005639f801905661cd43a1874700a210241fa85af02ba017400a8731042a06fc046873702661b4c36a86db02f21bc4411802f019620ec181816789160ad2036c4d900d9057600c83f50e7e14ec2ad874302ce12b42d2817f09121bac3f7815d03130ca44218185830215820aec0190e7e14ec25685a509121bac3f7814f0ac2053c00c85a50aca1cfc50f8739123e0c9c2048106829f1cfc21d843f01e203bc17289b702ba17b41b4814f119105fe1fa801902ce169439f84ad0a76156c0bf86ff065226740c089830ac1060641c873e82ff0fd40b3805b0032159439f84ad030203bc0bf41818032159402e873102621cec012817f8b5605ca012c0250e7d059e159845d0e8d05260a3888e803b08e4309401980b600740a48167010e0ca401083f502fe006439f899d136e10fc0da81610ad61cca0b3c17f003a016c00c873f02ce04f41fa8457122608c40b285bb0a7e228437587ef01a9059e0a483f50dfe007402d816502fe1cfc00c805b003a1c4c0b387430b760e4429f856b03020cb439d808b0aa5059e02e81a9072209140dd81b50e6615ac0bb8737004611ec39e83bf027606140b3823a822304444b2417f8e8e00744d5805a829300740e340d58c8a26ca05bc9b71085024e38d805d0e9902463d68842803b00741df403d83221aac267401d803a035437f855b0f5a267200ec0b700321cfc1fa801d0e6e1d1c1a184ad0b76046a018c1cd0e6500761fa873f016e006400e84a30b82052439b401d87ea069c02d873f07ea02dc00c87430d6a1cdc38980910e72067402d81ab036e069405b8019006209c400e87dd0c860954176803d01260c3c0ec85da803b06dc02e81a5025e07cc128801d03aa086c09d830b09d102de05b873f003205fc3a183f50b82128c08d832d033a1cea0bfc08d00b5057e0db81bb08f6031412a41498686046a080c2cd04ae040208dc53b087e223208ac25701d104061528221053d031642f813a8027004c0ae4097823a0742039c073055d00663d68019010b26541fa4019816e0064000805b03f21bfc02e80ff010a0d741be83a5080e0b0c20081ff012e060c0ea82ee810b016c05b80190dfe1cfc1fa8001016607e43a180ff1356128c080819d04aa209c0d181ff04060efc20482830d1a162c1bf87390e760c9c17980c503121cdc12b836700460a840a480848203067402d8019016e00040fb86ff00ba1d0c07f89ab03061cec39f873908ee1cda022c05d01fe07541f783e9008902de3d6823481671cfc2278742808b04043718403059600c200cc7470f5a006406a804500b602cc05b874281ef156c42140b7836e156c34b88428167006406a804500b607e439f80b3016e03242ad81a901ed02de2ad81f9036a02dc07bc25501fe210a05bc1f9089e062c41381ff040613341df8825037102ce22785b903f202cc0c581a9104e07fc10184cd02fe06e2059c0f904a9012e0f180c88033006402d812f020201140fb882703f2012c17581c30229012e025805b025e07dc0ee81e301aa01140ce81010ab6067c05981a11085012e00c805b025e040402281f7104e07cc0ee81e301aa07e4025874305d6045420180f7039e083c157404b8ab6057c4218351016e012a00cc05b03c60064064811a834304040d0411b8032016c02281c1014e025c0ee80d50ab6267402d812f020207dc0ee81e30236067c05986ff03430d740ea419f8ab6060c421411b83ee04bc0fc82eb0366068415740b38ab61d0c0e4873b0e661cdc39c83310091006602d812f03f201140fb88270382025c08081dd03c603542ad815f0e860bac09a851f0236003c00c882706de02cc45d415f922604042ad8843030607541ae87330e6e10a439c40d591721d12022c0450e7e03540f5819f02be1eb43aa419f8f5a1c520afc6ff07ea016c39f820702be061e3a181b10d2d057e07f84570a7607e42dc84a1046206d40c387330316067c2b581ff02be1fea103c1dd046107ae0e2823483cb0e8c44941d785ce1f2a0e3c91300b5060e4a58758828b0b940a288588303113c2508088818b0cf4227853b04ee03141a9856082530cfc39b403b807604a203fc07f06d1052e2f58906828b003c1fe412983fe04a209fc02306ce019e4458066800b0e7407f80048237046c20341218382100a08ac403001e147a040c203033a090203bc539088a134c46d88a90371014e39b80010e8e0fd42d28a0d089609dc2b086d30d4e1bc40408435024601ac038811d0412075c3984033822e1c4a00cc3f5025e07741758731080e0d742c2401787ea112c2f683290dfe00cc00b83c70526006416687cd0e25003600c871307ea04540298a0d0aaa1d0c3a385a500ee1cdc22582770ac21b4c36a86dd0de2208c3ed8659046e048c2cb84cd09b2136c1da81210e7e10240c0886904ba1ce41ae82b30e6a03fc2f6840106fe0032090c3f50b4a11bc02d811f83ca10e208ac01907ea0ca419880770e6d014e1fa805300021d0c2d684d30b2a1bdc3f786f90c6e11142aa82250566149c50e8735085e0df413b88b104661cda029c01907ea0cb42d783bb10ba19a437d86f70e6e1a543f7807705661bfc39a822d06fe))) (q (q (ReplayFast.packedGroup 6 0x1cc439b806b0e661f3c10a81bf0dca199442982f702f21bc4198809f0132032c197810300520f1c20686870c62055a035c003036900d6159803507ea00642ad80170e7e159442186650aae0d1a033c73f003215940464017802e1c4a02cc8c100f6074a00bc01700b500a62d28565042a06fc0144017802e014e0018110805305e437886cb018207c42cb809b013e186200bc0210e8a1d0c2f68003035a006402a85650e7e14fc2d2801706b203f409a8145092e13341da8952802f01543a180210dfe000c0788737003216942b2873f0a7e00a42b086d30daa1b7435387db0cb226740da89b70e66244c41e89710f9e1d941cc84970472155c343873b04ee06bc0298195099a05c42c8801711ad0156067874280a30b9423d8078804b1c4c028838b07ea00642d7873f02f60fd4028808b004a1d0c2c28737000606c423d86ff00aa0e2c19c80190aca16bc39f853b087e16ac2b08497093a12ac36986dd0d4e1a540218147111e133426d851d0d8e0b340724025811601441c583f5067200643a185af0e7e00940bd8736804b017400c85af0e7e11ec011873d0e620474098873b0aa60d540128409044a046440f405180321c1c01ac735002b00543a3402f876a099a00ac0031355004e489800387ea0054001873f0a7600642d6844300b1000e38980190006159400a83f50e7e1994194801300ba1cc404a83f500da0cc439d8a1f00ce2594082802f0032087439f801509460fd429d84f50166000c2b282c70dd61a7c37285ad0bba0144123853104c20a344908919032e164430984d10bea0e2404e8374805f1cfc00c80030aca00541fa82c70dda195c01784a309ea02cc375869f0dca1bc431d832100da0a142d6832f0b2e0ed4336806b0bba01441238533051a0744490812d032e18a43168239078600d204ac06d0032000c2b2801507ea1cfc332833d0e7101b6036806707ea156c05b406d8e6e02540368712812b1cfc1fa80150032000c2b280950e3608c41f8866480db02ac1ae80190006159400a83f50b5a13d4059873f0a76128c01182c700da1bac234869f06c6062c31c82cd116a091a055c0190006159400a83f50e7e199400c80030aca0fd439f801509460cb450f80d107be041a04ac7390e7e00541fa80190006159433283f50e6e0c9c033846900460c8413e881e802700640018565002a0fd439f8013011b1bfc014866480cf01b4001401380ce004c39a408b91360062033c71707e900be00a801907ea16b427a80b30e7e135c4e240038032000c00a83f50e7e00bc39885570e7603b44db402f80061d1c159873507ea156c0e28843011600bc39c83a50bca0a1407f835d00cd022e00a801907ea16b439f84a302661b6c32b896100aa00641fa81310e761cfc00a84a300320fd42d681330db6195c4b08552805f005400c84f507ea02cc39f84a30b5a00ba033c407061e0afc2614003803200541fa85ad0e7e14ec0018443045d000e00c82b30e6a1cdc045801507ea13d4059873f0946000c39c80950e62023403340958e6a1d1c0fd8733074a0d6438985e50b5a161410a81c5004603fc3e5809508020b3406989110aa6060a001c71305661cd4001873100ba019e1948067136d000e159874701160fd42ad81c50006210a033c3f5002a006439f85ad0946046a001c7130e6a1cdc00a801907ea16b427a80b30e7e14ec011836701fe07ec04a873300d6085400185530e760bcc193856100ce1b4a046c01509ea0064049835d00ba03fc2ab87210bca0e9449381d70802056c4608205037a0952045c01500320fd42d6873f0a76022c22181070e7e0fd429d8015003216b422184f50166128c1dd832d10de1e7c36986d50db6099c33c86f11046195c26b885d011a274a045c08b00b61c4c3988019002a0174052c0610dfd023614e8531062e030c366408b80320fd4098873b0aa6005400c83f509ea02cc39f853b094617cc3e9818f032e1a6c34f86a70de21b1431f860103960b4c44f4075872a0b4415e404f8ae219040f7815502a207c404c809f0dee1b143808507032e013c03a40038e7e150c00c8215000501b600c8565002a1cfc2d3808a80cf18ec0bc86791332032c0a9831b02a209ea001c73f002a10f420481bf003215c42518703066a082c37a86f9024e189c31b800280bf008c03340518a7e0e6412d86a10b0100be12e869d06ad00b60df82150196059c41d401580321cfc1fa855b0a76057400a874300021d1c2d286bd0dd61fbc0c4873f003200043a385a50d7a1bac3f7869f0a76053c2b082b306421cd401687130462286c4db402d8bda00040db805e802b057400c83f50ab61cfc3a18015005a1bfc194899d028626da016c73f003216bc35e86eb0fde15941c881770e6e016c04680ef01aa08c200ac74307ea00642d7815d0e7e14ec2ad82b30e8e1cd40288409087e005437f83291086037c17a856103f61b4c36f86dd0db61ccc37886230d2a23c44c3802d024a0b5c017806d003215c437881790e7e197405586cb02de0bf4401809b014900b602881b70bc61cdc23d80190e7e14ec21f85af0ac21b7434a86d510461b4c353811b05c6125c25785230a360b34266814907c900561fa873f00321d0c3a380510a760054118802d017f0b5c4d9402d8e7e05743a3801905661cd43a183f5002a08c40fd87330e26) (ReplayFast.packedGroup 6 0x16e40018088800f00840034043804a14f419685af077615c4071856104ce1b5436e84d90faa1a5402180e90562028a003c74707ea001c01d804f00a6009422686710e71014e012844d0b7614e41c8873b065a0584044856b00ea0592027c04f00a601743894053809e007c11880250076013c00b8023006a16ec29c8391000e0a1c39c833900a61d0c39e81b70376043c062813b0192218c04081f4800f1d1c1fa804f000e155c1184007807606740128023006a01742dd853907220d542b286d70dd61bbc339869501560ce409c8743036e2134003888b01b20f9c0808308809f1d1c2f8803b009e210c37f873b03be1eb2029c0b30049013e2ab8842806700cc1b285eb0ac500ee01083f50e8e01e40578a1f0a2e244c012805301f20d9c0fc804f007605cc04787430b7221fc2ab81cd0e761ccc19386e70af500ee0fc836905ca01b401d887880a705cc0478093004a16943a181e103261cc40298076812700942b285a5011e11341b3836905ca17b4036818d001e08340678519076a21d4266826707a61eaa047c36701da1d0c48984a7011e071402e85570e3a1eb401285b9088a03e42b284d30912246437286eb059a1bc43f788f50ac20ed419383ff0742024a047c36701f2023c0728714811f0d9c07c808f0462028404d408f804a244c0768743011e00c2076c36905ca17b410688c90e25039e3ba8024815f0fd43a380af01c304f444a40cf8186033c04282ae815f0094506807901f209141948713122601ac39c8843038a1eb42d28565015e1d0c22284a700ee0ccc2aa88db03d2065c0c780c7043e1fbc1c283930322200a057c025006a03f42f681b7010a08a412a407987ea01e4506817312261d1c05785570e7606643d640af804a16ec1c58339015e1d0c059c44501c102be11880f3004a01b401181b702be21340cc873b000e0d5444540ab8462006439c40a7806a09a203cc7450e8e01e442181cd0e6616ec07386eb0ce615fc4d940798e7201ac44a4075892e129c059874280d701e44b14025940e009202dc4a70cbe1b52012c9b70049013e053820d0801009601283f4809b00dc0e64025804a0efa016c06b122d0096012889b0462013402d86b50bca01d40128001015e1d0c055884301fe07ec076809d0e62125c2d686b5004a1ce439b873308b20d5c0df82150da61fbc0bc86f1028200b412f804e81db009409f4075804a26ac44d402d842a00b40a08259095201d201bc5ed036e033c01b405b877e016c3a380250b4a1ce41cb85170dae1bac33980250e720f64083405b8462016c1df408b8e721d1c01884290e6d016e02d80251135016e02d80250a2e01340e680af004a1ce439887470e6e1ccc2d28565122610a43a185ed036e033c2a9873b05e6022c37287cf092e0272045c215037e05e437886cb03de05bc0a9883b02aa137404586b880b7016c026884301f20d9c072c0230137222c04d404d87ea01341df40e1894e022203fc07f055d019e033874281bf0d0c39b40bd83da087a001c3ad0005004e00980bc80df01bc00140d5844e000a020c041000502b6056800281a7194400140cf861a000a013c0270005032e183800281870c8c00140c185ba000a004c013001102de1198002816714bc00140af88c2000a055c7e10005027e2138002813b2534001409b93da000a04cc9c3000502564588002811b004c481408b8026104a042c4b1000501fe25b800280f7108c00140798226000a036c46d000501ae262800280cf11bc00140598972000a028c26b000500d623a8002806711c40014025936e021437f83f5003f1cc43b48019937a000a00bc11700050056019800280271054001c3f50566005c39c8735003e009400189b90026005400c85650e7e0174389845701c20582012c73510fe006400a80030e62009409889b9003e1c4c00a80190b5e1cfc29d80130aca0e4408380350e8612840f483df0af100d600a803506861cdc39e810b12c900d60098015072208fc00c40258e7e10fc00a804d0031007e39a80031356005407b86ff068a004c00c87470722060411f40138032004c0fe802503ce009400f81c5006a0a643894035815e00960098734803f005c39c81690026080200bc01905fe1c1c39a800313561d1c00b80190aca0bfc00a873f07ea273c0124017802a0e2c00c85a90aca1cfc1fa833908ae058a00ac3f50032005c38387350026005400b8738802b00d42088015072e00642d28035003e1cfc29d855b000601643a18843036a1ccc48a833f0dd61fbc39b805106820612028c0510df901661cb80190e7e156c22784a103d22394421403580321cfc01a813d08ae00542b285a5072e08c40b18053864e26ca01ac01f0032000c01a85a5137100d600f8019002e1c1c39f8035002a014c38980590e8601fc09440598e26017439880190aca1cfc29d8003094215e40f483270e76154c204813680a702cc389807f01e1005600a801e806b007c00183971371007e00c889b002f016c1fa8035002e000c00f835d01fe1d0c0c385ed03ca016200bc73f002e005400c813d094201ac11887330b5a14ec3e786eb0d3e1cfc250881d136d00d643f801680530cc44d9401f87ea007c00bc71300a6016c014814b0e8a005c03380148053016c0108745003200d402e8013002e0bfc001873f0a7616b400a85650942)) (q (ReplayFast.packedGroup 6 0x15c401e852906fa1bcc24b85030a0209d40c7824c8037009400585ad003a000c0028311068e17c400cc05b11b5004601284d300060c441a387370dfe05b4038816b0e61002601285650b5a134c36986d50de21f6c09188f512e21a044e3800880171d0c44a800700ce210c2f68003004e0094114808500d1002606385fa800b009400380030e6e1c4c39d80090b5a002c00a801100ba1cc400c85e5000a007c02086f70fde035a00cc0250b5a134c2258a0d0e8e00642b28083094e1b9448c86a70de20a2436781cb0869004601285ad09a6000c39b844b0e76001c194801903f61ccc2b880110a2e1ce406b855504ce1b5436d87ef018e1f5432b819111fa0e04024868880230e941be80950022019200cca0d00321d1a005c0250e760024001873708961ad450687471226002c00cc025094e15942d680770aaa0ccc0f4818f032e031c1b985ff03b5002e19e81730651002601280030e6e112c38982810e86019c0008a0d0e8e15942d28015001200dc19481630ac20e5c36a87390fb60d242448065092e015c21c831f099a00ba004c02500021d1c2d28a0d000601ac00480d700ba013436986d50e621ccc37887db1076133408f4009804a00043a385a5141a000c39b844b0652158436a87db0b0a1cc40138489092e01a2003c3f5000e1eb4118884300320094003802b0046000c39b86b5108607ec399808705aa0d0c398813d135611142e0812b0da61b7436d87ef0cf2196434a865703221354016812f007e03ec0ce873b03aa0db4195895904ee0bfc00583b70036002430687c301b6182200cc0190a2d00b601286dd0cb21b543ea86d30d4e19e4001873705aa0d0c0d286b5033a1cec195895904ee002c1db802d00120e3435b8896805b009436d86570dba1a5432c82d5068611142e0828f0f86018c283402b941a008c3a3823100061cdc09586d50fb60d0c00b83f301a200c2011c3f5000e1eb401180070e8608c401281bb0006019c0db802b008e0764075402b804a06ec0018067036e095402381cf0169008e0038090803b005c44a400787ea008c0038a11005600942d7833911b61b4c37884450db6195c36e869500061cdc01686ff135600ec00e871300ba1cc2016c0030e6e0b542d7810d0d6900ae0038023142200940018737017e00ac11a402387ea0094003833900061d1c39b838b01e9001e39c8023000e00b41fa855700ba00940018713019a00ca016c7450046001c0168894806702343a186b50bc603540d585bf00e500b601285af00061cdc37f844b00c2009400187370e86019c04685e3036e05d428d4023800e1d140128a0d000602fc39b4007800e008c421402b804a000c3a180670bc6016406a81b70a460b0401c4023804a000c1fa87390e621cdc11a85af0686112c50f802309a60b544d5802b0d1e1b044c289610a0a1354254849b032e1b1c40180db12a100ae01284d309ea0fd422585af0d4e1bc400e86c50fde216c29285270cce072c218401d804a134c17882d512c2141426a84a90936065c00e889e80470094001808d0e86019c2f181b7035600e406940078e721d1c01283f500061cdc22580df0a7216ec2b086d50fb609bc421400380420fd4003802d0a2e00ac07f8367000617944d5802300ba155c0fd80a90f5a1ce439d87130e660c9c0c98025088a15c42d684d30666236c1da86db080a195c3e34023800e00b401580ff0006017c35a401f83f61cc40738732800f0fd400f87ad000e00ac00f80030aae009426985c1088a1cec1dd80230a4a149c29488f5001a1bec37c82090cc618dc2c789d10861008e012873b065a017438985c1088a236c4d586d30db6195c01d40078056007c3d68025000e017400182850e721c4c35a838d089a07ec39980431365001e0038742803f00ac00f851704620094001804f034a07ec01180350066170435a844513561ce4398873306720e3446d86d30daa1b7436d87ef0c761f5434a86570322014c028819d0132045439d4053837e02e410980bb012e029a028c025092e02541b888050316063c06286ad115a0952027c025006616bc055833911b61b4c378802509a616bc0018731107613fa01dc02509a600ea019c74304620094036800300b2191a00fc01f00570fd442187ad004a000c01986ff005a02a422286b50a2e17944d585ad09a61ce41a088db0da61b7c36a86db0fde1bc431187d50cae01240fd8733070e064438188fb0432200c06e81970056211c281404992020a52016c0030bca00b405b807f06f900ce01980908077098c0c98504806700cc33e86b5000500ce0198894800f0144001806d000d00ce0288003006a001c0528742800f016404f4003800e00cc3a3800300920fd400380ff0076013c3d6805e809f0bfc3d680aa809317c400183f5004a001c07f803b009e014c02f805d0aae1ce402481590e2501260128445036a1cec39983270091017e1b3805f0461014e01282ff01560714027844509a616942b2803b048a014c25380830aea1b940cb818f0de223d436780c9018e02f2029c2ff00dd013e012800700a6013c1418743000e0d9c01d836905ca01b4462818d06ee1b62027c00706ce1d0c1b482e50bda013a029c0ad0e85013e1e9800f009d000e01d80030cf9013e43a80c28007038400380ad0e8617c4060837f004a0fd41948713088a) (q (ReplayFast.packedGroup 4 0x9400380010012002c0fc80a1000607dc0978827018a1d1c4dc86b5033a0032001c025000a13d407f81f90006190c12a8827034607fc10183370d261a341ae82ab029a0272006c04500f6162a005c0070012000400282310e6215dc00b800b0096009427a80030e6e112c07f81f90502190c12a818b104e07fc03e8203066e1cec266835d04ee06e439c83d70d89002e0018a1f011500163a1823101fe019c0db80050d2d002642180010f5900160db81f9025e0bac0698521001e0482000c00700020014004802500aa16b4269844d027a000c14087370e8e08c40fd87330ae2002c36086d301960df406b400b804a16b4378816b11ea1cec1da887a801300940028001027a001c00182810aca16942f8800b0012064c2538737046201dc3fc832106620ed446f873a8013009400585a5027a000c39b82311226002401488da80130094369816b0011002e2d28565027a1d0c01280030e6e08c42ab873b001a066c104811d016100160708001800a002c000871300ba00943a3873103f61ccc2b88215001900060038005001617c40008015004a16b404380030502004c00c40018e86009400087130e8e06dc2b2869704120032005c005000e0074005801b004a16b422284d300060c441a387370e8e004413b81fb0d821b4c39988db01ae) (ReplayFast.packedGroup 0 0x159873500420fd400087ad0462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h74 h82 h94 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z1541 94),Z2484,Z3331⟩,⟨Z531,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2697,Z3722⟩,⟨Z804,Z2138,Z2880,Z3943⟩,⟨(R u71 Z1171 71),Z2330,(R Z3183 u30 30),Z4132⟩⟩,⟨⟨Z186,Z1580,Z2579,Z3439⟩,⟨(R Z647 u69 69),Z1868,Z2764,Z3780⟩,⟨Z924,Z2223,Z2910,Z3997⟩,⟨Z1212,Z2361,(R Z3261 u125 125),Z4154⟩⟩,⟨⟨(R u7 Z341 7),Z1603,Z2650,Z3593⟩,⟨(R u7 Z720 7),(R u101 Z1933 101),Z2794,Z3826⟩,⟨(R u82 Z997 82),Z2239,(R u57 Z2952 57),(R (R Z4029 u26 26) u90 90)⟩,⟨(R u57 Z1253 57),Z2394,Z3281,(R u57 Z1253 57)⟩⟩,⟨⟨(R u74 Z473 74),Z1728,Z2677,Z3670⟩,⟨Z773,Z2051,Z2833,Z3866⟩,⟨(R (R Z1102 u18 18) u30 30),Z2264,(R Z3073 u59 59),Z4070⟩,⟨(R u28 Z1403 28),Z2456,Z3304,(R u28 Z1403 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1553,(R u57 Z2490 57),Z3338⟩,⟨(R u28 Z552 28),Z1823,(R u37 Z2712 37),Z3754⟩,⟨(R Z833 u18 18),(R Z2143 u10 10),Z2886,Z3957⟩,⟨Z1177,Z2339,(R u94 Z3204 94),Z4136⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1584,Z2594,Z3500⟩,⟨(R (R Z678 u10 10) u30 30),(R u101 Z1891 101),Z2769,Z3786⟩,⟨Z935,Z2227,(R u57 Z2917 57),Z4008⟩,⟨Z1219,Z2369,Z3267,Z4158⟩⟩,⟨⟨(R u71 Z368 71),(R u28 Z1612 28),Z2654,Z3620⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),Z2802,Z3830⟩,⟨Z1003,Z2250,(R u123 (R u121 Z3028 121) 123),(R (R Z4033 u26 26) u90 90)⟩,⟨(R u28 Z1344 28),(R Z2406 u39 39),Z3292,(R u28 Z1344 28)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1749,Z2683,Z3696⟩,⟨Z788,Z2056,Z2839,Z3875⟩,⟨(R u82 Z1121 82),Z2268,(R u57 Z3111 57),Z4074⟩,⟨(R u28 Z1413 28),Z2462,Z3308,(R u28 Z1413 28)⟩⟩⟩,⟨⟨⟨Z154,Z1563,(R u57 Z2503 57),Z3382⟩,⟨Z579,Z1842,(R u101 Z2736 101),Z3759⟩,⟨(R u82 Z891 82),Z2170,Z2897,Z3976⟩,⟨Z1191,Z2345,Z3231,Z4140⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1589,(R Z2616 u59 59),Z3519⟩,⟨(R u94 (R u74 Z690 74) 94),(R u37 Z1906 37),Z2780,Z3792⟩,⟨Z947,Z2231,(R u57 Z2926 57),(R (R Z4017 u26 26) u90 90)⟩,⟨Z1223,Z2379,Z3271,Z4164⟩⟩,⟨⟨Z387,(R u94 Z1635 94),Z2659,Z3649⟩,⟨(R u71 Z748 71),Z2023,Z2808,Z3854⟩,⟨Z1025,Z2256,(R u123 (R u121 Z3038 121) 123),Z4044⟩,⟨(R Z1367 u59 59),Z2414,Z3296,(R Z1367 u59 59)⟩⟩,⟨⟨Z503,(R (R Z1761 u66 66) u97 97),Z2687,Z3708⟩,⟨Z795,(R Z2061 u103 103),(R Z2857 u103 103),Z3880⟩,⟨(R u7 Z1148 7),Z2276,(R u57 Z3118 57),Z4078⟩,⟨(R Z1470 u30 30),Z2473,Z3314,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨Z160,Z1569,(R Z2563 u18 18),Z3388⟩,⟨Z602,Z1863,Z2755,Z3767⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2193 u59 59),Z2906,Z3987⟩,⟨Z1202,Z2349,(R Z3236 u59 59),Z4145⟩⟩,⟨⟨(R u71 Z321 71),Z1595,(R Z2643 u113 113),Z3545⟩,⟨Z705,(R u37 Z1911 37),Z2790,Z3820⟩,⟨(R Z966 u67 67),Z2235,(R u57 Z2947 57),(R (R Z4025 u26 26) u90 90)⟩,⟨Z1227,Z2385,Z3275,Z1227⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1723,Z2664,Z3658⟩,⟨Z758,Z2030,Z2817,Z3861⟩,⟨(R Z1070 u69 69),Z2260,(R u123 Z3050 123),Z4057⟩,⟨(R u28 Z1399 28),(R Z2433 u103 103),Z3300,(R u28 Z1399 28)⟩⟩,⟨⟨Z522,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2691,Z3716⟩,⟨Z800,(R u57 Z2076 57),Z2863,Z3884⟩,⟨(R u71 Z1163 71),(R u101 Z2311 101),Z3179,Z4108⟩,⟨(R u94 Z1529 94),Z2479,Z3322,(R u94 Z1529 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u94 Z1542 94),Z2485,Z3333⟩,⟨(R Z541 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2700,Z3724⟩,⟨Z805,(R Z2139 u10 10),Z2881,Z3948⟩,⟨(R u71 Z1172 71),Z2333,(R Z3184 u30 30),Z4133⟩⟩,⟨⟨Z187,Z1581,(R u82 Z2580 82),Z3458⟩,⟨Z652,Z1869,Z2766,Z3782⟩,⟨Z926,Z2224,Z2911,(R (R Z3999 u26 26) u90 90)⟩,⟨Z1213,Z2366,Z3264,Z4155⟩⟩,⟨⟨(R u7 Z343 7),Z1605,Z2651,Z3610⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z2795,Z3827⟩,⟨(R u82 Z999 82),Z2240,(R u57 Z2954 57),(R (R Z4030 u26 26) u90 90)⟩,⟨(R u57 Z1254 57),Z2398,Z3282,(R u57 Z1254 57)⟩⟩,⟨⟨(R u74 Z479 74),Z1729,Z2679,Z3674⟩,⟨Z774,Z2053,Z2834,Z3868⟩,⟨(R u94 Z1104 94),Z2265,(R (R Z3104 u92 92) u122 122),Z4071⟩,⟨(R u28 Z1404 28),Z2458,Z3305,(R u28 Z1404 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1557,(R u57 Z2493 57),Z3339⟩,⟨(R Z568 u10 10),Z1824,(R u37 Z2716 37),Z3756⟩,⟨(R u82 (R u65 Z840 65) 82),(R u74 Z2156 74),Z2888,(R (R Z3962 u26 26) u90 90)⟩,⟨Z1182,Z2341,(R (R Z3205 u122 122) u125 125),Z4137⟩⟩,⟨⟨Z261,Z1585,Z2597,Z3501⟩,⟨(R u94 Z681 94),(R u101 Z1892 101),Z2770,Z3787⟩,⟨(R Z938 u3 3),Z2228,(R u57 Z2923 57),Z4009⟩,⟨Z1220,Z2370,Z3268,Z4159⟩⟩,⟨⟨(R u71 Z369 71),(R u28 Z1624 28),Z2655,Z3635⟩,⟨(R u71 Z740 71),(R u101 Z1940 101),Z2804,Z3833⟩,⟨(R u82 Z1008 82),Z2251,(R u123 (R u121 Z3029 121) 123),Z4035⟩,⟨(R u28 Z1346 28),Z2409,Z3293,(R u28 Z1346 28)⟩⟩,⟨⟨Z493,Z1752,Z2684,Z3699⟩,⟨Z790,Z2057,Z2841,Z3876⟩,⟨Z1129,Z2269,(R u57 Z3112 57),Z4075⟩,⟨(R u28 Z1414 28),Z2463,Z3309,(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨Z156,Z1565,(R Z2511 u33 33),Z3384⟩,⟨(R u74 Z585 74),Z1843,(R u101 Z2742 101),Z3760⟩,⟨(R u82 Z894 82),Z2172,Z2898,(R (R Z3981 u26 26) u90 90)⟩,⟨Z1195,Z2346,(R Z3232 u59 59),Z4141⟩⟩,⟨⟨(R u7 Z304 7),Z1590,(R Z2618 u59 59),Z3534⟩,⟨(R u94 (R u74 Z695 74) 94),(R u37 Z1907 37),Z2781,Z3801⟩,⟨Z948,Z2232,(R u57 Z2927 57),(R (R Z4018 u26 26) u90 90)⟩,⟨Z1224,Z2380,Z3272,Z4165⟩⟩,⟨⟨(R u1 Z401 1),(R u94 Z1636 94),Z2660,Z3651⟩,⟨(R u71 Z749 71),Z2025,Z2811,Z3858⟩,⟨Z1028,Z2257,(R u123 (R u121 Z3039 121) 123),Z4047⟩,⟨(R u123 Z1385 123),Z2415,Z3297,(R u123 Z1385 123)⟩⟩,⟨⟨Z509,(R (R Z1763 u66 66) u97 97),Z2688,Z3710⟩,⟨Z796,(R u57 Z2067 57),(R Z2858 u103 103),Z3881⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),(R u57 Z3123 57),Z4105⟩,⟨(R u94 Z1475 94),Z2474,Z3315,(R u94 Z1475 94)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z1571,(R Z2564 u18 18),Z3390⟩,⟨Z605,Z1865,Z2757,Z3775⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2194 u59 59),Z2907,Z3990⟩,⟨Z1203,Z2356,(R Z3237 u59 59),Z4146⟩⟩,⟨⟨(R u71 Z330 71),Z1597,Z2647,Z3572⟩,⟨(R u7 Z710 7),(R u37 Z1913 37),Z2791,Z3821⟩,⟨(R Z969 u67 67),Z2236,(R u57 Z2948 57),(R (R Z4026 u26 26) u90 90)⟩,⟨Z1228,Z2388,Z3276,Z1228⟩⟩,⟨⟨(R u65 Z424 65),Z1724,Z2667,Z3663⟩,⟨Z762,Z2031,Z2824,Z3862⟩,⟨Z1076,Z2261,Z3052,Z4059⟩,⟨(R u28 Z1400 28),(R Z2434 u103 103),Z3301,(R u28 Z1400 28)⟩⟩,⟨⟨Z525,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2692,Z3718⟩,⟨Z801,(R u57 Z2080 57),Z2867,Z3885⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),(R Z3180 u30 30),Z4110⟩,⟨(R u94 Z1530 94),Z2481,Z3324,(R u94 Z1530 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u94 (R Z1547 u90 90) 94),Z2486,Z3336⟩,⟨(R Z545 u67 67),Z1818,(R u37 Z2703 37),Z3733⟩,⟨Z811,(R Z2140 u10 10),Z2884,Z3952⟩,⟨(R u71 Z1174 71),Z2335,(R u94 Z3199 94),Z4134⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1582,(R u82 Z2586 82),Z3470⟩,⟨(R (R Z673 u10 10) u30 30),Z1870,Z2767,Z3783⟩,⟨Z930,Z2225,(R u57 Z2915 57),Z4001⟩,⟨Z1215,Z2367,Z3265,Z4156⟩⟩,⟨⟨(R u7 Z344 7),Z1606,Z2652,Z3613⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),Z2796,Z3828⟩,⟨(R u82 Z1000 82),Z2242,(R u123 (R u121 Z3026 121) 123),(R (R Z4031 u26 26) u90 90)⟩,⟨Z1341,Z2401,Z3283,Z1341⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1732,Z2680,Z3675⟩,⟨Z776,Z2054,Z2836,Z3873⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2266,(R u57 Z3106 57),Z4072⟩,⟨(R u28 Z1411 28),Z2460,Z3306,(R u28 Z1411 28)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1560,(R u57 Z2497 57),Z3351⟩,⟨(R u74 Z573 74),Z1829,Z2722,Z3757⟩,⟨(R u82 (R u65 Z843 65) 82),(R u74 Z2161 74),Z2889,Z3972⟩,⟨Z1183,Z2342,Z3211,Z4138⟩⟩,⟨⟨Z264,Z1586,Z2600,Z3505⟩,⟨(R u94 (R u74 Z684 74) 94),(R u101 Z1901 101),Z2771,Z3789⟩,⟨(R Z940 u3 3),Z2229,(R u57 Z2924 57),Z4013⟩,⟨Z1221,Z2372,Z3269,Z4162⟩⟩,⟨⟨(R u71 Z370 71),(R Z1630 u30 30),Z2656,Z3644⟩,⟨(R u71 Z742 71),Z2011,Z2806,Z3835⟩,⟨(R u82 Z1009 82),Z2253,(R u123 (R u121 Z3036 121) 123),Z4041⟩,⟨(R u28 Z1347 28),Z2411,Z3294,(R u28 Z1347 28)⟩⟩,⟨⟨Z497,Z1755,Z2685,Z3701⟩,⟨Z791,(R Z2059 u103 103),(R Z2853 u103 103),Z3877⟩,⟨(R u7 Z1137 7),Z2270,(R u57 Z3116 57),Z4076⟩,⟨Z1447,Z2465,Z3310,Z1447⟩⟩⟩,⟨⟨⟨Z157,Z1566,Z2541,Z3385⟩,⟨(R Z597 u92 92),Z1856,(R (R Z2748 u113 113) u125 125),Z3762⟩,⟨(R u82 Z897 82),Z2175,Z2901,Z3982⟩,⟨Z1197,Z2347,(R Z3233 u59 59),Z4143⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1591,(R Z2619 u59 59),Z3539⟩,⟨(R u74 Z696 74),(R u37 Z1908 37),Z2783,Z3805⟩,⟨Z950,Z2233,(R u57 Z2928 57),(R (R Z4019 u26 26) u90 90)⟩,⟨Z1225,Z2382,Z3273,Z4166⟩⟩,⟨⟨(R Z410 u10 10),(R Z1657 u92 92),Z2661,Z3653⟩,⟨(R u71 Z751 71),Z2028,Z2813,Z3859⟩,⟨Z1032,Z2258,(R u123 (R u121 Z3040 121) 123),Z4048⟩,⟨(R u123 Z1386 123),Z2418,Z3298,(R u123 Z1386 123)⟩⟩,⟨⟨Z512,Z1765,Z2689,Z3712⟩,⟨Z797,(R u57 Z2070 57),Z2859,Z3882⟩,⟨Z1151,Z2299,(R u57 Z3124 57),Z4106⟩,⟨(R (R Z1499 u89 89) u125 125),Z2475,Z3319,(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z184,Z1572,(R Z2565 u18 18),Z3410⟩,⟨Z606,Z1866,Z2758,Z3776⟩,⟨Z917,(R Z2195 u59 59),Z2908,Z3991⟩,⟨Z1209,Z2358,(R u123 Z3255 123),Z4147⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1598,Z2648,Z3579⟩,⟨(R u7 Z713 7),Z1931,Z2792,Z3823⟩,⟨Z970,Z2237,(R u57 Z2949 57),(R (R Z4027 u26 26) u90 90)⟩,⟨Z1231,Z2389,Z3278,Z1231⟩⟩,⟨⟨(R u74 Z467 74),Z1726,Z2674,Z3665⟩,⟨Z769,(R Z2034 u39 39),(R Z2829 u39 39),Z3863⟩,⟨(R (R Z1097 u18 18) u30 30),Z2262,(R u28 Z3070 28),Z4061⟩,⟨(R u28 Z1401 28),Z2435,Z3302,(R u28 Z1401 28)⟩⟩,⟨⟨Z526,Z1799,Z2693,Z3719⟩,⟨Z802,(R Z2086 u33 33),Z2869,Z3940⟩,⟨(R u71 Z1167 71),(R (R Z2325 u105 105) u125 125),(R Z3181 u30 30),Z4111⟩,⟨(R u94 Z1536 94),Z2482,Z3327,(R u94 Z1536 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u94 (R Z1551 u90 90) 94),Z2487,Z3337⟩,⟨Z546,Z1819,(R u37 Z2710 37),Z3752⟩,⟨(R u1 Z823 1),(R Z2141 u10 10),Z2885,Z3956⟩,⟨(R u71 Z1175 71),Z2336,(R u94 Z3200 94),Z4135⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1583,(R (R Z2588 u113 113) u122 122),Z3477⟩,⟨(R (R Z675 u10 10) u30 30),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2768,Z3784⟩,⟨Z932,Z2226,(R u57 Z2916 57),Z4002⟩,⟨Z1217,Z2368,Z3266,Z4157⟩⟩,⟨⟨(R u71 Z367 71),(R u28 Z1611 28),Z2653,Z3614⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z2797,Z3829⟩,⟨Z1002,Z2243,(R u123 (R u121 Z3027 121) 123),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u28 Z1343 28),(R Z2404 u39 39),Z3284,(R u28 Z1343 28)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R Z1737 u33 33),Z2681,Z3689⟩,⟨Z780,Z2055,Z2837,Z3874⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2267,(R u57 Z3110 57),Z4073⟩,⟨(R u28 Z1412 28),Z2461,Z3307,(R u28 Z1412 28)⟩⟩⟩,⟨⟨⟨Z141,Z1562,(R u57 Z2499 57),Z3357⟩,⟨(R u74 Z574 74),Z1839,(R u101 Z2729 101),Z3758⟩,⟨(R u65 Z849 65),(R (R Z2164 u105 105) u122 122),Z2896,Z3974⟩,⟨Z1186,Z2344,Z3225,Z4139⟩⟩,⟨⟨Z267,Z1588,(R Z2615 u59 59),Z3506⟩,⟨(R u94 Z688 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2772,Z3791⟩,⟨Z945,Z2230,(R u57 Z2925 57),Z4016⟩,⟨Z1222,Z2377,Z3270,Z4163⟩⟩,⟨⟨Z386,(R u94 Z1634 94),Z2658,Z3645⟩,⟨(R u71 Z746 71),Z2022,Z2807,Z3840⟩,⟨(R Z1021 u92 92),Z2255,(R u123 (R u121 Z3037 121) 123),Z4042⟩,⟨(R u28 Z1349 28),Z2412,Z3295,(R u28 Z1349 28)⟩⟩,⟨⟨Z500,(R (R Z1760 u66 66) u97 97),Z2686,Z3707⟩,⟨Z794,(R Z2060 u103 103),(R Z2855 u103 103),Z3878⟩,⟨(R u7 Z1145 7),Z2273,(R u57 Z3117 57),Z4077⟩,⟨(R Z1469 u30 30),Z2472,Z3311,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨Z159,Z1568,Z2562,Z3386⟩,⟨Z599,Z1861,Z2753,Z3763⟩,⟨(R u82 Z903 82),(R Z2191 u59 59),Z2905,Z3984⟩,⟨Z1198,Z2348,(R Z3234 u59 59),Z4144⟩⟩,⟨⟨(R u71 Z320 71),Z1594,(R Z2620 u59 59),Z3543⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 Z1910 37),Z2784,Z3818⟩,⟨Z952,Z2234,(R (R u57 Z2929 57) u59 59),(R (R Z4022 u26 26) u90 90)⟩,⟨Z1226,Z2383,Z3274,Z4167⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1712,Z2662,Z3656⟩,⟨Z754,Z2029,Z2815,Z3860⟩,⟨(R Z1046 u5 5),Z2259,(R u123 (R u121 Z3041 121) 123),Z4056⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2430 u103 103),Z3299,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R Z514 u3 3),Z1773,Z2690,Z3713⟩,⟨Z799,(R u57 Z2074 57),Z2862,Z3883⟩,⟨(R u71 Z1158 71),(R u101 Z2304 101),Z3158,Z4107⟩,⟨(R u94 Z1528 94),Z2476,Z3321,(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨Z185,Z1574,(R Z2567 u18 18),Z3424⟩,⟨Z609,Z1867,Z2760,Z3778⟩,⟨Z921,(R Z2218 u105 105),Z2909,Z3993⟩,⟨Z1210,Z2359,Z3257,Z4149⟩⟩,⟨⟨Z334,Z1600,Z2649,Z3589⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),Z2793,Z3824⟩,⟨(R u28 Z975 28),Z2238,(R u57 Z2951 57),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u57 Z1248 57),Z2392,Z3279,(R u57 Z1248 57)⟩⟩,⟨⟨(R u74 Z470 74),Z1727,Z2676,Z3666⟩,⟨Z771,(R Z2035 u39 39),(R Z2830 u39 39),Z3864⟩,⟨(R (R Z1098 u18 18) u30 30),Z2263,(R u28 Z3071 28),Z4067⟩,⟨(R u28 Z1402 28),Z2440,Z3303,(R u28 Z1402 28)⟩⟩,⟨⟨Z529,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2694,Z3721⟩,⟨Z803,Z2117,Z2875,(R (R Z3942 u26 26) u90 90)⟩,⟨(R u71 Z1169 71),Z2329,(R Z3182 u30 30),Z4112⟩,⟨(R u94 Z1540 94),Z2483,Z3328,(R u94 Z1540 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
