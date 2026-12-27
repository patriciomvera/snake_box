import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2482593 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200989720) (lf 155653) (lf 155653)) (lf 2751766563) (lf 1679555) (lf 7047028777)) (node (node (lf 139271) (lf 647226) (lf 139271) (lf 139271)) (lf 4093943821) (lf 50583239688212) (lf 495455339618631728)) (node (node (lf 17044108140563) (lf 123159530176596) (lf 17044108140563) (lf 17044108140563)) (lf 549473243426676778) (lf 68725718491165) (lf 3162371)) (node (lf 2214846487) (lf 1614019) (lf 9445746397716005191840) (lf 3342667))) (node (node (node (lf 2508919334607006007301) (lf 10469425180) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 30239724216359) (lf 7315628109) (lf 7449960491)) (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 999917878962077846) (lf 8523800663)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 35738356244535) (lf 139103053717709) (lf 3195149)) (node (lf 14966579355) (lf 112713432342661) (lf 486445941139456036) (lf 3195235))) (node (node (node (lf 1237127) (lf 11274764328) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 909391) (lf 1024109)) (node (node (lf 14026940557) (lf 15301640259) (lf 14026940557) (lf 14026940557)) (lf 4362477615) (lf 1008925627905638552) (lf 68727731888189)) (node (lf 7969822190145161560200) (lf 96111964126363120197550110) (lf 69825364418591) (lf 3326235)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 56631493189671) (lf 11274616839))) (node (node (node (lf 92919001325701) (lf 548918) (lf 92919001325701) (lf 92919001325701)) (lf 7181000739) (lf 123709085524113) (lf 8523735087)) (node (node (lf 46730922074117) (lf 139651399532616) (lf 46730922074117) (lf 46730922074117)) (lf 12349374612) (lf 1810525) (lf 572024230804963390)) (node (lf 33537319477269) (lf 141300197744825) (lf 53332622934096) (lf 3309887)) (node (lf 123708011454621) (lf 128107668971721) (lf 57731273498697) (lf 14227767303)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 6778331173) (lf 1925327) (lf 128108608430249)) (node (node (lf 253959) (lf 15033172026) (lf 253959) (lf 253959)) (lf 486415150853947404) (lf 120960574849172) (lf 1007735)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 4362575931) (lf 123709890978005) (lf 3227907)) (node (lf 4228112411) (lf 55530505183301) (lf 6913040483) (lf 3342673))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 14832771277) (lf 130857723322538)) (node (node (lf 2214731789) (lf 139650862661696) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 122060220711062) (lf 7986667575)) (node (lf 17593863946260) (lf 35738356211759) (lf 8265136760400524181660) (lf 3244303)) (node (lf 1318945) (lf 125908377247941) (lf 130307766132901) (lf 3211631))) (node (node (node (lf 22541129293829) (lf 109962437656616) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277356552) (lf 1958095) (lf 7315693645)) (node (node (lf 14027071633) (lf 16912449603) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 1794139) (lf 563017030879117372)) (node (lf 32437539397651) (lf 140200686117039) (lf 140202833862875) (lf 3326241)) (node (lf 53330676293649) (lf 40136939708425) (lf 4353900032388126785574) (lf 475143))) (node (node (node (lf 110512261177481) (lf 1695798) (lf 110512261177481) (lf 110512261177481)) (lf 1425579) (lf 6107603027) (lf 140203773485287)) (node (node (lf 86321931657349) (lf 14362992726) (lf 86321931657349) (lf 86321931657349)) (lf 64875347238934) (lf 68725718605909) (lf 140754603065534)) (node (lf 2213753419977885646860) (lf 141300197630113) (lf 53332488618016) (lf 3227973)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 7047274537) (lf 15033171975)))) (node (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (lf 15369314469) (lf 1053962173398220994) (lf 128108407095464)) (node (node (lf 9961593105864873607174) (lf 17046683706) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 47834326425623) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8389107771) (lf 121510733455517) (lf 3293443)) (node (lf 6375858207) (lf 55531042086981) (lf 6913024035) (lf 3277149))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 95668787273862) (lf 13758931085) (lf 893035)) (node (node (lf 5435957257) (lf 1597519) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 123709622509769) (lf 8389615675)) (node (lf 88520954929289) (lf 69823350956063) (lf 53332690034775) (lf 3178773)) (node (lf 35736342749209) (lf 8412670172895966150788) (lf 129757943210148) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 6510223437) (lf 130307833233612)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 4362477609) (lf 6376087635) (lf 17181941980)) (node (lf 10404369013426501156891) (lf 1581121) (lf 140202699579551) (lf 3326247)) (node (lf 88521357631641) (lf 360328107062231048) (lf 130857454854310) (lf 1597447))) (node (node (node (lf 1155085) (lf 15301640246) (lf 1155085) (lf 1155085)) (lf 7315267627) (lf 102157552558725185994768402) (lf 1144045712696787118)) (node (node (lf 117108257235077) (lf 15302516836) (lf 117108257235077) (lf 117108257235077)) (lf 12953526425) (lf 68725987057749) (lf 141304359002337)) (node (lf 3394471143134332092428) (lf 1153027620231053472) (lf 141302345490649) (lf 3227975)) (node (lf 8265006124671624741008) (lf 630851) (lf 860261) (lf 15435874311)))) (node (node (node (node (lf 2483134469) (lf 126454038577176) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 7315529805) (lf 8255283307)) (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 531472590289027094) (lf 974951)) (node (node (lf 118208171548823) (lf 138553498501216) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 123709890928797) (lf 3211529)) (node (lf 12819112095) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3277151))) (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 1695823) (lf 8389501029)) (node (node (lf 2951695242168969035784) (lf 14362001475) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4362477615) (lf 123709622493337) (lf 8255266875)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 53332690001951) (lf 3277079)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 61029942616135) (lf 10200743943))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 5436416017) (lf 8523735147)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 14967087323) (lf 69827243663423)) (node (lf 1286173) (lf 35738289143840) (lf 53332690051153) (lf 3195197)) (node (lf 123708011454623) (lf 119310502125765) (lf 130857387475110) (lf 13422878792))) (node (node (node (lf 5167620109) (lf 12885426234) (lf 5167620109) (lf 5167620109)) (lf 7315365931) (lf 50583239802948) (lf 7449747505)) (node (node (lf 14295474325) (lf 16913129596) (lf 14295474325) (lf 14295474325)) (lf 34638710399003) (lf 68725987057693) (lf 141304291885280)) (node (lf 990878240020267148) (lf 565315) (lf 141302345474209) (lf 3195211)) (node (lf 2886000675) (lf 876623) (lf 7047258153) (lf 17046683655))))) (node (node (node (node (node (lf 286725) (lf 10201022488) (lf 286725) (lf 286725)) (lf 55528088969251) (lf 1794253) (lf 7047028777)) (node (node (lf 253969) (lf 1695802) (lf 253969) (lf 253969)) (lf 7315365925) (lf 120960776315076) (lf 60480387940400)) (node (node (lf 30238247673875) (lf 125358553464916) (lf 30238247673875) (lf 30238247673875)) (lf 549473243426676762) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 4228128799) (lf 1630403) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 10000343173) (lf 10469457948) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 6241755149) (lf 4501501009324950700074)) (node (node (lf 927837191354318982) (lf 125357211287616) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 122060287959190) (lf 8523800631)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 35738356244527) (lf 121510330736797) (lf 3244301)) (node (lf 12819095703) (lf 125908377215173) (lf 468429893160960036) (lf 3228003))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 3837138962656239321096) (lf 1712335) (lf 893005)) (node (node (lf 11879456905) (lf 15302418532) (lf 11879456905) (lf 11879456905)) (lf 4362477609) (lf 977398781112287384) (lf 68727664902236)) (node (lf 1269787) (lf 96114251527134608856825886) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 35736342700049) (lf 1646665) (lf 61029808136231) (lf 11275395112))) (node (node (node (lf 110511187370117) (lf 1597494) (lf 110511187370117) (lf 110511187370117)) (lf 7181131819) (lf 941365585509941392) (lf 69826438324327)) (node (node (lf 46731190509573) (lf 14227767375) (lf 46731190509573) (lf 46731190509573)) (lf 34638307581975) (lf 53332555817045) (lf 572024230268092478)) (node (lf 51129505521685) (lf 106115691323553) (lf 436900847076114464) (lf 3350935)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 57731273498665) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 1794243) (lf 128108474212521)) (node (node (lf 385055) (lf 15301640250) (lf 385055) (lf 385055)) (lf 486421748326416396) (lf 990910679573102740) (lf 974947)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026781) (lf 139103322218715) (lf 3252619)) (node (lf 6375596059) (lf 55531042054213) (lf 7181475939) (lf 3227987))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 14027432077) (lf 1941613)) (node (node (lf 5435957261) (lf 13422362691) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 123709622509781) (lf 8523849851)) (node (lf 13745371906056) (lf 35738356211743) (lf 9298167940976811278492) (lf 3260687)) (node (lf 18144022470681) (lf 125908377182341) (lf 128108474179749) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 97318121808009) (lf 1712209) (lf 8389501005)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 532529) (lf 6376104027) (lf 68726725247036)) (node (lf 50031738724379) (lf 140200686117023) (lf 140202833862871) (lf 3211559)) (node (lf 87045020344130017658339344) (lf 44535120453641) (lf 4353927054535982366758) (lf 1105978))) (node (node (node (lf 110512261243017) (lf 14227767350) (lf 110512261243017) (lf 110512261243017)) (lf 1917099) (lf 5704933395) (lf 140203773485231)) (node (node (lf 10537345173) (lf 15033172047) (lf 10537345173) (lf 10537345173)) (lf 64874877337622) (lf 51133398294557) (lf 140754602934462)) (node (lf 3394471143134332141588) (lf 869299194036617376) (lf 123710025212121) (lf 3293509)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 7047274569) (lf 15033491552)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 1679437) (lf 1925227)) (node (node (lf 1187975) (lf 12885450816) (lf 1187975) (lf 1187975)) (lf 3288719403) (lf 52232641372183) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860061) (lf 139103053766813) (lf 3326211)) (node (lf 3468267126628559306774) (lf 46734412128261) (lf 7181459491) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 126455112851590) (lf 15906611405) (lf 68726792478821)) (node (node (lf 3288604689) (lf 1695939) (lf 3288604689) (lf 3288604689)) (lf 8781505959783715651750) (lf 123709622509721) (lf 8523833451)) (node (lf 119309428007063) (lf 34638576148527) (lf 69825498701915) (lf 3195157)) (node (lf 53328528793625) (lf 1630279) (lf 127558718357668) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 5436448785) (lf 138554371817676)) (node (node (lf 369309464572100627) (lf 13893173320) (lf 369309464572100627) (lf 369309464572100627)) (lf 3288670225) (lf 8255168603) (lf 16980476124)) (node (lf 120407194837147) (lf 35738356260913) (lf 8265145767599913156766) (lf 3195179)) (node (lf 106113677910173) (lf 468414498119122952) (lf 1071984270166769830) (lf 1105987))) (node (node (node (lf 1946296333) (lf 15435874358) (lf 1946296333) (lf 1946296333)) (lf 4093992997) (lf 1744981) (lf 7449976913)) (node (node (lf 14295441557) (lf 15435874383) (lf 14295441557) (lf 14295441557)) (lf 12416524441) (lf 53332555767837) (lf 141304359002305)) (node (lf 720662262378037388) (lf 9445602264933327044768) (lf 123710025113761) (lf 3260743)) (node (lf 2617548835) (lf 745549) (lf 7047258185) (lf 15436144742)))) (node (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 5436448781) (lf 7315742763)) (node (node (lf 1433735) (lf 13893107776) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 531476438915268630) (lf 974935)) (node (node (lf 86871620378758) (lf 139653010145376) (lf 86871620378758) (lf 86871620378758)) (lf 8389107741) (lf 139103322218701) (lf 3227913)) (node (lf 14966595743) (lf 97926681115943859833552900) (lf 55531981545509) (lf 3293535))) (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 663631) (lf 7315693645)) (node (node (lf 9731940489) (lf 14362894422) (lf 9731940489) (lf 9731940489)) (lf 401455) (lf 119311307448473) (lf 8255135803)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 69825498701855) (lf 3195163)) (node (lf 53328528777241) (lf 98531217821735768159698950) (lf 57731273252903) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 139649252048936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959808043) (lf 6510223377) (lf 7449960495)) (node (node (lf 46731190509587) (lf 125357748158536) (lf 46731190509587) (lf 46731190509587)) (lf 97318457376912) (lf 14832853147) (lf 69826438225983)) (node (lf 18143888236565) (lf 292768064666468384) (lf 53332690051105) (lf 3244349)) (node (lf 106113677893785) (lf 110514274869385) (lf 1908841) (lf 1695751))) (node (node (node (lf 9887797112474236461060) (lf 548922) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094042149) (lf 50583239802900) (lf 7315529777)) (node (node (lf 14295408773) (lf 17046683727) (lf 14295408773) (lf 14295408773)) (lf 67624193466427) (lf 68725718556749) (lf 141304291885248)) (node (lf 990879889489035404) (lf 581699) (lf 141302345441441) (lf 3244363)) (node (lf 6644097059) (lf 876635) (lf 57731139051561) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 6778298403) (lf 1925325) (lf 128108608659657)) (node (node (lf 385041) (lf 14227767354) (lf 385041) (lf 385041)) (lf 270242368740163596) (lf 120960776315028) (lf 60480119504944)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 549472143847800858) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 6375612447) (lf 1613893) (lf 9445746397715736690848) (lf 3211601))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 7315496973) (lf 16040960235)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 118761685827734) (lf 7986798679)) (node (node (lf 18143619768329) (lf 139653412798566) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244511) (lf 139103053717661) (lf 3162383)) (node (lf 14966579351) (lf 117111478853765) (lf 486445941139210276) (lf 3342691))) (node (node (node (lf 1630343) (lf 11274838056) (lf 1630343) (lf 1630343)) (lf 468396903785332744) (lf 1695943) (lf 68726792429645)) (node (node (lf 14026940553) (lf 15435874371) (lf 14026940553) (lf 14026940553)) (lf 3288670225) (lf 1008925627905540248) (lf 68727664902204)) (node (lf 17044376608787) (lf 96114251527134608588390430) (lf 105785658228184424664121374) (lf 3244321)) (node (lf 53328528744465) (lf 44535120453701) (lf 4353927054535982596166) (lf 442375))) (node (node (node (lf 92919001391241) (lf 13422362678) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861283) (lf 1008921229322190992) (lf 69826438324271)) (node (node (lf 10182728842672787832836) (lf 14228774996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34088551759894) (lf 68725987057755) (lf 572022031244836926)) (node (lf 51131384602653) (lf 141300197695665) (lf 53332622934048) (lf 3178821)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 860263) (lf 14362001415)))) (node (node (node (node (lf 13020217476) (lf 10201194520) (lf 13020217476) (lf 13020217476)) (lf 6778298373) (lf 1925315) (lf 128108541542600)) (node (node (lf 647199) (lf 15435874362) (lf 647199) (lf 647199)) (lf 486421747923714060) (lf 1761367) (lf 974931)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 123709890977949) (lf 3260675)) (node (lf 4228112407) (lf 46734143692805) (lf 6778806307) (lf 3277139))) (node (node (node (lf 11074183301) (lf 10469629980) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 14832738501) (lf 7315742821)) (node (node (lf 2214731785) (lf 13423370312) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 119311441764553) (lf 8389615723)) (node (lf 17593863946248) (lf 69823350956087) (lf 9298154428528259072156) (lf 3293455)) (node (lf 35736342749213) (lf 7822338331541218279556) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 13892911144) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 401425) (lf 8255152219) (lf 140754468831452)) (node (lf 10404224882845128286226) (lf 105565935485086) (lf 140202833862815) (lf 3227943)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 128108608413863) (lf 12885426183))) (node (node (node (lf 6198790635083801870468) (lf 14362001462) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288686629) (lf 6107619411) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 15034081376) (lf 117108525703317) (lf 117108525703317)) (lf 531458844581478422) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 3394471143134332141580) (lf 1153027620231119024) (lf 123710025212113) (lf 3342661)) (node (lf 8264866511433774596240) (lf 8560262142083443753096) (lf 7047274537) (lf 15301640199)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 15369281669) (lf 5436448837) (lf 7449976939)) (node (node (lf 1302673) (lf 13087801408) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 531476438915366982) (lf 67078128943186)) (node (node (lf 84023517546408279848181766) (lf 125359358771296) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4362575901) (lf 123709890928845) (lf 3350935)) (node (lf 10805829787) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3211615))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 126455515504774) (lf 14832738445) (lf 7315742821)) (node (node (lf 5436088337) (lf 14227767363) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 119311441666201) (lf 8523833435)) (node (lf 119309428072601) (lf 34638576148511) (lf 53332690034719) (lf 3211543)) (node (lf 53330676293663) (lf 56630687899719) (lf 129757741613220) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 6510223433) (lf 1957999)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 4362477585) (lf 6376087579) (lf 140754468831452)) (node (lf 10604478619) (lf 35738356260897) (lf 9371954918371161129118) (lf 3244331)) (node (lf 106113677910169) (lf 468418346611163144) (lf 127558852591782) (lf 1597575))) (node (node (node (lf 5167521805) (lf 16912449590) (lf 5167521805) (lf 5167521805)) (lf 2885984269) (lf 46734814781461) (lf 7449976881)) (node (node (lf 10537312389) (lf 15436734566) (lf 10537312389) (lf 10537312389)) (lf 106115288604825) (lf 68725987057741) (lf 141304358772929)) (node (lf 990879889489084564) (lf 1153027619828400288) (lf 123709890961617) (lf 3342663)) (node (lf 2885984291) (lf 876621) (lf 7047258153) (lf 16912449543)))) (node (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 6241755205) (lf 7449960547)) (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 122610110881943) (lf 974903)) (node (node (lf 117658348609670) (lf 126459138850916) (lf 117658348609670) (lf 117658348609670)) (lf 11658900736126696767516) (lf 123709890863261) (lf 3326217)) (node (lf 10671579287) (lf 117111747322053) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 581639) (lf 139648446742556) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 647239) (lf 893029)) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 123709622395033) (lf 2072701)) (node (lf 7969822186296669536392) (lf 69823216672815) (lf 69825364451415) (lf 3244315)) (node (lf 35736342732817) (lf 127008023060679) (lf 61029808365639) (lf 10469212167))) (node (node (node (lf 79791760605864921497911300) (lf 475190) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7181033515) (lf 101553310987325458780586000) (lf 8523735143)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 1515685) (lf 14967070875) (lf 572024230805094494)) (node (lf 51129505521691) (lf 35738289045536) (lf 53332689952801) (lf 3326269)) (node (lf 123705863938201) (lf 128107668906183) (lf 7047274597) (lf 1105999))) (node (node (node (lf 86321394720901) (lf 1597498) (lf 86321394720901) (lf 86321394720901)) (lf 3288637453) (lf 46734747664404) (lf 60480388137040)) (node (node (lf 954848893111279748) (lf 17047347326) (lf 954848893111279748) (lf 954848893111279748)) (lf 67624193450011) (lf 51132995575837) (lf 141304291655872)) (node (lf 1302559) (lf 680003) (lf 9445746397716005191888) (lf 3260747)) (node (lf 441375855776923683) (lf 12175328519692063703106) (lf 860233) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766533) (lf 1794255) (lf 128108608659625)) (node (node (lf 647185) (lf 14362001466) (lf 647185) (lf 647185)) (lf 486421748326416420) (lf 118761551593620) (lf 59380607877168)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 549473243359428634) (lf 105181121517887267174711324) (lf 3219847)) (node (lf 2080595991) (lf 46734412161093) (lf 9445746396616225063072) (lf 3244369))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 3984911095072614285324) (lf 16040943787)) (node (node (lf 1140957193) (lf 138551351017536) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 999917878962077846) (lf 7986798647)) (node (node (lf 18143619751945) (lf 139654889193596) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956091) (lf 139103053652125) (lf 3211535)) (node (lf 14966841503) (lf 125907571875973) (lf 130307766132933) (lf 3162479))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 468400752277372936) (lf 1827023) (lf 8389501029)) (node (node (lf 11879587985) (lf 15436636262) (lf 11879587985) (lf 11879587985)) (lf 401449) (lf 1008925627771322520) (lf 68727664771132)) (node (lf 32437673631771) (lf 96114251522628260181950494) (lf 105785658223678075989245982) (lf 3277089)) (node (lf 53330676293657) (lf 57729259987013) (lf 4353927054535982596134) (lf 1105974))) (node (node (node (lf 110511187435657) (lf 647222) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318601250) (lf 5839167571) (lf 110621361574202983892762670)) (node (node (lf 10182981044251920580612) (lf 14362001487) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 64875347238950) (lf 53332555816989) (lf 140754603065566)) (node (lf 51131384569877) (lf 141300197695649) (lf 53332622835744) (lf 3195205)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 7047274569) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 13892780056) (lf 1089541) (lf 1089541)) (lf 11342749829) (lf 1925339) (lf 128108541313192)) (node (node (lf 647215) (lf 16912449594) (lf 647215) (lf 647215)) (lf 486421748326367244) (lf 52232641470535) (lf 1007715)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 4094124061) (lf 139103053766869) (lf 3285391)) (node (lf 6375596055) (lf 55530236715013) (lf 7181492323) (lf 3178845))) (node (node (node (lf 13221666949) (lf 13892812828) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 15906480325) (lf 8389501035)) (node (node (lf 3288473609) (lf 1695811) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 119311441764505) (lf 8389615707)) (node (lf 17593863929864) (lf 69823350956079) (lf 1826911) (lf 3326223)) (node (lf 53328528793629) (lf 8412634141899923931268) (lf 129757943210180) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123428) (lf 5436448841) (lf 139104127590605)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 6241869851) (lf 17181941996)) (node (lf 10404368998033204142098) (lf 139650795946142) (lf 140202699612375) (lf 3309863)) (node (lf 87046201075363972919820304) (lf 468418346611163204) (lf 130857454854342) (lf 12886007872))) (node (node (node (lf 7379454313395251101828) (lf 15033172022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042155) (lf 5839151123) (lf 1076488969238724782)) (node (node (lf 10268876933) (lf 15301640271) (lf 10268876933) (lf 10268876933)) (lf 12953526441) (lf 53332555767885) (lf 140203706269886)) (node (lf 3394471141484863324172) (lf 1153027620231119008) (lf 123710025212065) (lf 3211591)) (node (lf 8265006124671624773776) (lf 647245) (lf 57731273269289) (lf 15301927012)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 125355601207428) (lf 6241787981) (lf 7315742819)) (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 531476438915366934) (lf 1040503)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8389140541) (lf 139103322218709) (lf 3178761)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 1876069) (lf 3244383))) (node (node (node (lf 73735) (lf 125354795368476) (lf 73735) (lf 73735)) (lf 1384489) (lf 15906480269) (lf 8389501035)) (node (node (lf 5436219409) (lf 14228676692) (lf 5436219409) (lf 5436219409)) (lf 3288719401) (lf 123709622493385) (lf 8523833403)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 69825498701911) (lf 3227927)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 1892455) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 53331750363153) (lf 7449960551)) (node (node (lf 15944596496403) (lf 117661166649416) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 4501428942933745877018) (lf 2089087)) (node (lf 14631026843) (lf 35738289143856) (lf 1843297) (lf 3309867)) (node (lf 123705863954585) (lf 468418346611146760) (lf 1071984270166769830) (lf 13422362631))) (node (node (node (lf 1946263557) (lf 17046683702) (lf 1946263557) (lf 1946263557)) (lf 7315218469) (lf 51132995510293) (lf 7449944113)) (node (node (lf 117108525670533) (lf 16912449615) (lf 117108525670533) (lf 117108525670533)) (lf 105565532782744) (lf 53332555702301) (lf 141304224555201)) (node (lf 990879889489084556) (lf 1597507) (lf 123709890961569) (lf 3162443)) (node (lf 6644080675) (lf 745551) (lf 7047258185) (lf 16912539772)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 7315497029) (lf 8255299691)) (node (node (lf 1695903) (lf 117660629778496) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 122060287959238) (lf 8523800679)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 1564735) (lf 139103322218653) (lf 3178765)) (node (lf 12819095707) (lf 125907840344261) (lf 486445941139456068) (lf 3342687))) (node (node (node (lf 1122439) (lf 11274731560) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 778319) (lf 8389501005)) (node (node (lf 11879456909) (lf 15033983072) (lf 11879456909) (lf 11879456909)) (lf 3288719401) (lf 1008925627905638600) (lf 68727732019261)) (node (lf 7969822190145161576584) (lf 69823216672799) (lf 69825364451359) (lf 3277083)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 61029808365607) (lf 10470088732))) (node (node (node (lf 92918464454789) (lf 12885426230) (lf 92918464454789) (lf 92918464454789)) (lf 3959775267) (lf 123709085556937) (lf 7449927727)) (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 1351829) (lf 122060556427418) (lf 572024230805094462)) (node (lf 18143888187405) (lf 35738154827808) (lf 53332555735073) (lf 3277119)) (node (lf 106113677893777) (lf 128107668906181) (lf 7047274597) (lf 1695879))) (node (node (node (lf 112159850864772) (lf 13422362682) (lf 112159850864772) (lf 112159850864772)) (lf 7315365937) (lf 414377900465750036) (lf 60480388137008)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 279256166205571098) (lf 68725718556701) (lf 141304157438144)) (node (lf 2214846491) (lf 811075) (lf 8302034753247350751392) (lf 3293515)) (node (lf 1351717) (lf 1695949) (lf 860201) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c2494c2cb06ad 0x179448e492b8be2 0xe8c241492d8be2 0x139c2988564925f) (w 0x114427b85689263 0x43c19582e89267 0x8a432f85c6926b 0x24e60858498926f)) (q (w 0x894173493b8d52 0x1036206800c927b 0x1dea49fc6b10d89 0x1c1fe87090f66) (w 0x25404b834c9283 0x251607f82e89287 0x1c384c70b0e11 0x1c143db87268e17))) (q (q (w 0x51c4a3c0070122 0x5c40b580770292 0x252e0e383589293 0xd5a4a6c38508f9) (w 0x253e18086c504e2 0x25460ec81e90145 0x1c5604887150e5d 0x1a9c175472f8eea)) (q (w 0x1c943da871692a7 0x1b1a4aac09100ba 0x8942e3495789fe 0x256e29286d292b3) (w 0xd7a4aec52f0db9 0x15924afc2c30372 0x181c2e849618a6e 0x13cc0e0856492c7)))) (q (q (q (w 0x259e29286d092cb 0x1de24b4c5190909 0x2441fe87270f6e 0x25b632f865712d7) (w 0x94a4b7c3370dc1 0x25c630582f30422 0x25ce17882f31085 0x25d607984bb0279)) (q (w 0x22824bbc0f30915 0x1f2c00649798de2 0x2394051487d90fa 0x22dc006497b8fc6) (w 0x1d4e3db8752916f 0x1cd439dc7b70e75 0x25fe279848092fb 0x223a4c0c46708f9))) (q (q (w 0x28a4c1c31b061e 0x1904343498585ae 0xe041c183e8930f 0x177c2d14989801a) (w 0xe8c2d9498b8b12 0x263e31e85a4931b 0x1aac4c8c6470d89 0x26561de84a49327)) (q (w 0x1b323b9c7ad0ee5 0x1b324cbc42f085a 0xd7a4ccc62b09c2 0x13c42b4499b862a) (w 0xd241a580a2933b 0x2686379836f133f 0x99a4d1c31f06b5 0x2696142828f0c36))))) (q (q (q (q (w 0x4da4d3c6470d95 0x14dc37049a983b6 0x3b429284849357 0x26be19b88a8935b) (w 0x1bc44d8c54b0dd5 0x26d6184888e9367 0x12a23bcc77907f9 0x1bcc36749b7877a)) (q (w 0x26ee32e867c9373 0x12224dec3a30b5d 0xcdc17449bf89c2 0x77445049c18d46) (w 0x1adc18049c383b6 0x1b9434486e2938b 0x1b9623384968dc7 0x271e0d084dd0aa9))) (q (q (w 0x272630a861d0b3d 0x272e05780ad06b9 0x2736351832d1279 0x1a1a4e7c6ab0d89) (w 0x274e16a89d188b6 0x16824eac7b70e09 0x14dc37149d78b12 0x1ddc1fe49d98cba)) (q (w 0xa9c05149db8e06 0x145c36849dd818e 0x18c1d283e893bf 0x278e078848693c3) (w 0x16ca4f2c32d06ad 0x16ca4f3c2130756 0x27ae1d189e98c0a 0x27b60cd80c70145)))) (q (q (q (w 0x1d7e39587ad0ebd 0x11721a3c091068e 0x1d0c3c181cd00ae 0xa7404887250e06) (w 0x1c0e05a82410492 0x1c7a4f7c50f0911 0xff403d87770f6a 0x9023bbc45108b6)) (q (w 0x1b124f8c5e3044a 0xbaa4f9c5a10d1e 0x24fa4fac0390076 0x1a9c49e493f8c82) (w 0xef430285d4927b 0x27e622a83d493ef 0x1a3c2d049fb8c02 0x16ca4ffc6c913fb))) (q (q (w 0x15c0954a01874e 0x28160ce81569407 0x281e110833305cd 0x1c1438387270122) (w 0x40c083869d000e 0xff4387877c8e0f 0xd5a3bec7910e1f 0x282e1658a098612)) (q (w 0x16c2506c2070491 0x15c0974a0f8c0e 0xd7a509c1bb1423 0xe2c2404a158596) (w 0x28661c58980942f 0x286e2d1869308f9 0x162450ec63d0b41 0x28862798a16943f)))))) (q (q (q (q (q (w 0x902511c1c70251 0x17cc2d24a258432 0x156c0944a278716 0x28ae2c4859e9453) (w 0xd62516c2090491 0x1dec1fe4a2f8372 0x28c634e88768ef7 0x15a2519c30b145d)) (q (w 0xc8449e4a3588aa 0x284e06f8a12946f 0x282251cc2c306bd 0xc845054a3b8642) (w 0x28fe233847a947b 0x4bc09480510e0d 0x287e2ef8a1e9483 0xb9a521c1c106bd))) (q (q (w 0xc841734a458432 0x29260dc8a14948f 0x2443c187b50e49 0x29361618a429497) (w 0x1712527c1a102ad 0xb2c5214a518b12 0x1c9e393809094a7 0x29560dd810b0251)) (q (w 0x15a252bc3211465 0xed42e44a598376 0x297635482e894b7 0x8641234a5f8216) (w 0x298e29784a894c3 0x29961c2862b0b69 0x28aa533c45507ad 0x40c4a34a2b8716)))) (q (q (q (w 0x1a4423d4a69820e 0x29860238a6094d7 0x2642536c06b07d1 0xf52537c6b1061a) (w 0x12b42424a7188ae 0x29d631586d294e7 0xb823c0c78107f9 0x13e43634a7785de)) (q (w 0x21da53dc6b114f3 0x1c6a53ec9250d4e 0x40c095471b8f66 0x2a06035825494ff) (w 0x1da2541c10b0255 0x1c0400347698f66 0x1aac37047018f6a 0x11b42988494950b))) (q (q (w 0x3fc29784a2950f 0x1f2e3e580a29513 0x1b1a545c0ff0945 0x11543434a8d8d56) (w 0x2a462338498951f 0x1b1c549c69108f1 0x2a5e16c8984952b 0x2a663e186030fb1)) (q (w 0x2a6e42485ed11b9 0x2a6c30185eb10ad 0x2a7618f893c9537 0xdbc1ba81a31309) (w 0x2a7e26c849e930b 0x4da550c1a30145 0x11d42d14aa381fe 0x119c23c44758d26))))) (q (q (q (q (w 0x2a9e0ac852c954b 0xec2554c31f06e1 0x1a7443643b18702 0x1a5c5184aab8d36) (w 0x116c16986849463 0x11962148464955b 0x242395c7ad0e55 0xd0e1a1875f8ebe)) (q (w 0x1612253c3bd094d 0x1a12557c4470886 0x1ba2558c44b0caa 0x2541a74ab38cd2) (w 0x1ed43a14ab5812e 0x2440e58ab78e4a 0x2aee2fb88489573 0x128255ec0d50271))) (q (q (w 0x125255fc7e70a5e 0x242560c561078a 0x136c0b94ab7956e 0x2b1623a84789587) (w 0x2b1e2a0853d12d5 0x502564c6ab0d85 0x220c3e54acb80d6 0x2b3626c86ea8f97)) (q (w 0x53c00387090e79 0x1c4c3b187a48e13 0x1b0a39ec0070b2a 0x14bc37747a589e2) (w 0x1964169896a959f 0x912568c67d0d0e 0x1c140034ad3844a 0x2b5608582ea8e0b)))) (q (q (q (w 0x1cd21a0c75f0681 0x2423afc00713aa 0x185436e472b8e56 0x29b61de8a6c93ab) (w 0x2b5e233810b092d 0x171a56cc3bd0b9d 0x2b7632e8adb8b12 0x15343768ab10b05)) (q (w 0x271a558c99f0dea 0xe0c1e049c7888e 0x8ce02182328783 0x154a1dfc383077d) (w 0x11243384553888e 0xebe1c083ae8ce3 0x8d22aac4470aa9 0x10c11842358086))) (q (q (w 0x19be224866e8463 0x47208dc0410235 0x110c231411d8082 0x1b601f806c88c7) (w 0xeb2037c03f00dd 0x111c4f643ad8702 0x277622489dc93db 0x44a232c44308c9)) (q (w 0xe408a41138072 0x45e01c8116822b 0xeda22ec43b08b9 0xf41dc43b7807a) (w 0xeee01e83ba8773 0x16a02cc03700b1 0xdc02e405b806e 0xe5e1bc839680bb))))))) (q (q (q (q (q (q (w 0x15121cdc3790735 0x10fc2a14545887e 0x151e21f85468a87 0xe62333c4410ccd) (w 0xdfc2ca439986f2 0x11c61be84708b2b 0x442115c03b0455 0xec11641118072)) (q (w 0x25c60358970845b 0x27824ebc5df13ad 0x1a9c49b49e18976 0x255601b8954926f) (w 0x294a56fc317127d 0x1aa449a4a53862a 0x1dde21d8776926b 0x2612534c03914d1))) (q (q (w 0xc3c4a449858082 0x1c0e21d87029293 0x1a389c713000d 0x1c44003470d8e1a) (w 0x1c463948090800f 0x242392c7250121 0x1dfc1fe40918e5a 0x1ca63c6847087fb)) (q (w 0x1652238c78b08e1 0x1e8c2ca472d8f42 0x1dfe3da87928b2b 0x1c923c5c7b50f4d) (w 0x1edc39047258f6a 0x1cce3db87328e43 0x1d9a3acc7b70eb1 0x1edc38247678f6e)))) (q (q (q (w 0x1de63db87788e0b 0x1dc2396c7b70e59 0x1ecc39b47718f66 0x1d363d9874c8e6f) (w 0x1652238c7b308e1 0x1eb438645958f66 0x1e363ce879a8e1b 0x1a3b5c79d0ed5)) (q (w 0x1e7404840078f3a 0xff63ce83fc8123 0x1d0238ec7630e39 0x1d8c3a447418ec6) (w 0x1d463b187508e93 0x1c4a3aec7630eb9 0xe0400647138ec6 0x1006200800c8703))) (q (q (w 0x321bbc3770019 0x102c00643838706 0x1d8e3e8800c8817 0x323c9c8b10019) (w 0x22b4006479b9166 0x1e86423800c8f3b 0x323d1c8cf0019 0x20a400647a79186)) (q (w 0x1ece463800c8f5b 0x323dac8bb0019 0x218c00647b7912a 0x2026404800c8fa3) (w 0x32414c8cb0019 0x2c208400d917e 0x10463ea84108017 0xee21dbc37b076d))))) (q (q (q (q (w 0xdec1dd43b986f6 0xede21e83b68777 0xeea1dcc43d0771 0x1f7c3cd43bb887a) (w 0xf0622283c08f37 0xdda1dfc445077d 0x1141c143778fa6 0x1d8e01a87628707)) (q (w 0x10423c9c7dd0f25 0x1f643ce44118fbe 0x1e863e187a08f3b 0x1e9a3d1c7fb0f45) (w 0x1efc3d647a78fde 0x1ece3f987b28f5b 0x22da3dac7e70f69 0x1f3c3db47bf8fc6))) (q (q (w 0x1f463e387d08f6f 0x20a23eac7bb1011 0x1fac00647df8fee 0x1f8e3548ad6801b) (w 0x1c0a383c0390e0d 0xe0424447038306 0x4dc257811c8fd7 0x1ab43bd48098282)) (q (w 0x1b2c36284ed0a02 0x211e2c686949053 0x1e0438787290e26 0x1222431c5330a6e) (w 0x122244ac433085e 0x1e4c4a348ad8862 0x1c543cf48b186ee 0xb04317896a9167)))) (q (q (q (w 0x6760ce811c916f 0x22ee4258845128d 0xb9a45fc6690b9d 0x25416d48c38d46) (w 0x232e31e8686918f 0x16cc2d8842f0759 0xc541848822919f 0x2b86165868695af)) (q (w 0x2b8e21e872f0775 0x2b9610e82010489 0x2b9e11082b7048d 0xb1c3434ae994d2) (w 0x2bb61c6848095d7 0x251a577c21d14d1 0x13543844af184b6 0x271418186e104be))) (q (q (w 0x2bba579c6a30d6e 0x81c0104aef8442 0x38c03b838d009e 0x27ee02b89fa95eb) (w 0x270457bcaef05cd 0x282257cc3370d46 0x18ac3434afb8586 0xf5c23b856895fb)) (q (w 0x15c30084551422 0x53c4be811295ff 0x11444b5497d81a2 0x2bcc0418af89603) (w 0x2c1631e8a269607 0xb9a583c7e3110d 0x2c2e3518b098442 0x11ea586c00b0f6d)))))) (q (q (q (q (q (w 0xb1c1244b0f88d6 0x2c4e16982489623 0x2c561628073051d 0x2c5e235810301a5) (w 0x2c6612f859103f9 0x4bc094805114d1 0x15c30082489637 0x1440e2812e963b)) (q (w 0x14cc29d896a963f 0x2c8e005887c9643 0xee2592c5890b91 0x1b7a593c7110ee2) (w 0x26aa594c69f0cba 0xecc1e749ab8d42 0x2cb632c87789657 0x2cbe22b844d1641))) (q (q (w 0x138c598c4ef0f01 0x2cd6153866e9667 0x2cde2e782af0461 0x19c259cc3bd13ee) (w 0x2cee2e785d5055e 0x2ca259ec9ab10d9 0x8545004b3f8d6e 0x2d0e35b89aa9683)) (q (w 0x2d1606f84f308f5 0x2d1e434800b0fa1 0x2d260e381b91069 0x26aa5a5c2090b41) (w 0x1c425a6c6b7064e 0x4aa5a7c32f0662 0x1eb25a8c039006e 0x119c5a24b538016)))) (q (q (q (w 0x2d5e2ec88f496ab 0x11ea586c89b1619 0x2d544874b5989d6 0x28ce1938a3296b7) (w 0x1b4a5aec00b0f7d 0x8642e84b5f8c9a 0x18142d74b618482 0xcec370439f873e)) (q (w 0x1964316867e96c7 0x11a4271847a96cb 0x18b42c585a096cf 0x197434f86dc96d3) (w 0x2db600587a096d7 0x17425b7c63b0ef5 0x21345b64b718caa 0x2dce277839896db))) (q (q (w 0x2dd6235847b08fa 0x16945bbc3910ef1 0x166c23e4b7996d2 0x82c382846b0d2a) (w 0x2ddc50d4b7b8406 0x1c125bbcb7b16d2 0x1b7a5bdc47d072a 0x1adc19c8b7d8cc2)) (q (w 0x19fc2288b2c96ff 0x190c3bc4b2d8d0e 0x2e061638b2d0c62 0x80c2c684750d29) (w 0x2e1610082489707 0x2e1e35b853b16c5 0x2ddc39c8b75022d 0x12c393872b0ece))))) (q (q (q (q (w 0x4a40978b67163e 0xb4c22d80b896eb 0xdfc34a40b980a2 0x10fc36e4b8986fa) (w 0x163c3bc4b8b8882 0x2e3e0688708971b 0x1b825c8cab7039d 0xe625c9c183030a)) (q (w 0x11ac23d847d083a 0x1c9439387650e0a 0x1adc0c78b62972b 0x2e3e26a8b8e96c7) (w 0x11ac3afc75f022d 0x14cc26b4b9788ce 0x2e25ccc46909c6 0x2d9c5bb40b9838a))) (q (q (w 0x3845c1870496ef 0x11ea5c1cb7701b2 0x26025cdc4690996 0x1e642a18a3f083a) (w 0x63c0944b9d8ef2 0x70c1ae4b9f8362 0x2d8c0944ba1859e 0x21ba5d1c6b71726)) (q (w 0x1a525d2c85f0dee 0x4141c383bb171a 0x11541eb83d508d6 0x1c143b880571406) (w 0x2d443938711172a 0x2e362ff8b671712 0x2e9e15e832306ad 0x402581170255)))) (q (q (q (w 0x1cac3b287390732 0x9025d4cb510e4a 0x27543bc4bab856a 0x157c2ad837915a2) (w 0x2e2c23d847d09de 0x181459c49d596ce 0x27541be8b8095a3 0x2e2c5bf87270bfe)) (q (w 0x2d9c5a88ba30d6e 0x2dcc4c049d58d2e 0x2ddc57c8b75147e 0x1c9c2ff86b70d2e) (w 0x28445a887250eca 0x11f25b9c12f0096 0x2dca5d6c37d06f2 0x1adc5c589d593aa))) (q (q (w 0x1a5c5bf8bad1746 0x2ebe5cd854296e7 0x1adc19b8a5f0dc2 0x135a5d9cba51763) (w 0x11a40a584eb1736 0x2ede0b2847a976b 0x2dfc39587991765 0x2e8c35b8b8b16a2)) (q (w 0x2be45d24bb38d2e 0x2dce5b98bb29773 0x1a541c8858b0ef1 0x142358b9508fa) (w 0x15a25d9c727175a 0x53c277897f082a 0x45c39a873b0ef2 0x2eee5b38bad01a2)))))))) (q (q (q (q (q (q (q (w 0x1d2a598c7131661 0x1a54116859d0e5a 0x7cc235810308fa 0x1e545d8822c977b) (w 0x81c3824bb18e96 0x1adc5de8bb1177f 0x1d2a5d8c1f3175a 0x19745d84bbd8e0a)) (q (w 0x91c34282490c2a 0x2e8c5a885ff0d0e 0x2cc0958b1f010a 0x1a5c028812f016a) (w 0x2e725b9cb731763 0x1bf4393872b0aae 0x2e2c36b8b7f0cb2 0x14125cec6970d6e))) (q (q (w 0x119c4c0847b083a 0x1cac3c787990a86 0x14125e0cb9b0e4a 0x11f25e1c70f0f22) (w 0x2e725e2c47b083a 0x1b8436f8ba11736 0x2eb45b98351064e 0x1a5c35b8b511746)) (q (w 0x140008b8c96e7 0x2e36163867e800b 0x2f143bc861d0c2e 0x2e765b38bad0d2a) (w 0x2e8622884ef0ac1 0xc1c0fe821d0689 0x25fa1a2c14f0402 0x9941a28a130732)))) (q (q (q (w 0x2d445b38bad0e0a 0xb1c12342658e76 0x98c18382e3068b 0x4bc08b81bb029e) (w 0x1de4132804b0256 0x1a4c23385471742 0x2ddc39d8b67173a 0x145a88bad0bfe)) (q (w 0x1d942ff8bad16ee 0x1c9c04887610e4a 0x2d4439587390f32 0x9965e28778800b) (w 0x1c9c00286910d72 0x165a88b67175a 0x1d8647d86f31131 0xa7c2ca859b0481))) (q (q (w 0xe622cdc2bf0cbe 0x1a1433f84550b32 0x276c3bd87650b36 0x185c33f4599857e) (w 0x9022ccc5990c3a 0x9220fbc21b03ee 0x16622cdc04b003e 0x166c34a82bf03ee)) (q (w 0x2d9c5d6847d178a 0x80412041f7857e 0x2eb4389821b0b33 0x91c11081168437) (w 0x86c3c046178256 0x19fa10dcb67175a 0x86a5cec65b0c62 0x151c30b8ba10096))))) (q (q (q (q (w 0x2d9c0fb846708d6 0x1cd415f85ff16a2 0x82412041f78f2a 0x166c1cc829f0437) (w 0x1d9423e85ff057e 0x2d9c5d68bc513b6 0x2f1e31e867e8c2f 0x11f42cd83990c2e)) (q (w 0x276c3b285ff057e 0x185e5b38bad178a 0x1154123829f0d09 0x185a5e4c2bf00ae) (w 0x17fc5e481f70d22 0x1a1c20f848083ef 0x1de430bc45109de 0x1415f8b9d03ee))) (q (q (w 0x2d9c5d687610bfe 0x2ddc1cc89809797 0x1c943938b750eca 0x19fc343844108a2) (w 0xc8417d86d30c56 0x17fc168835f06ba 0x12c5088b51175a 0x2bda5bac1c7025e)) (q (w 0x119c23581170642 0x10ec21f856695ef 0x2f36191835c96ef 0x2f2c0e38b75057a) (w 0x2dd64238398857b 0x1c4a5e5c20916d1 0x98c3c04bcf84be 0x2f465d68307179e)))) (q (q (q (w 0x1d941cc82031439 0x11f43c089db0e26 0x2f4434786910d72 0xd7250ecbad0bfe) (w 0x13bc50e4bd185a2 0x4040c3804b0aca 0x4a4097818d031e 0xaf404681b31422)) (q (w 0x90215ecb6716a2 0x1a14343829f0b3a 0x167433f4a1d857e 0xafc14e82a10482) (w 0x2f4c12d830697a7 0x28742af81291776 0x1c9c3b28bc90732 0x2d9c5d6877913b6))) (q (q (w 0x27e250ec5ff16a2 0x1d945e5839900ae 0x27e65a8872515c6 0x28744fc82bf1739) (w 0xafc5d449f98bfe 0x27e42cd8395071a 0x1a7434d86890bfe 0x2f1423e847b0d32)) (q (w 0xd7a4fcc2bd0d1a 0x159a50ec2d10612 0x71c50e4bbb8a8e 0x2f4e0e38b76943b) (w 0x8fc33f4bd58ec2 0x1e041cc862116d2 0x1b4c5e7862b0eda 0xc1c508812f0096)))))) (q (q (q (q (q (w 0x4a40c68101030e 0x27e404481b30bfe 0x1a24346847d178a 0x2f545d68b67057a) (w 0x18ac22e86868113 0xc8c39286d30f06 0x2d441688a1117a2 0x9dc381423f8bfe)) (q (w 0x199c182867f0d0a 0x1ebc28283fb099e 0xd5439280910f1e 0x1c3a15ec2d10646) (w 0x14143c8872b0cb6 0x1c0e3d786668a0b 0x133c183829b0122 0x18ac33f850507f6))) (q (q (w 0x8fc0dc82bd0da6 0x1a3434c847b178a 0x2d441688bad0d12 0x29d433f42bd8bfe) (w 0x1416168850513f3 0x1d941cc845d1195 0x9dc33f4bd78f06 0x8b434a83050b7e)) (q (w 0x15c58e824703e6 0x1c94048874f17ae 0x166c190832306aa 0x1aec2678afb05a2) (w 0x2eb423d847d0a0a 0x2bdc50143058372 0x1c943958bd70e72 0xb442ff859b16a2)))) (q (q (q (w 0xc1c3a0814e8b7f 0x19fc32d829b0f02 0x16fc19186d30c56 0x11a423585050902) (w 0x8fc0dc83050d22 0x17fc5a882d1175a 0x1054240423f857a 0xc1634382bd882e)) (q (w 0xb4411f86d30c56 0x6c45e8423f8bfe 0x11043424505864a 0x141411f85bf8876) (w 0x22a211fc5ff05a2 0x1bdc48d497992f2 0x8fc4bc4af78de6 0x4ba044c08915ee))) (q (q (w 0x2bdc4bc823f8386 0x2dcc0448051163e 0xbde17b82e08113 0x1c445b9c5350ac9) (w 0x7e43c0870b09c6 0xa7c1448621179e 0x5ec0ff80710482 0x1f34412889305ee)) (q (w 0x1ec43334bd78c56 0x184c4eb829b179e 0x165c32882090512 0x8cc1594bcf8c56) (w 0x16cc0a986050146 0x9ac1d3800b00fa 0xb841b083650f46 0x1e8a0a9c8fd0ff6))))) (q (q (q (q (w 0x1bcc5af81530052 0x54c5e7892082a7 0x5ec0ba8071086e 0x1fe446688e1107a) (w 0x114432a8bd70de6 0x1b4c31586870cfe 0x233438241538bfe 0x7cc17b87270de6)) (q (w 0x91c0ff803b053e 0x54c0d981270492 0x354343867f08aa 0x17fc5ea80e101b2) (w 0x37c50e86d30c56 0x18ac163868708b6 0x4b20a9c5ff0da6 0x1722119c039006e))) (q (q (w 0x138c2b2426b8b22 0x50c5cc8b808567 0x1f14410872702ea 0x2dfc5c58b8715f2) (w 0x2cc21b0c6b71712 0x15a40f985330cb2 0x92412385670d0a 0x1440e282d308b6)) (q (w 0x17fc5c483610102 0x54c34b86b71716 0x38406c80df01aa 0x1c1410f86668103) (w 0x1ebc22e83f107ea 0x1c9c39280910f06 0x90421d829f006e 0x1a1c33f8b1d0492)))) (q (q (q (w 0x1b4c17b862b03fe 0x20d4378883c82a7 0xa4052807e86c3 0x1b4c17b8153086e) (w 0xb44282836102f6 0x54e57b85ff12f2 0x2f440ff81270491 0xd4419382d105ee)) (q (w 0x1eda1b0c5ff01aa 0x209417b817b0052 0x1bdc45e8bb886cb 0x2e2c06a836106ca) (w 0x2bea1b2c6970d6e 0xf7446c43f1864e 0x19542e884a30952 0x245c48589c708b2))) (q (q (w 0x5d4343867f01fe 0xcdc4e0893d0216 0x1b4c5d288350c56 0x7fc10c82f70dee) (w 0x1441698249048e 0x3542ff836106ca 0x38404081530dae 0x22406a80df01b2)) (q (w 0x1a6c39c81148103 0xbe45d9872b01a6 0xc8419182fb064a 0x11ec2af8bd106be) (w 0x274c5b3800108d6 0x17fc168868708aa 0xc940da8bd08113 0x1ee453a808881a7))))))) (q (q (q (q (q (q (w 0x196c3bd4089901a 0x456382870b0e4e 0xa220a9c0f50fa9 0x7fc038824103f2) (w 0x18ac0a982f702f6 0xd861858a4285f7 0xd961208015048d 0x18841168321060d)) (q (w 0x1d340a786b90cae 0x1c9c388873b0ef2 0x114408a8365053e 0xbec4e986870cfe) (w 0x2d9c04486d30c56 0x34c40687b9100e 0xb442ff83610ffa 0xc241474089900a))) (q (q (w 0x5ec31581ff00e2 0x35440286d305ee 0xb441b087fd0112 0x1bcc3788805102a) (w 0x2f145e14089903a 0xbee5cd847b01a7 0xd621b0c3f10111 0x200221bc30b0382)) (q (w 0x116c3934505866e 0x15a232dc687165a 0x2c843a184ef0396 0x196c16986790e4a) (w 0x1b8436f865914ea 0x20343dc88070a0a 0x17fc5c38b7f0d6e 0x201437b88150d2e)))) (q (q (q (w 0x1d0e0df85688a0b 0x201c4e3ca750cb5 0x2e1c5bf880d0f72 0x1a5c2ff8b67058e) (w 0x22440286f7102a 0x1cd40718704965b 0x32c29981130a0a 0xb9c10e86e11686)) (q (w 0x201c40083371382 0x1a5c5c386b70f72 0x2cb440286f7102a 0x20604083610112) (w 0xd1c58d8aef0b31 0x4a4097818d0096 0x1c2c3aa82668113 0x1c414481f90c42))) (q (q (w 0x208c0ff817b0482 0x37c06c80e105ee 0x19fc150808901aa 0x1f24369862b13a6) (w 0x2f441a8888110f6 0x200c2ff82d1038e 0x22644886f11112 0x2c7412381f30459)) (q (w 0x1d343c4845d00ae 0xcb41688b4f0e2a 0x14411f43478662 0xaf432e834686c3) (w 0xcbc16886870cfe 0x14160ff8b1c868f 0xd1a2ccc1b91335 0xd8444087c914ea))))) (q (q (q (q (w 0x1ad437043478bfe 0x19843938bc10ef2 0x1a1c33f82bd0cb2 0x6c40dc8a750d2e) (w 0x1bf42ab834717a2 0x21ec3e485ff05a2 0xd8436b83511102 0x5ec014887c868f)) (q (w 0x35406f82f71046 0x200c0448351068e 0xd1e0c681288113 0x3d443e43618366) (w 0x1f245c08726965b 0x1bcc448888110f6 0x2cc643c86f71112 0x2244598833d10b9))) (q (q (w 0x17fc1b088790de6 0x1bdc4448b67163e 0x1f244e3436190f2 0x16824e3c88110f6) (w 0x1da41cc8b318406 0x404025847d0e26 0x1a4433987810ef6 0x2bfc094812f0d1e)) (q (w 0x6cc37085671742 0x196433089c70a76 0x220443d87c913f2 0xb1c34b8b670bfe) (w 0x2224379889106c2 0x200c04488790dee 0xbac091824686c3 0x2bfe16389c7843a)))) (q (q (q (w 0x2d3e19f833d0e4d 0x1c9c29d81b30325 0x27e25c0cb4f14d2 0x1c145c08661057e) (w 0x1c40a180b915fe 0x208c0bd817510ba 0x35406f80d901c2 0x222434b85ff06c2)) (q (w 0x21e437986f71122 0x21ec44088030112 0xd7a040c0810f92 0x2e42044c2d1038e) (w 0x19645088779176a 0x1a1c33f82bd08ba 0x1e243938bad0d6e 0x9921b0cb510e2a))) (q (q (w 0x2e6c2a1865908ce 0x2eb45c586e10dbe 0x2e9634d86e49703 0xadc36f829f0481) (w 0x4ba5d9c6b70672 0x1b425dcc051036e 0x287448040818102 0x287637986f1113a)) (q (w 0x1c425aec8e516b9 0x114422d83970ed2 0xb1c3438b1d0b36 0x169437b8901170e) (w 0xfc4104889d1766 0x242434b88e30fc2 0x196a5d9c62b143a 0x1bdc4808b7f170e)))))) (q (q (q (q (q (w 0xb1c26483f1113a 0x240c5af864f16ba 0x22d43f0862b1766 0x2874484869711c6) (w 0x28762ff88850da6 0x1b425d9c52f0dc1 0x2060408811143a 0x287647c800b0fbd)) (q (w 0x19fc5bc829f0e4d 0x292e525845c9787 0x2f3e33f8687053e 0x1c4c23580d908f9) (w 0x18ec316859d0f02 0x157c520887497ab 0x45423580d908f6 0x1fd433f868708a2))) (q (q (w 0x1a1c22d88f71192 0x1fd4105820317aa 0x21d25eac8f71192 0x18ec3bc87270442) (w 0x90412480511786 0x23243fa8bd516d2 0x1ea43334bc391ee 0x364080812897ab)) (q (w 0x2f6606c894097af 0x2da45bc863b0ef1 0x2f76083887497b7 0x1a745efc33505d1) (w 0x21d25f0cbdd10ea 0x2b8c4fd4be3866e 0x1a645e2847d1752 0x14346869b0d3a)))) (q (q (q (w 0xe144f44005963e 0x1a3434c847d1246 0x7de3bc81f693d3 0x21d2182c6430609) (w 0x2f3a5d4cafb0642 0x1a3c1c887271706 0x169414f80510d16 0x2c7412082490b42)) (q (w 0xb1c31e82090cfe 0x7fc51289f69707 0x1a644f489111246 0x2e740fb49e98d36) (w 0x2f2446f89e903ef 0x1bd448c800516ce 0x2e0c48f88a70dae 0xc143fa88c911ee))) (q (q (w 0x28441cc49e9858e 0x2ed423e8b910b36 0x1d94318878108d2 0x155c392871506c2) (w 0x1a5c35b8b7f1762 0xc144f489270df2 0x232447b8b83058e 0x88417543618fea)) (q (w 0x1a74388870713d3 0x2c0c13983068e0f 0x1bd449386b717c6 0x14405c82491232) (w 0x50c038870b0e0e 0x5d40bd869d138e 0x364070883b10ea 0x1fd41b080d501be))))) (q (q (q (q (w 0x229c16388f71192 0x241c4478ba917c2 0x91a1b0c0811036 0x71c5e64b03845a) (w 0xc940d8835c973b 0x2e8e34b8ba29793 0x1e021b0c5ff06c1 0x1a4435c86bb178a)) (q (w 0x2ea65d4888e979b 0x1ea5f0c3091429 0xedc2e44425884a 0x2f9e2a5858297cb) (w 0x2ea25f4c1c30e21 0x1a7443a4ba98102 0x2f0c0fb800497d7 0x185c47b88c90fea))) (q (q (w 0x1fd45c1400596ce 0x1de20fbc8f71192 0xe64318847d08d2 0x4bc22e804b0d0e) (w 0x130a30bc3051422 0x160c2c383c30a96 0x18c4343844b08ba 0x185c5c88bb50ef2)) (q (w 0x1c543b48783179a 0xc1438887270e4a 0x185e1998874860b 0xa9c488854b0dd9) (w 0x4ac05183710216 0x2940288ab1133e 0x2c22558c7f711f2 0x21d455883050c2e)))) (q (q (q (w 0x23dc46487f5120e 0x7dc48c88a71036 0x2fac002881b120e 0xb1c483881b124e) (w 0x21d40c182e8800b 0x2fac0028bdd0252 0xa9c37440059036 0x2944cf837105b6)) (q (w 0x1fd44e3870b0e0e 0x1fdc47c88f71192 0x21d407080d917d6 0x7dc5ee8bde83ef) (w 0x2fac0028875058e 0x229c40d8907124e 0x2ec446489d4800b 0x7de34b8b7f11ee))) (q (q (w 0x1adc0fb8be31701 0x2ec439587990e4e 0x23dc3fa869716fe 0xc0c139824883ef) (w 0x2be419b8051060e 0x1adc47b88c910ea 0x5d40a182c701c2 0x7dc06a80df1076)) (q (w 0x244425888de83ef 0x14bc2a080570b02 0x2e4c3708919025a 0x7dc19d8b63170e) (w 0x241c00286970d6e 0x2bbc17440059036 0x87412041f785ce 0x12c50642738402))))))))) (q (q (q (q (q (q (q (q (w 0x185e139870b060b 0x2044478ba90009 0x2e72002c5ff06c2 0x1e645dd40818582) (w 0x5c4aa872b079a 0x1c1e1658bc886c3 0x1b4c31589d306c2 0x212c346869b08fa)) (q (w 0x71c0978b670f82 0x260408b43618102 0x255439b8001002e 0x29d44e949818e22) (w 0x275632b85c4938f 0x1a4c277822b0ef2 0x11f424082e7076e 0xc00b83210216))) (q (q (w 0x1c9c5b389551302 0x2606388874d0ee2 0x41445d85930d29 0x13bc2a3877908ce) (w 0x13422a8a350ace 0x1c543cc8bcd1302 0x1f0442587270e56 0x4bc5118b67108a)) (q (w 0x271c3838081038e 0x216c378885306c2 0x2f044e5823e8103 0x28cc37e86e10aae) (w 0x1adc5bf83271746 0x212c04086d70d2e 0x2061a888590f82 0x70c12d825f1175)))) (q (q (q (w 0xc245e4835f050a 0xbdc03881ff0596 0x364070881f02f6 0xd4404080d501be) (w 0x26da040c7ff0f82 0x3fc42888570a5e 0x27040858b3f0dc2 0x1a5c35b883f066e)) (q (w 0xcdc41f423f9092 0x2c8432c86df06c3 0x211451a856709de 0x1f0442584550d6e) (w 0xf522c9c69716fe 0x42c59f812515c6 0x164c41f83371382 0x1a5c5c38b7f0f82))) (q (q (w 0x14c097459388aa 0x8fc2c981c50e0f 0x9e4137865a847f 0x2e6419b8af3060e) (w 0x207c0ba8143107e 0x35406f80d901c2 0x1adc5bf8b87047e 0x1bdc42d88530d2e)) (q (w 0x212c04088430de6 0x1ffc42c88450f82 0xc9c5054081909e 0x20436888588287) (w 0x8fe0e38be08103 0x9be42d86f110a6 0xc9c36f86771411 0x216413786970d6e))))) (q (q (q (q (w 0x21441b089aa84df 0x215c42d86b71672 0x17c42f2884910aa 0x1bcc37b88530bfa) (w 0x176c42c826f1086 0x2043ff88590da2 0x25aa040c0051082 0x9be47788c10fda)) (q (w 0x25aa13cc0d51299 0x1b121b0cb51175a 0x18142d845938c82 0x22ee2c68b308cef) (w 0x260621d84410cf9 0xe624e3c78308b9 0x284409784810096 0x28264fa87c49397))) (q (q (w 0x282e3438b1d08b9 0x28361be837908f1 0x2ac621d843f0ac1 0x2bce16980b50d0d) (w 0x1b0a598c05708b9 0x2e0627d8b398c7e 0x2e0e41a80f50019 0x164a5cec1870605)) (q (w 0x2ea63588ba38622 0x1b7a281c77d0a05 0x15c1e9477d8cb2 0x6cc083812c9763) (w 0x2f0e5d480809777 0xb3c5e4c1c306bd 0x1fe4466896a97bb 0x199633286de97c3)))) (q (q (q (w 0xc1a5f1c46908f1 0xcdc36f4bed866e 0x2fc6116824297df 0x2fce1ca820b1435) (w 0x21e25facb2d05c1 0xa844b54bf7862e 0x1ab435784fb0362 0x1b14365835f06ae)) (q (w 0xb4433f8bf717ba 0x200c440887b0f92 0xe445ec4bdd90f2 0x1abc2cf847b003a) (w 0x2f740404bd98d5a 0x2025eecbc3110a 0x282a5eecbdd0c82 0x9243c28a0b80a2))) (q (q (w 0x13ec163820916f2 0x220443d84f109d2 0x1a3c3488bd896f3 0x1f2445d8b790d86) (w 0x1a525bcc88110f6 0x217430b8bd988d6 0x165643d87c90b2a 0x16541008a0b1709)) (q (w 0x19743bd87790f0a 0x1a5c163867f0cb2 0x13ec44486f51122 0x21ec27886c109d2) (w 0x2baa2cacb791102 0x2bfc385877b08a2 0x364070888910ba 0x1abc448847b0dea)))))) (q (q (q (q (q (w 0x2b2434486910d5a 0x21ec3e485950d86 0x1bd444445959102 0x273c365889109e2) (w 0x4a22cac6410b2a 0x2df44b54a0b820e 0x91a57fc779169e 0x16545ee4b7985c6)) (q (w 0x2f0c40188850102 0x1ac418886c48b2b 0x1ef4413896a96fb 0x1dec2c6870a97bb) (w 0x2fe634985c897ef 0x167a5fdc10717bd 0xad45544bfd8b16 0x30060c0812a97ff))) (q (q (w 0x255a0bfc17f0605 0x9024abc6b10626 0x1efa601c29f0532 0x2bcc0974c0581ea) (w 0x5fc1ac4c0780a2 0x63c2b2417f864a 0x2c1c42e418f8302 0x301a583c52f0a96)) (q (w 0x21745a7861701b2 0x196454287790ef6 0x14bc58388910d2e 0x13a422588890b06) (w 0x1b0c343867f09e2 0x1f245c08641058e 0x200c442888110f6 0x185c20a877a980f)))) (q (q (q (w 0x36442e82c70d0e 0x1abc35f847b08f2 0x301c34886c10d5a 0x21ec3e485950102) (w 0x2f0c40188851102 0x1bb454e86668d7f 0x19f43438655057e 0x2c1c3d785830896)) (q (w 0x13ec44483fd10ba 0x1ab4357889109e2 0x21ec36289cf0d96 0x1afc44286411102) (w 0x2f0c40185950102 0x1afe27886c68b2b 0x1652360c3111519 0xccc38845958bfe))) (q (q (w 0xf842c04a9d866a 0xcdc49e4b078b06 0x301e19b8b429787 0x19fc22d845112d9) (w 0x1bd45f3496d8d0e 0x302630e869497cf 0x267622d81c51339 0x302e41580f50f39)) (q (w 0x303641080f50fa1 0x303e41c80f50f65 0x186c0a787410f01 0x34430dc3010606) (w 0x1a4c23c47418606 0x191c5a54c118b3e 0x2d9c1c3896a9827 0x14dc36e4c158902))))) (q (q (q (q (w 0x152c24f4c178d42 0x306e10489f09833 0x30761cb87670e31 0x307e10482c713e1) (w 0x3086236846f1281 0x308e02580dd025d 0x173c2ec86090461 0x88c39783b6984b)) (q (w 0x1dea397c5c70b8a 0x30a61db8c278ee2 0xeda615c6b7111d 0x30be3828c2d8ede) (w 0xab615682af0dd1 0x1c340c687390225 0xd62386c2eb05ce 0x30ce1958c31836a))) (q (q (w 0x30d642e86b110e9 0x1b4a61bc3ab0701 0x29da2d6c4890b5a 0x30dc2434c398422) (w 0x19343278b22986f 0xb4458e4c3b9106 0x30fe107887c987b 0x306a620c93714d1)) (q (w 0xb641ba4c1b8586 0x31163488c169887 0xd72623c3490cdd 0x143c3684c49838e) (w 0x115430086849897 0x313e1da85c4989b 0x7da628c0310759 0x116c5804c538d1a)))) (q (q (q (w 0x278e1d289e29603 0x121262ac6b50db9 0x1a4c2e24c578a1e 0x316e07f84a098b3) (w 0x25aa62ec389079d 0x1acc5904c5f8d6a 0x318632e8b290dc6 0x318e1238047027d)) (q (w 0xd725b7c62d16dd 0x1252632c32f0582 0x1acc62f4c6788ce 0x1c9438f807a98bf) (w 0x314662885ae8e3f 0x1582634c0ef10f9 0x25ac32d8b010842 0x72433086590d6a))) (q (q (w 0xd7437189ab036a 0x127c0d2811a98d7 0x11542b34c6d894a 0x31c618b835698df) (w 0x167a4d1c1a91345 0x3cc2434c73870a 0x31de34786c298eb 0x2b7263cc0d50909)) (q (w 0x19745284add8bba 0xf52528c5dd0d3e 0x116463dc5e7076a 0x179c4dd4c7d80aa) (w 0xb41294c7f88aa 0x19644b54c818046 0x1ab43624c838cc2 0xb0445b896b190b))))))) (q (q (q (q (q (q (w 0x32163178c84990f 0x167a644cc770b3d 0x14c44b54c8b8d1e 0x69408e4c8d8a72) (w 0xb3c0e4835e991f 0xca40e4896a9923 0x324e1ab835f1866 0x139464ac6af0d8d)) (q (w 0x326620a896a992f 0x1c125bccb790259 0x4ac64dc0d901c2 0x25a607c8968993b) (w 0x1a9c08583b51521 0x32862788564993f 0x16ca651c6a715a9 0x8744a34ca583fe))) (q (q (w 0x1e542a249478442 0x22de31f88b6994f 0x22da654c1a906e5 0x22de36386cb0d5e) (w 0x22dc27284f5190d 0x2fe424a48b78656 0x2c4056856697f3 0x322e64586c49957)) (q (w 0x17f42d983a710fd 0x311c3734cad8bb6 0x1a1a623c4d9159a 0x2fd2657c0af0162) (w 0xc6c41182ef0422 0x5cc21a807e97eb 0x74c051443582ea 0x32ce2f8888a9963)))) (q (q (q (w 0x32b61088cad10f9 0x32cc65685ff1081 0x32c60ef8cb0995b 0x1c42659c74d0e21) (w 0x15a42b280b70322 0x65c09e4cb5852e 0x8641284cb78282 0x32e61a486e884a3)) (q (w 0x1d941cb4cbb8cda 0x14c45604cbd8e02 0x139c2998560997f 0x32562768c949983) (w 0x2fda661c65d0b8d 0x11542b04bf78b16 0x139c2998564998b 0x3326349859e998f))) (q (q (w 0x18cc3624ccb88fa 0x29ac3614ccd8d5a 0x334602084a8999f 0x334e20587b50706) (w 0xd3a66ac30f0605 0x175a04fc09f0142 0x1b822ebc609077a 0x1b7266bc697065a)) (q (w 0x1a8429b85c50d1e 0x20bc5a94cd9876a 0x336e27f8a3e96a7 0xf762e883dd0bb1) (w 0x11fa034c06904ad 0xbb266ec37d06f2 0x111c37342ed866e 0x1a7c56e4cdf8892))))) (q (q (q (q (w 0x1c9c29d86e095bb 0x275a670c6a3169e 0xe042414ce38c72 0x339e19b8b3e99cb) (w 0x227a674c2cb1139 0x103c2944ceb8596 0x33be10787a299db 0xeba678c641139d)) (q (w 0x33ce2438485085a 0x1ba437381a70aa5 0x33b62028cec99eb 0xdd41b683491961) (w 0x195c131862299ef 0x20dc07a87a699f3 0x33f607f8a9099f7 0x125267fc6ab0db9))) (q (q (w 0x340629b89ab0d22 0x340e1c4838f1281 0x296e2f0858914b5 0x15a2682c4570acd) (w 0x2c92683c4570392 0x37c5104b258bc2 0x342601785b29443 0x3362685c6250ca5)) (q (w 0x32c266cc5e70cba 0x34361b6836f05ae 0x17e16c805f04ad 0x16ca1dfc045077d) (w 0x1b0a4a6c693129a 0x19343674d0f8c72 0x344e30385d49a23 0x16be1d1860b0b5d)))) (q (q (q (w 0x345631e82bb0cfd 0x30a629b85331851 0x1a268bc2b50d0d 0x316424c406985b2) (w 0x2d4059868298b3 0x179c1da8c588d07 0x346e08e813e9a33 0x1b2a68ec09500ca)) (q (w 0x8946514d1f8c56 0x11542f383ce9a43 0x348e1d184868bcf 0x902036c0c500d9) (w 0xedc4ea40c585a2 0x11ac38987750f02 0x2c3d149d588d2 0x7243884d2591fa))) (q (q (w 0x349e1ab835f0646 0x2c8a1e0c0450781 0x2bdc4bc4b239106 0x54e075815292f3) (w 0x2b8a57bc0f91809 0x1ad45cc4ae3807a 0xbb635182ec9733 0x2fd22f0c5e11455)) (q (w 0xc4c53d4a2b8622 0x1611b800494f7 0x2f825eec82d17b9 0xe45cb4be191f6) (w 0x2fd61be8c20972f 0x30a2602c3791979 0x1a9462c4c21887e 0x2c8621f8b209853)))))) (q (q (q (q (q (w 0x2ed2458c7631161 0x10fc5634bb58d76 0x314e1be8c52958f 0x32324a3c03b128d) (w 0x10ec5804c59887e 0x320e2208c829603 0x3402623c40f188d 0x10fc5974c8d8d42)) (q (w 0x32f61bc8d02965f 0x32d2300c601131d 0x11b465f498f96ee 0x4562208114996b) (w 0x25b217dc43f05f5 0x10fc5e0496d8b7e 0x2f3e2df8bce9783 0x22da60accdd1829))) (q (q (w 0x2e2c57f48b786a6 0x2e565d68b9495ff 0x31aa643c2d5190d 0x10fc4314c6b8a6e) (w 0x32fe2788a8c90c7 0x337602180450ba5 0x2e5a58bc0d9162d 0xdec6104b9786fa)) (q (w 0x34060298a709843 0xbea300c2090c01 0xec5e742fb975a 0x2bfe3518afe979f) (w 0x2dc2431cb8910c5 0x17ec5164b718432 0x2ade55b81cc945b 0x45a681c32d10e1)))) (q (q (q (w 0x2a82694c72b0e72 0xdd41b782a50186 0x1440964aa1807e 0x1b72696c1c51a57) (w 0x332a697c6e10542 0x34ce2fb8d318716 0xb8269ac3ab0911 0xe2c3004c0d981a)) (q (w 0x1dde3bb82889a6f 0xd8c1a5815702e5 0x21dc67b86e91a73 0x2ac20d871e9a77) (w 0x2dfc5c3828f0d0e 0x31dc6094d3d8d2e 0x1bcc43a84f11a7f 0x219c3e28d3d10ee))) (q (q (w 0xb1c2fa863d10ba 0x2e6417c86e09a83 0x2e1c3438b010a66 0x1adc5b482f996fe) (w 0x21d437988771462 0x1f144308d410622 0xb1c2fa863d10ba 0x1adc34b82f89a83)) (q (w 0x194430986251a76 0x1b3c36884330a26 0x1f14430831110ea 0x217416f87c710d2) (w 0xb1c2fa863d0052 0x21c4107883f1a82 0x7fc3e8800f042a 0x277217cc159181a))))) (q (q (q (q (w 0x34ee374836f03a6 0xd8c69c8ac302f5 0x34f443b8cf71a76 0x219c3e28d4105f2) (w 0xb7c0ff87c710d2 0x18f4014800f10ba 0xb1c10a88710bea 0x30343e8820f107e)) (q (w 0xb6c1b542f982b2 0x55c04e8095033e 0x7840bd81730a1a 0xa410782f910de) (w 0x56460682df0fa2 0xd8e28f86d085f3 0x119c29b86a10929 0x34e63478b4a9587))) (q (q (w 0x13842928d3f10e9 0x122441f863d0bea 0x854018820f10e2 0x21ac07c8c0d0fa2) (w 0x165217cc15905f2 0x19cc2b04d3b86ce 0x34f635a85330dba 0x2fca587c0d9161d)) (q (w 0x14845a34bf381c2 0xcdc4614d3f8a1e 0x29c602a8a709187 0x350636784330da1) (w 0x350e1d280f7090d 0x215a6a2c6390b49 0x24726a3c8550bba 0x351e6a385f50bd2)))) (q (q (q (w 0x26aa59ecb3d10dd 0xeec5384d498d56 0x271e4ed89c69a97 0xb9a6a6c78508b9) (w 0x119c49c4d4f8d16 0x35460c0896a9273 0x19f26a9c0d5199d 0x1bcc66f4d5588aa)) (q (w 0x356637986ec9aaf 0xbaa6adc0f50f35 0x3ec3cd4d5d8206 0x35860f085829abf) (w 0x30da6b1c31f0ddd 0xb244b54d6581e6 0x35a606582ea9acf 0x12a2557c1e7155d))) (q (q (w 0xe2c2d24d6b81fe 0x35be34e88689adb 0xba2331c6630ef1 0x35c622284471ad6) (w 0x17226b9c4af093d 0x83c3cd4d758922 0x357c6bcca771aef 0x35ee0ff8a769abf)) (q (w 0x1c526bec22505c9 0x8945ab4d7f8392 0x128407f82e50432 0x111422384490966) (w 0x360e19084369b03 0x358e22384491ac5 0x361627c831b1519 0x361e6b88a5f11d1)))))))) (q (q (q (q (q (q (q (w 0x11e26c4c0eb05c1 0x34845ab4d8b8716 0x28422488690462 0xb82050c237088a) (w 0x1c6c02d4b5781de 0x363e3488b6a9b1b 0xb9c47a82190bb1 0x1a742228449127a)) (q (w 0x36044744d919ac6 0x5840dc8a3f101e 0xffc270851f16a6 0x35c26c0c4070812) (w 0x8dc2ca4d938d3a 0x35426cac1a90b2b 0x2b1c66b8ba50d6a 0x2d422786610cb2))) (q (q (w 0x1f6c21c86870cfe 0x29d416885ff115e 0x23a46ca84bd11a6 0x11cc6c0857f1b26) (w 0x6a44f28443088e 0x234e19682d106ba 0x12ac40780a111d1 0x239428b857f0972)) (q (w 0x111c1ae81a911a6 0x28619682d10886 0x23a22bfc1c117a1 0x1f6c21c8c6b1ae2) (w 0x1a7416885ff115e 0x23f405088ed065a 0x2eda050c8f91b22 0x284434443982c2)))) (q (q (q (w 0x1f6e0dd85648143 0x902457c1db06d5 0x5842b248d3858e 0x138453a49e582ce) (w 0xdbc178880e976f 0x1a7419b809f1b0e 0x28444d88690dee 0x203a04fc6d711f2)) (q (w 0x27c19b81e71b0e 0x1bdc66f88fd1106 0x28444d88690d3a 0x356447e409f91f2) (w 0x111c224831f066e 0x2d0c6ab88fc99bf 0x1a7466f8d7111d2 0x226c434809f11da))) (q (q (w 0x1a1204fc8f90142 0x27c59140a1858e 0x27e203840907fe 0x27a6a8c94705d5) (w 0xd5a04fc8831752 0xb446384d57858e 0x35c631c87a49ab3 0x102420383ff1645)) (q (w 0x101e28086ca87ff 0x18fc36544098c7e 0x36061da84948a03 0x1aac47e8d631251) (w 0x1ac44c845938b26 0x1b1c2678c869ac7 0x3646181835702fe 0x164a04fc09f1099))))) (q (q (q (q (w 0x19043614593862e 0x112430385ce909b 0x35926c9c09f088a 0x364c47a4d65895e) (w 0x220c35583371652 0x190456448f590d2 0x35de6bb809e9b27 0x20bc6bb8d5b05c1)) (q (w 0x357c36188e509fe 0x27c17786390d56 0x23d447885931136 0x23d606a82e091e3) (w 0x13c447686f51ac1 0x226c221844709c2 0x213447888fd0b26 0xffc3588957105e))) (q (q (w 0xc7c6b78d8687ff 0x21a422384490dda 0x2aba221c8f111fa 0x1bd4221880f0972) (w 0x23c447e85931136 0x35e2221c3ff11ca 0x164c44d809f01f2 0x220a1ffc3ff11ca)) (q (w 0x110c476882f14f6 0x83c5ab43ff87fe 0x27c17a879b0887 0xba46b588e8813f) (w 0x337c04f880f14be 0xffc47c8445088e 0x1c4c3ba409f90d2 0x27e04f888287ff)))) (q (q (q (w 0xd7a222c45b0e85 0x11260e4844785aa 0x188a2c9c0b10d09 0x71c50a47438cb2) (w 0x203e19083568f37 0x220c165830910d2 0x27e6b7809f1136 0x1494287852116a5)) (q (w 0x148c2888a1c905f 0x159a426c9071076 0x2082434c565082e 0x220e43a886b0a4a) (w 0x2d2a44dc3a70701 0x1682472c63d0bea 0x1a2c47248e98bea 0x23b6256892e91cb))) (q (q (w 0x1212478c2b504ad 0x55a241c483005e 0x23e60b9817b09b6 0x2682051c09f0145) (w 0x27c4a848fd813e 0x261604f898492a3 0x2a4cfc09f133d 0x27c658400b813e)) (q (w 0x2abe04f8d0c9343 0x2a5a658c09f19ed 0x27c5504a97813e 0x15a42658546813f) (w 0x337e3cf85469543 0x243a67bc6a510d9 0x33da686c8730d52 0x2c3267bcd0d0d4e)))))) (q (q (q (q (q (w 0x6340964d0d8a42 0x357e2898b5c9ab7 0x358648d851f1079 0x35be480851f1061) (w 0x12926bbc6250821 0x122a6bcc041008a 0x1bcc4b34d87874a 0x365e00587b29b2b)) (q (w 0xeac1d484110701 0x366e005800c9b33 0x34926cec00b0f69 0x7c26cfc5210a1e) (w 0x193c6ce40bd817a 0xe8c4de89ef0c9a 0x11cc417884c83e3 0x36862908d9a909b))) (q (q (w 0x2d1a6d1c64d0b69 0x35526d2c5130a4e 0x19a42ec4d558bfa 0x36a62fe83ce9b4f) (w 0x36ae40e86a31001 0x36b634f86a310e5 0xb446264a7d94fa 0x36c603380a29b5f)) (q (w 0x36ce33380070f5d 0xd5a6dac00b0f4d 0x28a6dbc3290582 0x4ec0a0811900ca) (w 0x1ac44d83e880cb 0x46630384b5077a 0x28a44dc02719e5 0x1bba6dcc1e303aa)))) (q (q (q (w 0x2b8c1ea4dbb8a9e 0x36fe27085649b7b 0x1d026e0c00b0fa9 0x3a43df4741973a) (w 0x1be012806e81d3 0x2e7604a8199026e 0x1592380c7010e61 0x1bf43674731836a)) (q (w 0x2b1450b4dc38c9a 0x3b40744a178716 0x20cc5a6882281d3 0xee420a8c2681db) (w 0x2a942b086b30d6a 0x2b1629b89ab191a 0xe401e8a910fc9 0xdec64688b8984f))) (q (q (w 0x2c9e21e8b26991b 0x305a6e2c53718cd 0x1de26e3c6b31812 0x37262b2886909c6) (w 0x372e0d681bd0e21 0x1f7a682c1bf1a09 0x1ac435f4dcd842a 0xfc61f8888e9b9f)) (q (w 0x67e47c819f02e5 0x31ae16885ff18d5 0x1b426d8c03f1b61 0xf424d4dd18dfa) (w 0xc545264dd38072 0x37562938d24949b 0x72a6ebc0ad156d 0x14dc24a4dd98e8a))))) (q (q (q (q (w 0x376e1bd837d1172 0xd626eec0b51571 0x83c3da4ddf8ab6 0x378e10787be9bc3) (w 0xd5c05982b9156d 0x83c0064de586b2 0x11bc06584989bcf 0xace29982b29bd3)) (q (w 0x159a6f5c4e11ba1 0xc5451c4ded816e 0x32fe18b8cbe9bdf 0x7c26e3cdc71b91) (w 0x2b0455241f18c0a 0x63424b4ac188ce 0x34362878d0c9b93 0x4f25d9c6b71765))) (q (q (w 0x363c24b4df1807e 0x171c3478b6a9b1f 0x37d62798a349be7 0x121a4c7c70b131d) (w 0x21726fbccf30062 0x21726fcc32d064e 0x3126fdc4a91766 0x24f46fd40c5844a)) (q (w 0x2ecc4204dfb9bf2 0xf046fc8dfb0952 0x230c43c4dfb8786 0x37f642f8843044a) (w 0x8543e84dfb9bf6 0x380610a87a09bff 0x149c2898dc316d9 0x37ec25f4dc39ba2)))) (q (q (q (w 0x21226fdc1330786 0x2142701c865139a 0x380c25a886d139a 0x225c25a889e9c07) (w 0x335a6fdcdfb1c06 0x12a4446852f0d6e 0x243c43984b50782 0x4ce0998dfb114a)) (q (w 0xb9c6e285c30dc5 0x14dc41f884f065a 0x4cc6fc89d89bf7 0x1a5436c85c69c07) (w 0x37f67018dfc9c0b 0x2294439832d18d5 0x1fc446288f310ae 0x11ea099c1331bfa))) (q (q (w 0x1c1423582e90196 0x2b8c62e4dfd941a 0x381e1ca85a29c07 0x8842708dfd0e4d) (w 0xb9c139800f1ba2 0x21f444781b50392 0xc5c1ae885d1102 0x282430182c30612)) (q (w 0x382e57d887e9c13 0x2212704cd571c12 0x38267048e0d95f6 0x12d43028a010f69) (w 0x222a704c2dd1c12 0x383e57d887f1a6e 0x1adc254852f19ad 0x38463e8887d0706))))))) (q (q (q (q (q (q (w 0xf72709c4b51c1d 0x1adc10c86df0caa 0x21b425f888705ce 0x4cc7048e0d1c26) (w 0x13bc3bc43dd9bf2 0x1acc35a8ac50ede 0x37144d5843d0772 0x31aa562c48d191a)) (q (w 0x2b1447188b50fc2 0x251a704c5b70786 0x384e17382e9021a 0x123425f8e090265) (w 0x7246e34e0987ba 0x37141dc8b270ede 0x2184433886b08ce 0xcb4198832f0f8a))) (q (q (w 0x14dc25f83c31c12 0x4cc2db83dd091a 0xa7c3a6822a865f 0x16346a7877b0dbe) (w 0x1084271868f0b16 0xe2c2d28a170b46 0x20fc51e884087bb 0x228a197c32f1b8f)) (q (w 0x18745994e099a6e 0x251c6708bd91bfa 0x17641d98a710e2a 0x1b7c10c821d0caa) (w 0x230c5038b87001e 0x21e43db86b7066e 0x226425a88970c06 0x227442f87cd1126)))) (q (q (q (w 0x1ad45d087789c2b 0x385e29b89ab0d66 0x21e26f6c0b31bd9 0x1dbc70b8e19866e) (w 0x227c1e18dc50772 0x210c44e8e15097e 0xcbc44c889310be 0x1b3a099c1330b6e)) (q (w 0x2bec444432f8b52 0x385642988a1065a 0x2ada70bc4e10da1 0x2cdc2ea4e1b816a) (w 0x387619682e6966f 0x2a9470fc4210b49 0x356448c4e218722 0x385670a886e9c47))) (q (q (w 0x408941338266 0x1c9c3888dfd0e6e 0x320a683cd07031e 0xee26fec6ab1702) (w 0x2bec42e43ff87fe 0x384410a8e0e9c4b 0x389e17082e901fe 0x38926e6cdcd05c1)) (q (w 0x12fc70680eb1c4e 0x27664ec8ac49c4f 0x2764714cafb110d 0x276671384b50786) (w 0x3832713c6ab19ad 0x27666fc813313b2 0xb843db82151c11 0x227c5a188789c13))))) (q (q (q (q (w 0x3ac7048897096a 0x38264ec889d0266 0x37762b28ddd0ac1 0x276442f8e191c11) (w 0x21446fd8ac493b3 0xcb442783c3096a 0x262c1ee4e09907e 0x370c42a85f70716)) (q (w 0x4cc07582e103fe 0x20fc19688451096 0x210c7048849109e 0x32fc42c413393b2) (w 0x2764421884f0266 0xac1d741339c2a 0x276637e896687bb 0x2d3442e4dc38266))) (q (q (w 0x38262578b4d90da 0x12bc706cd591221 0x23dc6354e2b865a 0xcb46468dd31a92) (w 0x12bc7048e2b0a6e 0x216429b8e269c13 0x3824713c83f10a2 0x382609984af1b86)) (q (w 0x370c4538e191a91 0x12bc704885f113e 0x370c71141338266 0x21bc42988a1065a) (w 0x293441041338266 0xcb457d88229b87 0xb92711cdc31c13 0x388a715c0390076)))) (q (q (q (w 0x388e6e1832d0afe 0x388a716ca930dbd 0x6d46bf4e238266 0x38be18a83589aff) (w 0x207c0e0883f065a 0x225a711c1331c46 0x320a718c89d1bea 0xb1c62686870c86)) (q (w 0x14cc719c7cd1126 0x157444b8603198a 0x38c40df81af198a 0x227441284f3112e) (w 0x6fc0d78e129c63 0x2a942b2847b003a 0x12d444f853708ce 0x217c44988991c62))) (q (q (w 0x384e44e882509e6 0x227441284f31989 0x22746fa88249c6b 0x6fc2ae8e329beb) (w 0x180c71a85331bea 0x217c709833f104a 0x2e6433186dc8abb 0x56c62f8b4f164e)) (q (w 0x158423d8415037e 0x119c5528dc50aca 0x225c25a889f0a6e 0x384c19f833d0aba) (w 0x217c3e688931132 0x210c44e882509e6 0xd5a2aec1331c46 0xd72331c2c3062a)))))) (q (q (q (q (q (w 0x20d26e2c2cf037a 0x21bc19681330cc6 0x15762ae88a110a6 0xb9c14f84f718bd) (w 0x26ac3718cc5021e 0x386429b8d0514ba 0x217c412889f112e 0x388c44c88930f9a)) (q (w 0x157425784bb0266 0x36862878da08abb 0x20d4450832d0cc5 0x4cc2ae886f10a6) (w 0x37e4712883e8267 0x37d614f82e68abb 0x1eca709cdeb1989 0x341c1744e23842a))) (q (q (w 0x8f46de4d079c56 0x156c2ac835d059e 0x3874110821d1a0e 0x180c709843f0a76) (w 0x47c70589cd065a 0x2232167c48d065a 0xcb41678ad115f6 0xcb470742cf939a)) (q (w 0x223407f89949a0f 0xcb466b86b705d2 0x223454589c09b7b 0x25142534e0b939a) (w 0x36f42978e0b1c1f 0xcb409982cf1a0e 0x335a167c55d139a 0xcb45428d079856)))) (q (q (q (w 0x382e1b2805a9b7b 0x14bc709ca8b05d1 0x4cc1678dbd1c3b 0x1b82167c55d065a) (w 0x2a2635b89c11512 0xb3c1968133110a 0x82c70342cf8aba 0x12841d985c89b7b)) (q (w 0x35fc3c04e0781fe 0x15842b28479082a 0xb9c6e8829f09c2 0x1b8c34886b30d6a) (w 0x21026bfc32d0dc2 0x389619686e10d6e 0x3892719c2c906b9 0xb3c19681331c3a))) (q (q (w 0x11046bf42cf8aba 0x35fe1968e2b0dc6 0x32346bf85371c51 0x11046354d7f865a) (w 0x35fc2ae4e1d8dc6 0x31ac47f4d7f859e 0x35fc3f088b511c6 0x31ae167855d065a)) (q (w 0x32345428e1d1221 0x38326bfc32d1c56 0x35fe1968d7f0a6e 0x31ae167855d18d6) (w 0x389c5628deb1581 0x213c42885371bf6 0x157419682cf18d6 0x13840c78ddc859f))))) (q (q (q (q (w 0xb9c17482211ba2 0x1f3444c8a85114e 0x14dc709889e9583 0x217c08f8ac10a5e) (w 0x2b161128ada9583 0x217c0998e191581 0x3262560c2cf1086 0x6fc0d784790442)) (q (w 0x1a4435986b505ce 0x13cc37085650ac2 0x35f46a78e0695b7 0x38c2635c2250bda) (w 0x227c63588a51c1e 0x226456d852f0a6e 0x56442f87cd1126 0x2b6e42f8e19113a))) (q (q (w 0x172c4a983b318b5 0x2b0262dc2250bda 0x4cc167884315b6 0x119c2358112859f) (w 0x19845d08c5e9583 0x320a56dc6e30dc2 0x31ae37186e10d6a 0x32666418c5f0dbd)) (q (w 0x2a326e8c65d1be5 0x335a6eec48509c2 0x1aac1968a8d1bbe 0x370e4d68dc29bbf) (w 0x26b47098bb31045 0x4cc6e1832d0cc6 0x7047174bb3859e 0xcb44d6881f1b87)))) (q (q (q (w 0xb3c0998bb3107e 0x3cc18b8ddc9767 0xfc26f5c8751bbb 0x26521f8c32d1ab2) (w 0xfc46f54df3928a 0xfc65d982cf0266 0x2ecc1f88ddd10b1 0x2d341f8c2cf0266)) (q (w 0x26b42bf80ec9767 0xcb41f882cf0266 0xa7c580457f9766 0xb9c49a86e30ace) (w 0xcb466b86b30d6a 0x207c0e08cd78a6e 0x21143e08851135a 0xb3c0998bb30afe))) (q (q (w 0x37e46a4457f87e2 0x389c6bf887510da 0x21e21f8c3f10afe 0x4cc70c885f1512) (w 0x15822bfc3f110be 0xb9c27082211602 0x121408786b30d6a 0x1f344498a5d1356)) (q (w 0x227c0798e190a6e 0x217c16781330afe 0x3312099c3f11086 0xe142d242cf8a6e) (w 0x17bc1da8bf887e3 0x4ce0998e148aff 0x30345d9c20f0fa1 0xd6e165835a97f3)))))))))) (q (q (q (w 0x2fe40e0885d0616 0x217c0998df905e6 0x110421f86e2981b 0xa7c00e8e2c9aff) (w 0x1ce4399872b01ca 0x35fc06581130e6a 0x1ce414f872a81cb 0x11ec3488ac10dbe)) (q (w 0x3842072cd7f01ca 0x3ac17982e1041e 0xb840778e108e67 0x3ac6f082e09bbb) (w 0x83c1704deb85e6 0x110e22187b69bf7 0xbcc3df8de316ad 0xd7405b85689c0f))) (w 0x72456d4e0d8392 0x38ac29b8cd7126a 0x56dc32d1afe 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522243524337041449),(3,14942159955973048942596),(5,128657491853445),(6,15033466976),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,70124818809616195195641989),(50,4381532844222661455497714086346886),(52,70125113998062017867710609),(54,941344691298836612),(55,900812295524974729),(64,8117522247922920652924),(68,436884902009708569),(72,14942214005766452543494),(79,9445602261633181343881),(80,60480119504937),(81,95668115996806),(92,436871705521168396),(94,8265006124671624741005),(98,3837386673831025123364),(105,168797668211071234014984479319514989953044),(114,11601985115518957172025474030616199373282659663878),(116,86321931657300),(118,7895909094915056345116),(136,10256632915856673923090),(137,10256777031044749778962),(138,18444864046566870888793636277804122116),(139,10256777044239291965458),(140,69823915659915025959821446),(141,10604445847),(142,14362591383),(153,76775054551657472173531254),(161,8523358267),(169,10537312280),(191,549474892694118431),(199,53332488216599),(206,14362566807),(207,860275500295291020),(248,626467483794057837124506517590),(251,2393517471826589296975702453780484),(269,468429889805295654),(277,10847144907794660253730),(278,10847144912193109418018),(280,11678318759),(281,2147688455),(282,15436464295),(287,53330676506649),(296,8560081976655388672039),(306,973052910733325468065098907668),(309,4353900032386247475235),(311,564532698138107373520033136656),(313,468404601037856803),(316,108311895253074),(342,140754602549415),(345,572010485097603104),(350,46734680629268),(359,572010485164728393),(374,571989591960371222),(379,864783498438967444),(380,106115221397558),(381,307041169819196846699693965332),(386,468400752277266437),(407,1153060608466002085),(416,1582186424452580546205703156662278),(417,2555776748051376657561661292544006),(418,57177356419080),(419,283744370790965268),(429,35738289143840),(432,17614096571487847502423012084151386128),(433,140754468741277),(434,468400752277372933),(443,1081411),(448,13221544068),(449,1630340),(459,11953868503918762827780),(460,11953940561512800755716),(461,11953940565911115702276),(463,1062976521022054601),(470,954875284611965060),(471,1026932878649892996),(472,1026937276964839556),(475,179226167279687),(476,179227241021511),(477,179227241136199),(479,14362935495),(480,15436677319),(494,1026932878649893005),(504,887268507200036900),(510,14942340130748496445506),(511,252561531298705554139634515972),(512,13758414980),(515,563009332217085981),(516,68724644610077),(517,14697939076),(518,15771680900),(520,128657491853447),(530,9887945731261939687428),(538,5903665253400882315396),(539,436884902144073757),(540,382851052397142045),(545,864792294867542080),(546,53332488200209),(547,35738154696721),(548,53330676514833),(558,12396644407632368042000),(561,114912656949392),(562,123160135082128),(568,14647120165776485146642),(570,3837377677628765667349),(577,120960776315013),(595,8523395679932774949014),(640,68725651382332),(641,2150173130585465956269840052797468),(642,743134073912107033),(673,12913153249393756520478),(674,12913288357932669026334),(675,12913288357382577635358),(681,1008928926708973726),(682,1144037465621479582),(686,92367500091446),(703,35667112131296943449382950),(713,495453136836763657),(714,990908476992716841),(716,35737349365785),(717,3837233542096906035205),(726,9335083946572275556500),(727,1062975420436652201),(735,6979969072),(747,8781690628810659405990),(752,486445391383535689),(755,463924092832628804),(768,55530236706857),(779,8052374124127189899089050991738886),(781,1360493835177742709519972781489244337841864722),(813,172881389083390622154782520503118493630470),(817,35738288988189),(818,4686022498755132506159),(819,13503584176538450182190),(823,131407344877742),(824,139654017663150),(827,1062976521022021796),(833,60480387555345),(863,563017030140862524),(864,69827377725499),(881,69826371108926),(882,531476438915391510),(896,10219793473103403728900),(897,14905536726140376105006),(898,14499438098204019703812),(899,328780366661976081),(900,1825580282690812405835944039596036),(901,14647012050793696116740),(902,19607857388478132486783196225186349060),(903,14794766178158820032578),(904,14610172612439680614406),(905,15089733908562725355524),(906,15089787958356128956422),(909,3252489),(910,3350793),(911,1582216129874555527191914881269764),(912,3219725),(914,14351918195407746891782),(915,14462598659850004201478),(916,14757800630218742456338),(917,14794640053176776130566),(918,14499618279578013556770),(919,1315893708236805254329856215789287278739849222),(920,436900847075991583),(921,64985998510932496172965953),(923,3252503),(925,3219739),(926,2150187987981889525463080228667396),(928,166075907614470545595699802427886271692823),(929,4686022493257574662186),(932,3350817),(934,3252519),(936,3350823),(937,3219755),(940,3219773),(942,3350845),(943,1744450650320982405170890815881220),(944,1157564200911495232),(945,1081351),(947,3219781),(948,3252549),(949,3318085),(952,3252551),(953,3285319),(955,147019596748406151595960239036282521747460),(956,14499618272979467206722),(957,14610298737421724516418),(958,572024230805069886),(959,3187039),(960,15053020595190753755202),(965,3187055),(966,3318111),(969,1081423),(973,53330676514841),(974,13422854216),(976,11275370536),(977,17046732926),(978,563017030879158357),(979,15301902436),(982,10470064156),(985,15436120166),(986,14362378326),(987,12885983296),(991,14228160596),(997,95668115996730),(1000,1081398),(1002,10201628696),(1005,436900847075696665),(1007,16912515196),(1009,423386199433338905),(1013,990909025943076996),(1028,64382089016960940734840968),(1031,292766965087789104),(1044,119688268314298360822988829),(1047,1139539363417989148),(1059,549504032503906339),(1062,1053963823134769180),(1073,1416263397510015110796392331549878649561858052),(1076,53332622811168),(1086,1081402),(1089,995363693007388700),(1098,130306423758996),(1101,68916741670850390498902153),(1110,990909029768396941),(1111,7121298997547969519769),(1112,39896249300876425257156612),(1113,12949965645805820968966),(1115,20771155021009460529056559064525438982),(1117,486445941138989091),(1119,1148547113166889158),(1121,69822948237350),(1123,97318457376927),(1125,57181383295024),(1127,8560320691077555454084),(1129,57177356419108),(1138,7986782249),(1140,486444291670220836),(1142,1031445275377049801),(1144,8560118005452407636017),(1146,12349374485),(1148,720662812335177868),(1150,77078355922229800811495558),(1172,4362584124),(1173,15301681206),(1174,15436906601),(1175,1031445275444158665),(1176,436899197472735261),(1177,53331481591837),(1178,47833118335007),(1179,468430992672481327),(1180,4353823461296977666073),(1181,391858252256043033),(1182,56629010030633),(1183,8389099579),(1184,2150158270771006118228631549427716),(1185,12886466705),(1186,83021047250999),(1187,1582191373794258791636246970105860),(1188,125236872338649382153830038803065212108806),(1189,436884902144081945),(1190,8560320664682497744916),(1191,4612235493320216248379),(1192,1013416030708703366),(1193,56628540129302),(1194,193140408490553001469529890820),(1195,68725181472797),(1196,35667370430758769427669033),(1197,139104060350621),(1198,1004372544080232558),(1199,292766963879616537),(1200,572010485164728352),(1201,1071983720276500646),(1202,436900846606229533),(1203,140754468642973),(1204,123709555384477),(1205,2150158270771006118235229424582662),(1206,2190757759855970693670736626958342),(1207,4686022498754260066359),(1208,1031434826929193113),(1209,101715093749800),(1210,7859218300090709098632),(1211,990910679573102745),(1212,1157564200911634496),(1213,954858789118541908),(1214,27204003916433218269806615),(1215,436895897662758932),(1216,7248609359),(1217,16911933469),(1218,77378373727303969975492752),(1219,68726456713264),(1220,8560262138230790471812),(1221,56631627382820),(1222,1044961021927170212),(1223,16118755594002768487900849653464219652),(1224,68727664844860),(1225,69827377799228),(1226,1040450275608436886),(1227,140754468577477),(1228,140754467790941),(1229,35737349390365),(1230,563003285439717393),(1231,1148524020670529670),(1232,869290396399935622),(1233,860276043876368432),(1234,737830399441419373901104037900),(1235,68726255484988),(1236,58337459905374246998802568),(1237,572024229395619902),(1238,1139529467276009625),(1239,9371810715761507786807),(1240,1153061707440644286),(1241,1148557008301646014),(1242,138546787131453),(1243,1040453574143320214),(1244,140204713017537),(1245,572016533284118608),(1246,1062977070777934025),(1247,117111142907997),(1248,69822948237334),(1249,725165861937872960),(1250,571991241563529258),(1251,2150173129678439523142843855552528),(1252,499958389490360388),(1253,6571748327399428433339004699746324),(1254,572013781887410217),(1255,69827377856572),(1256,486445940870610961),(1257,486445940870750225),(1258,88307583830248264278247411497346149429631434497245188),(1259,59380540940324),(1260,9372085523309775028381),(1261,14352044320389790793794),(1262,1076457628526428294),(1263,140754468741333),(1264,8560248627436069265541),(1265,972894630990520453),(1266,436900844995321877),(1267,1044961021926908037),(1268,531454995753934870),(1269,1040457422299799716),(1270,1004400035360940166),(1271,1139531116543770772),(1272,3800484172986323378212),(1273,4612172464368527048740),(1274,7919296519),(1275,1040457422434017446),(1276,1139531659386617904),(1277,436889300727308313),(1278,554002134774620196),(1279,37782916828106975730958372),(1280,1044961021121560709),(1281,328785314464317460),(1282,14631002263),(1283,531457195314110505),(1284,966663),(1285,247715573772001300),(1286,6174711875),(1287,1062976521021759652),(1288,328785314934104084),(1289,3579051196402905620505),(1290,4362567712),(1291,3837377681477190885412),(1292,454911396825079828),(1293,3837377677627759034388),(1294,1135035763589218428),(1295,6913040420),(1296,3726679198787327729689),(1297,436884899660742676),(1298,752158315597078564),(1299,486444290798067748),(1300,3579096243393221804052),(1301,1031430428882346045),(1302,454903697760395272),(1303,292768064666312729),(1304,2080887),(1305,571992890763616281),(1306,53332488560672),(1307,463906499706937385),(1308,35738154770464),(1309,35738087776304),(1310,4362559543),(1311,50583374045204),(1312,106179065807096378569038454545980328034308),(1313,436884902009765917),(1314,91817140273207),(1315,531460494117494822),(1316,35738154672153),(1317,1947311891813782304172406491709446),(1318,53330676359197),(1319,14967062683),(1320,69825901404230),(1321,6510092317),(1322,3579060193705750372372),(1323,292766415063326745),(1324,436899746758762521),(1325,4353895527688249614374),(1326,47832917008406),(1327,47832917008409),(1328,752176461297090601),(1329,118210788769887),(1330,125905088127045),(1331,468427692459982856),(1332,1582191373794443236556237485244420),(1333,67626139820052),(1334,574474001664461016664517189785),(1335,68726255263803),(1336,3837359656632314044433),(1337,990910129817329812),(1338,16980344941),(1339,106114214822036),(1340,563017030140657693),(1341,68725986779165),(1342,17047535735),(1343,247711724743057416),(1344,70125113957525223174881433),(1345,391843405828882440),(1346,572025880072405054),(1347,531478088451285062),(1348,65289926931163698564653111),(1349,122060287959063),(1350,69827377725500),(1351,486445940870815792),(1352,531472590490353686),(1353,67626139820100),(1354,563000536661000252),(1355,869292046204256390),(1356,109962438172777),(1357,126457260343401),(1358,119686534117683002794442758),(1359,995415928669397190),(1360,866596112242180292797012377630),(1361,6789122479188067024919),(1362,50583374045252),(1363,9298154428528259072029),(1364,1153027619291398207),(1365,1753207),(1366,495453140125294609),(1367,77378373754333814680952966),(1368,6510313551),(1369,1153061708111863998),(1370,17047216273),(1371,1947304454500553425822304321011718),(1372,1582186419313723367543556622385158),(1373,900812291498090536),(1374,7969714099905612546069),(1375,7969885235041178214486),(1376,10256772556582583205911),(1377,572010484829167686),(1378,35667370430758769628995625),(1379,2576128491667288936085706539925510),(1380,69827377856604),(1381,65289410679062857581273236),(1382,1153061707172241598),(1383,140203706007647),(1384,1040457422434017448),(1385,3837386668332527419400),(1386,531472588476825625),(1387,10469515325),(1388,1071984270166909129),(1389,314472436869225431585939529783),(1390,69825901404198),(1391,8389140539),(1392,59380607877185),(1393,3763523139640452431888),(1394,468404600568045576),(1395,468404600970747912),(1396,141570425950844523368600430870808229904388),(1397,59380607877161),(1398,414377899861377029),(1399,1582191373794258791633498526580740),(1400,12961311744026692613809543955792052228),(1401,486445937112391697),(1402,382846103252606981),(1403,10537312340),(1404,2576059158259343650326785458044932),(1405,35738289135657),(1406,130299107868720),(1407,21103969149527676949783973099494047750),(1408,262472608100405034160608231430),(1409,5963285945831363328468749115473928),(1410,55531042054180),(1411,77379849651506592546889888),(1412,531458844581552169),(1413,571991241227886633),(1414,1053962173263904832),(1415,50583239335955),(1416,57177356402696),(1417,468396903650959368),(1418,3984766958441309904913),(1419,382836206641291283),(1420,463903199762612259),(1421,12961311734124079252163651856108781572),(1422,328789163828871193),(1423,436871705521192977),(1424,2576128492272046993798200480104454),(1425,128657491853370),(1426,4353895527687310065702),(1427,30830265051100522454581254),(1428,69827176489022),(1429,896273505820680260),(1430,10537312314),(1431,2576128492272047016320048250077190),(1432,831924723608161131886698168329),(1433,123314344747336099095494722),(1434,131407344877745),(1435,127558852591784),(1436,68727664771149),(1437,1144042963783704774),(1438,8265105185169312563254),(1439,69825901084731),(1440,127558718398597),(1441,572010484828979259),(1442,436895898602283033),(1443,128657491853366),(1444,1008892082800304153),(1445,486445941139456041),(1446,963840145755742262),(1447,118479416146543790589607942),(1448,1677885447),(1449,1053962173263609884),(1450,436896998315237401),(1451,101166076862597),(1452,409874300838060052),(1453,69521130293725219243925529),(1454,1053962173800874068),(1455,139103993372892),(1456,71939646596709328875757604),(1457,572022027821768727),(1458,572015983528288304),(1459,53332421550100),(1460,58830852235300),(1461,69827176489054),(1462,1053962173263708200),(1463,14610312254268725903426),(1464,127558851878951),(1465,436899747496984607),(1466,6571802804619064137118792552833028),(1467,6510207008),(1468,257510570782376071020819980296),(1469,7971237063815741353522026153918470),(1470,8389492795),(1471,69826907693103),(1472,68727664713805),(1473,123155302318108),(1474,468400752277348360),(1475,572022030372134943),(1476,8188248131),(1477,69827176611919),(1478,60480388137001),(1479,1926992330709070757955680631570436),(1480,1947304459941199242945950717706246),(1481,572024230804463647),(1482,136127071398036826470888273034426607255556),(1483,25692736069540179337207812),(1484,572010485097603098),(1485,52232909922324),(1486,4056954869442127651517530127909012),(1487,427877700808679444),(1488,53332622876749),(1489,8389607483),(1490,51682885672982),(1491,292766965087723561),(1492,1024059),(1493,797194311400996900),(1494,5704802324),(1495,105784551419031454325391380),(1496,3837251568591855493145),(1497,11342749750),(1498,409874299294556180),(1499,16979435613),(1500,184663529318678545),(1501,436879402505281544),(1502,10883876259756947587076),(1503,118779396932022974044848134),(1504,20604981281222445425494349635869868038),(1505,572013781484757033),(1506,46734747738132),(1507,60480119676976),(1508,292766964349345809),(1509,58830852235305),(1510,123314971882583162079371284),(1511,2190757757739575665019350268755984),(1512,35738288988192),(1513,53331616079897),(1514,14462814868371346866222),(1515,382823562593116179),(1516,549504032302604307),(1517,973052306676266550019525984292),(1518,386269332112014665571836854288),(1519,531457195313979414),(1520,628911625031406149845175746576),(1521,50583642480708),(1522,807172572763133262769930436646),(1523,77077323026175908667465888),(1524,980472087565787576298069237766),(1525,16912449655),(1526,4686022466316049661978),(1527,4686022498755333808183),(1528,48851238468250528386815992754096848904),(1529,3837377677625947004933),(1530,262469585527588075253608267780),(1531,2048768509300306193827614299308036),(1532,101166411595804),(1533,531457195313979417),(1534,486447590608248900),(1535,1153027618216861745),(1536,148635831811342344),(1537,499956736397221924),(1538,207996898847158477818741964804),(1539,572010484828954679),(1540,549504033175199826),(1541,109961162588188),(1542,628941246887110443756902162486),(1543,126453837250588),(1544,3984965149814021595204),(1545,563007134804754473),(1546,144295842330118957532808900163662967341062),(1547,572024230268117079),(1548,1148541614534877382),(1549,463926291318890537),(1550,9777152703221035737092),(1551,56631627276329),(1552,38387305919409498479984711),(1553,184665178854596613),(1554,1071983718397690030),(1555,117655663714311),(1556,4058752127208035762198),(1557,138546988941435),(1558,215510050996295),(1559,212947450041573385342862540804),(1560,436884902144081951),(1561,436884902009823263),(1562,16912441398),(1563,1031443076219043974),(1564,125907034775700),(1565,1139541013222342714),(1566,328798509677707289),(1567,11342749754),(1568,141574580437425411345925012702853777719300),(1569,9445602261633785397393),(1570,572017632325853267),(1571,9445881510102939951297),(1572,436884902143983641),(1573,140754468692181),(1574,495449290224042025),(1575,35667370430758769427931209),(1576,71335183677954199131848869),(1577,205521622862499596563317391364),(1578,572022031244836955),(1579,1139531116745236628),(1580,2150175607069896720337866078683142),(1581,549710667369599468961834393641),(1582,3837377674879584247878),(1583,2576170576490284032236265043787782),(1584,21103583761458660083450233115375697926),(1585,4381456084685895995382613198315558),(1586,69823350824992),(1587,531476438915391558),(1588,10268876858),(1589,2576158201925594456900828844392454),(1590,118761685827736),(1591,53332622778400),(1592,68723839320112),(1593,887268507200036962),(1594,118761551593625),(1595,68726725304412),(1596,120960776314901),(1597,463918595744276488),(1598,463918595274252305),(1599,572016533216960585),(1600,8560118005452541960325),(1601,314470320990737138909272211462),(1602,8389484604),(1603,20771013044145257318815126102156230662),(1604,4612172464368527310916),(1605,4612172464368527114300),(1606,963840145755758654),(1607,14967029911),(1608,436884902009708561),(1609,144295842289536806560234485352461299482630),(1610,68725584134173),(1611,68725987041340),(1612,172883050334384572895324311351765923659782),(1613,118780098020886115820675078),(1614,973046562987099060803037364230),(1615,3800421139085892444185),(1616,563003286044188704),(1617,463918594066268185),(1618,127558718357541),(1619,14462814860124271362078),(1620,9445602264933327044641),(1621,53332622319625),(1622,860218),(1623,59380607361033),(1624,77380661164109754017226886),(1625,10883930309550351187974),(1626,35666890761363059643064389),(1627,7969822189595405746312),(1628,1153061708312879279),(1629,1153061707843117231),(1630,2150185509078721673959301611405318),(1631,572025878663045185),(1632,572010485097562141),(1633,4686004476659773489190),(1634,53332622934089),(1635,572010485097168925),(1636,486445941139333188),(1637,3984965149813551693844),(1638,68726658211900),(1639,563009333223923732),(1640,122060220711047),(1641,122060488605782),(1642,549473243359322138),(1644,572013784035156041),(1645,562997787881611284),(1646,130857454854279),(1647,15053110669932885622814),(1648,7951019038277249810684646955024390),(1649,68726389776420),(1650,990910679572594820),(1651,69825901060151),(1652,116561118134321),(1653,117660629778481),(1654,1058469072567173276),(1655,139649319477374),(1656,8523849788),(1657,8412688192242478907524),(1658,9445881514501187780822),(1659,15436791927),(1660,4501492001575671709755),(1661,125354325606428),(1662,680108420758151238),(1663,572025880072536158),(1664,3837359656632313913361),(1665,1026890540740255807),(1666,436900845800628241),(1667,9297731038478319755319),(1668,1044961018638409861),(1669,138554506059980),(1670,9335106465120168443968),(1671,68727664844892),(1672,140754468823269),(1673,1040457421292904614),(1674,60480119676975),(1675,97314027667536),(1676,4353927053985152835606),(1677,65289890294403826093072520),(1678,65289890294408774029615249),(1679,130300517253180),(1680,463918594066292761),(1681,1031443076219478164),(1682,1144042962843959422),(1683,8032074386990134681119709544562694),(1684,1744480360882367976155257424183302),(1685,184665178586136593),(1686,436871705521209361),(1687,572024230804963375),(1688,3984965149813551734804),(1689,486444290798067732),(1690,1031445275242299525),(1691,55531042054185),(1692,554002134774620201),(1693,636367678935053049599792185385),(1694,4686004479408149856347),(1695,1139539363417989174),(1696,17181941965),(1697,972894630990553221),(1698,563007134804508708),(1699,126459139391593),(1700,572025878663061566),(1701,807168341448950607077274099729),(1702,14462679743887837822992),(1703,54429986775078),(1704,19607695129201303384082253591412342788),(1705,671105071203450965),(1706,60480388079689),(1707,35738289143849),(1708,68723839320105),(1709,283744370790965256),(1710,531454995149824019),(1711,76473192162263870943240276),(1712,9372085521654668328988),(1713,68726255222843),(1714,1031442526463271046),(1715,17614096554156082120668578286475132934),(1716,531454995149791251),(1717,122060220710935),(1718,3984965149813551734820),(1719,9335047913369357680668),(1720,563017030409396309),(1721,999917329072046233),(1722,292185285143130405016711774231),(1723,1076490617700843655),(1724,14497276039),(1725,106114214690853),(1726,463904850170945558),(1727,8523472958),(1728,4353895523839958990921),(1729,436884901942714397),(1730,69827377766429),(1731,8117540287063193190533),(1732,101166076895385),(1733,454914145604223049),(1734,14647039066893768007684),(1735,4686004476109413605398),(1736,20771662081252574172268693514447446022),(1737,8523849820),(1738,1148557007496159389),(1739,1053968771273293926),(1740,1053968221517553861),(1741,1053965472738410592),(1742,1053962173935091798),(1743,9372085528807870210174),(1744,9335106466769972928608),(1745,1139539913710534820),(1746,1139539363417530422),(1747,1148547113099509926),(1748,43985364631620),(1749,139648178249752),(1750,15436079223),(1751,495449290224181289),(1752,905319193217540233),(1753,20937592543552548705730212672303054852),(1754,1053967671761666148),(1755,35738154885167),(1756,869290396399902854),(1757,1148548761561784510),(1758,3837377684775725506565),(1759,121502545199136),(1760,1053962173263577112),(1761,53330676531229),(1762,292768063391244305),(1763,11274821672),(1764,4353854987594686259231),(1765,119686534126683053747314694),(1766,1135033012527988860),(1767,563003285440004155),(1768,4686004476659773456422),(1769,64877494984711),(1770,76776124651994073097543806),(1771,1947304454500553425822304320954374),(1772,119686017473725005375406096),(1773,963840147165290563),(1774,64986551944779904851107905),(1775,4686035998006323937335),(1776,117659086921814),(1777,116559575294036),(1778,1947304460244021115257156656103430),(1779,123156645060704),(1780,531472589483319315),(1781,963863239527178326),(1782,53332622581777),(1783,35736879628317),(1784,7969822186296669536391),(1785,69823436044569106088181815),(1786,531485783086260271),(1787,8412688192242479046804),(1788,8523358271),(1789,101166412365957),(1790,2576175538224595779991507235373062),(1791,15369281590),(1792,125905357021224),(1793,17282033001073361610727133560252383248),(1794,314472437127551913359810486310),(1795,116559575195732),(1796,5755956143887875383324),(1797,5354813648654648176182131672875017),(1798,436899745752399889),(1799,571995401502796123193840484407),(1803,17181941853),(1805,1947311891812675323878802223988742),(1807,3837377682026409787428),(1808,3837377678728411848740),(1809,126459206475878),(1813,4161200135),(1817,35738288914449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482593,get4 s2482593 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482593 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba2398c53b0e61 0x2a92072c2e701ca 0x39266bcadb06f2 0x335c3988e0d1b86) (w 0x37aa072c32d1c56 0x83c6ee47318e66 0xbcc39887ad1066 0x12346468ada8e63)) (q (w 0x39407f84f30e62 0x4cc196811f05d2 0xbcc2214731981a 0x1cc609987310887) (w 0x1cc63988e070265 0x17cc31e845515c1 0x32dc06381ee8e67 0x27643984adb8282))) (q (q (w 0x303639884af01da 0xbcc61fcc3f05c1 0x1cc418580f3191b 0xd6265bcc0d0266) (w 0x32dc66bc1c1065a 0x1cc42578b4d181a 0x30364d68ad6969b 0x2fe40e08df906b5)) (q (w 0x1841c0435b85e6 0xbcc0798141007e 0x66e0cd8554996f 0x9341e085cd04ad) (w 0x4c410789e315b6 0x127c2518d790702 0x12142878cb70336 0xbcc07989ad090e)))) (q (q (q (w 0x276466b80ec8263 0x2d340988c0d06b6 0xe02076c7310266 0x121c170820f1af2) (w 0x4c617980f3095e 0x21d43558df91679 0xd6e10787de8337 0x276618b89ad85c2)) (q (w 0x377c48885371a0d 0x3cc17989d90336 0x1cc409980ed0262 0x4c630385b281db) (w 0x27220cdc29f18bd 0x3b422147318bee 0x379c17040ed8266 0x228451e88888267))) (q (q (w 0x3b60768adb90de 0x224259ec055128d 0x3b44548b4d8612 0xb0c4078890981b) (w 0x3b443b88a9181a 0x1e8a606c0ed10b6 0xbcc6778cb796ae 0x3b60768c0d19af)) (q (w 0x3bc606c21505c1 0x387a6eec7a31a0f 0x14cc3704ddf883a 0x1acc17d4deb8d6a) (w 0x1c6402e42fb8d22 0x119c34a4e0d8e0a 0x320c2c586229c23 0x15a2709cc5f12d6))))) (q (q (q (q (w 0xe5a70ac4ef08a2 0x12c0974e198ed2 0x387e655812c9c3b 0x1e226b3cc851acd) (w 0x193c3694e258e3a 0x385c07288009c4f 0x39607688150dfa 0x28b2714c20f0fa9)) (q (w 0x17ec50b4a2d8586 0x38b6165835c8bf7 0x38c60728e2f838e 0xf441eb85eb0775) (w 0x46008871e87a3 0x5c238fcdf91c61 0x922718c94900e6 0x34c5354e358bfe))) (q (q (w 0x1ad471a812701a7 0x38d637086910d66 0x38de437832d1c59 0x1b8a71cc12105d1) (w 0xbec1738bc50336 0x37d45e0419b8d22 0x66e0cd86df0dc2 0x38dc0e181b11c72)) (q (w 0x23ac35e886f065a 0x1c7c07287e9117a 0x38dc51988889c6f 0x389a072c71f01ca) (w 0x32fc40d471f8a4e 0x31261618c489c4f 0x1f7a713ce2f1c4d 0x32fc43a4e3781ea)))) (q (q (q (w 0x3b40728e27065a 0x38760708e1c997f 0x32fa694c0391a51 0x20ea65fc6d706a2) (w 0x38de1708e279c6e 0x38e665f83271111 0x2dc64618b710dbd 0x359a71dc1c30e4d)) (q (w 0x31c41ac82b90362 0xc5c54684fb09d2 0x205445e87e911d6 0x32fc36b835101da) (w 0x39448c4e399c72 0x32fc36b83511c72 0x16242f18b4a81cb 0x38061088e00997f))) (q (q (w 0x38e640f820f0f59 0x1b1a71ec209143d 0x7fc47a4e3f89d2 0x39062338d8091eb) (w 0x390e1bd837f0b89 0x11e2722c31719e1 0x287a723c4fd0722 0xb2c5e34e4983fe)) (q (w 0x2b1e2278ac69c97 0x502664ccc908fd 0x82726c1dd01d6 0x8603b820d009a) (w 0x91a1d8c9970761 0x292a4cbc0370076 0x150a525c05100ae 0x15c1234e4f8f3e)))))) (q (q (q (q (q (w 0x49c15e8a4a9ca3 0xdfc2cf4e53806e 0x7e41154e5586f2 0x2c0a72cc3011caf) (w 0x6c45f44b03970a 0x396e005879c97d3 0x397602d8e2508b9 0x8aa71dc1b11c75)) (q (w 0x16346a787790e96 0x1b0a72fc59f17fa 0x21d2322c4fb0c8a 0x27367228859139a) (w 0x223a6ebc0371bad 0x10a42964e61864e 0x150c2c085850992 0x1c54488879f0966))) (q (q (w 0x5840b28dc5147e 0x1fd42ab847302b2 0x58629781a911ee 0x160448884e11549) (w 0x237a0b2c4bd1c1e 0x21d40b2852d87ae 0x386c12486870b3a 0x198429781611bae)) (q (w 0x155c36f86e11726 0x206c47b87f501ca 0xb441ae81a906ae 0x18f469c41658bfe) (w 0x14b20b2c5ff02ca 0x7fc2da8677070a 0x375c34382490c56 0x2e4c33081611c36)))) (q (q (q (w 0x3942ab86df0dc2 0xd5c40d88f70fea 0x30ac2ff82d106ba 0x1bec7308165123e) (w 0x273449186d706a2 0x38d20b0ce4510b2 0x49c3438bc10506 0xc140fb8b031ca6)) (q (w 0x155c5f4874d0bfe 0x6c40dc835701ca 0x3984168835d0386 0x21643fa88c911ee) (w 0x14b6141824882cb 0x1b7c37182fb024e 0x6e40b286610cfe 0x584730835706ba))) (q (q (w 0x391442c82d10bfe 0x5860728557139a 0x2f02069c69101a5 0x59636f86e10cc2) (w 0x34e35986b501a5 0x38ca17dc06b1c99 0x3bc3ef459d8386 0x2fa67308928939b)) (q (w 0x35b446f84bd05f5 0x7fc48f85f10c7a 0x20ec07582e11b9a 0x3941798be9062a) (w 0x5860b08e451036 0xbee0dc80df0251 0x155c0cd81b11415 0x29aa0cdc59d01ca))))) (q (q (q (q (w 0x2ebc3708c6b09fa 0x42c083872b0f32 0x6e406f82fb18ca 0xbee2ce80e50aae) (w 0x66c17481211c59 0x232447b8e6105f6 0x39140b088750fea 0x1b845cf816482c3)) (q (w 0x66e0de835e82cb 0x1e40b742fb85aa 0x106422e416f89fa 0x91a505c67f0d0a) (w 0x1f041688b9f8bfe 0x11fa5f4c0370076 0x37e4494447f8d26 0xaa41184c2b862a))) (q (q (w 0xf7621883dc8553 0x3682632c2f11b11 0x8dc54d4d398a2e 0x296e3528a5a9537) (w 0x2c9a4f1c4bb13c5 0x1a947204b27807a 0x29b625a8a6c9b13 0x34222f1c5e31589)) (q (w 0x1ae467c4ac58426 0x34663528d1899f3 0x2fda5cec1a31739 0x29c0084bf786fe) (w 0x29e34f8dd08023 0x2c2a6d0c43b1c35 0x8dc69d4b0b867a 0x15fe352857e9a77)))) (q (q (q (w 0x82525c0371495 0x1aac0694021871e 0x32666bf8c9881a7 0x27526b3c3171acd) (w 0x1824536468d8d1a 0x178e35385e293ab 0x42536c63119f1 0x10ec5254011806e)) (q (w 0x8606e80209497 0x359a62dc6a718b5 0x119c3464cf98572 0xe4431d8cc88d1b) (w 0x61e0c382e89993 0x230a1c9c3930901 0x1a1a6b3c6b71cb2 0x14b66d08dd70a5a))) (q (q (w 0x14b46e2c18105d1 0x38ac6bf835706ba 0x1a1a296c5ff1612 0x6146d08b0994ea) (w 0x1adc3708b7f06ba 0x1f1442e851f0bfe 0x155c6fc81611042 0x14b41688c2b01ca)) (q (w 0x3942ab8df905a2 0x28f4411452d9856 0x3ac6464dcd9042 0xd5c18488031082) (w 0x30ac6fc8dcd0596 0x582296c6970a5a 0x82458e41618d2e 0x342668488ce991b))))))) (q (q (q (q (q (q (w 0x14b261ec2091879 0x16626e8c2cb0b32 0x34c0b245998596 0x3942ab81610d7a) (w 0x14b434b859d1afe 0x5862968b51175a 0x21720b2c3151429 0xd5c090830905d2)) (q (w 0x2e222cecdf906ba 0x16725c4c87b0d6e 0x37446fc81610596 0x27020b0c6970a5a) (w 0x1d443d8452d9546 0xf401d85c88b3b 0x186e210861a9547 0x33ca6e8c0fb0fa9))) (q (q (w 0x2cf2679c06b00c2 0xc41c04b3d809e 0x3c60788d869c1f 0xb824c6c60b1319) (w 0x11b424a4d8795ee 0x120c6724e1b8996 0xf401b83d49c67 0x2dc63518b709c6b)) (q (w 0x32720c58f0b89 0x18dc3c04e4581f6 0xac0bd46378c96 0x39362e182e48c97) (w 0xba4114822714d1 0x3944084e5385ce 0x1a5c36b835101da 0xc9c0b0888481cb)))) (q (q (q (w 0x396600487d4864f 0xe2c50c81631549 0x398e2748be282c7 0x9241108dc51bad) (w 0x824161824106ba 0x35fe6bf85f90d2e 0xbcc41180eb187d 0x399618a8928987f)) (q (w 0x35fc4354e67864e 0x399c19380e50aae 0x213a072c1611206 0x204407283279c0e) (w 0x31442d840e582c2 0xbcc18b8e3698a3 0xc344204d7f8422 0x26d26bfcd7f10b2))) (q (q (w 0x97c4e249b5862e 0x399e5fb85a29c6f 0x2e2e5c586ab11ed 0x140271fc6af1c7d) (w 0x3841c94e6989f6 0x1a2c0fd82ea8727 0x39ae32086ca83f7 0xa2c143801900f5)) (q (w 0x22e43f2896a8033 0x3d451f87b480f7 0x1a6c6334e6d81aa 0xb2c5e4896a9cdf) (w 0x26d471f8c851cd2 0x21ec44087c90d7a 0x39c642e83290656 0x2f264b58c871791))))) (q (q (q (q (w 0x21fa738cadf1ce1 0xf141d9804707ca 0x2a9449d812d070a 0x130444384670216) (w 0x39ce2258473023e 0x1ea73ac6410cfd 0x7ec34a407b91ce 0x1ab45e441fb9936)) (q (w 0x6445d24bc98d5e 0x60c1a34e77831a 0x39e65e988ea868f 0xd44675cceb06bd) (w 0x222273dc90b038e 0x223c44389b30f36 0x246273ece71063e 0x21d273fc83b0a3a))) (q (q (w 0x3a0673e83211ce2 0x3a0e100821f1631 0x14a210dc5f50435 0x2b364d98d41159a) (w 0x26cc3cdc79b10dd 0x3a1e234847a9d0b 0x39f418f83211d09 0x1bc41b14e7d9d02)) (q (w 0x33aa73dce7b1d0b 0x39f473d88330372 0x223a675c3511d02 0x39c473dc8750642) (w 0x70e0e184469cfb 0x1b4436786251b49 0x1f8c5248820888f 0xd8c18f86eb0a5e)))) (q (q (q (w 0x111c4b288209493 0x1ba429787e310de 0x111e524831f0dd6 0x7ea524cb491429) (w 0x119c5e0854509a6 0x35522a2c10b0d36 0x7ec4aa86190c3e 0x28e40968c5901c2)) (q (w 0x15140e38e151446 0x1c9c38a837b0f3e 0x42c73c87e31522 0x119c73881610652) (w 0x70c2468c271cee 0x29240ac879b0d36 0x33ac73e84470de2 0x111e45985468387))) (q (q (w 0xd8c419830b110d 0x15a22a2c6f11366 0x186622d89d3176e 0x25ac599839917c5) (w 0x392c342863108aa 0x1c943b287150cfe 0x5d405e81788f37 0x15442b2815709c2)) (q (w 0x19543778dbb0a5e 0x2cb400786190f36 0xcac6568e1510fa 0x21ec44087c90652) (w 0x47c443885d1112 0x15141aa835306a2 0x2f618f81c31cfa 0x154633f82830481)))))) (q (q (q (q (q (w 0x2f60e183090179 0x2d9c4b28619088d 0x32b406f83290656 0x208c44087c910ba) (w 0xc8441044479112 0x151405e84470616 0x39f40e18355063e 0x195456740bd82c2)) (q (w 0x15163428567088f 0x15a230ccacd0da1 0xc24444479b88b6 0x15142ac8e729167) (w 0xd4c18f87e3195a 0x39f4742848d06aa 0xc2442e80bd0386 0xc8443740bd8386))) (q (q (w 0x39f474280bd1112 0x255205ec1c315ae 0x22420e1c0af0586 0x58405e88770642) (w 0xd562ab86fc817b 0x2dea2a2c0bd1251 0x266424045599936 0x1bf62fb838b1a62)) (q (w 0x1c421a6c1990699 0x81438589410a6a 0x17744eb8937041a 0x7da4d9c63d0b12) (w 0x37c66d48e591ca 0x292618b87f69447 0x1042596cbcf05cd 0x1682286c51d0a1a)))) (q (q (q (w 0x2cb25a4c27b04fe 0x1a1c34e8d33057a 0x138c23b8e66965b 0x26d42a24b7b89de) (w 0x70e15c81c2976f 0x2cb205ec0bd1c59 0x71c4594b2d8be2 0x2edc2a28e85017a)) (q (w 0x1e8a05ec54515ae 0x5845a648b381ea 0x99a05ec0bd0a8a 0x108c145828f03ea) (w 0x190436586c51792 0x105c2814545990a 0x22ac2f388c4969b 0x194a2f3c37b06f2))) (q (q (w 0x298c6374bb78866 0x7d60fa870a9783 0x252a5e4c10b1221 0x71c1af82c9116e) (w 0x1d4c2a248b7862e 0x6c449483291c76 0x6c656f8317142a 0x151619482b918e1)) (q (w 0x1d4e3588321129d 0x6c24a7c32114bd 0x21ec3e488810596 0x30d436241b18ea6) (w 0x6c618b81b10c82 0xd5a3a9c4ab12d1 0x26d416589699cf6 0x33ae07c848897c7))))) (q (q (q (q (w 0x37ca6d2c35b10b1 0x116464c4dbb895a 0x60c6ad4df3889e 0xed42f585c89ab7) (w 0x1ac46c845eb8d36 0x26fc63b4d91861a 0x26fe6a285a1070a 0x228c71dc3111ac5)) (q (w 0x39c64538e6790f2 0x39ce4f582150705 0x222a73bc4d90911 0x39e636386b1134e) (w 0x39f63d985df0f4d 0x26d4453831110f1 0x3a160ca81569d03 0x17e4104864713e5))) (q (q (w 0x3a2e1908afa9d13 0x203c6ff4e8d9116 0x3144464e8f8586 0x7fc54d8e8f10ba) (w 0x210456f8858818b 0x31610889b5018a 0x1edc020803f1351 0xc407c80c51c1e)) (q (w 0x8442d58b370b5a 0x12bc67583bf01f2 0x5e40e88156818b 0xebc20180f902f6) (w 0x33ac01880c507ba 0x228c1048842818b 0x1e9c6b187de83a3 0x3e406282e08b57)))) (q (q (q (w 0x16b60208df0818b 0x31607c80c50909 0x21f24d4c1b117c5 0x6c22d5c9b50b56) (w 0xa5c62f41b18d7a 0x86a4dac6dd0dc6 0x43c593421b858e 0xffa54dc497092a)) (q (w 0x119c5d28495021a 0x4341dc8498974b 0x14f43bd89410ee2 0x64a29ec467174a) (w 0x14fc19d81ab0202 0x1e2c4ed87250cce 0x30141cb81490eca 0x19fc31085a5082a))) (q (q (w 0xa1c147825b00ee 0x275c58e8687162a 0x406187863d0bea 0x96e201840f0ca1) (w 0xce4180829b0dbd 0xce6659822a8537 0x2952134c2ab04d1 0x17c46a242ab81be)) (q (w 0x1e2e3278dc08a7f 0x23a24cdc1c11335 0x67a659c47b0d26 0x6b4643407d80fa) (w 0x37c664a835706b2 0x1a12720c6571c81 0x3682747c3e70896 0x3a4633f86870cbe)))))))) (q (q (q (q (q (q (q (w 0xcec181818b0dc1 0xcee07c817a8317 0x273a749c5370935 0x1a5c36f83570cea) (w 0x2bdc41846758d56 0x3a5e3b487869d2b 0x18ce35686330d85 0x3a66320831b0d95)) (q (w 0x3a6e16982bf12d5 0x394274ec22505d5 0x3845764e518bde 0x3a7e5fd8d5095db) (w 0xee40288c9d0edd 0x8941108191164e 0x1f8c1758a5f043a 0x3a8608584670932))) (q (q (w 0x1a52751c5390935 0x1adc5f74ea58d62 0x3a9e19b8a8897df 0x172a754c2d3048d) (w 0x363a755c65f0446 0x22546da4d8f8d42 0xe5c3b5874e9d5b 0x2c6724eaf845a)) (q (w 0x25e43684ce58822 0x3ace1d283809d63 0x10244b58c870335 0x37c20cdcc85192a) (w 0x36dc204819b0656 0xb9c0c68112990f 0x5245784df185d6 0x1adc18189c5028e)))) (q (q (q (w 0xeac10a85b4828f 0x1c1402783d495e3 0x29c44b58727089a 0x3ade27c8e989d6b) (w 0x1d0a26ec4dd149d 0x25023a1c6b704c6 0x1682527c201040e 0x3a043634eb998ee)) (q (w 0x138475dc8790d62 0x229c07c84af090a 0x138475d88a69d7b 0x3ad275dc0f9090a) (w 0x353c17582a1021a 0x172c29c85910b1e 0xed42bf85eb150e 0x15fe301869b044a))) (q (q (w 0x314218813502f5 0x12ec07c85230912 0x19a437f8cf48863 0x192c3db4eb5961a) (w 0x144424480c5026a 0x15fc45284311d6a 0x217c75d84bb112e 0x3af444f869b01da)) (q (w 0x155c3e688991126 0x24fc43c443181f2 0x74432389be8c97 0x8543db49bf9146) (w 0x3ad611b80f905ee 0x3ad445185f9137d 0x229c11b843101f2 0x15a405b82488863))))) (q (q (q (q (w 0x1eaa4dfc1c500a2 0x19044534eb59b1a 0x1e9435888789d77 0x3aec4538431113a) (w 0x125408283fe8863 0xa746eb43ff892e 0xd5c12082490306 0x2ba65728ae89baf)) (q (w 0x320c5c8846916b1 0x2d40c08661089e 0x4bc095867f0d0e 0x157c5a64b59817a) (w 0x1b1436586870d5e 0x2a5a6c641190a 0x27be5af83ab13de 0x186a607cc0f05c1))) (q (q (w 0x1b1c06884cf02ba 0xc0c0bf83590d8a 0xc34190869d05d2 0x3bc3d9415d8d62) (w 0xec41f2417f85c2 0x191c64543b181de 0x3ec3d944cf862e 0x277e37b89de8c37)) (q (w 0x23cc46287f10201 0x29662798a588203 0x388c48e892d1195 0x2c3a75dca59181e) (w 0x33842ac8bdb09c6 0x1a3c349858d0cc2 0x24b431e85a10cfe 0x303c0ff8e23123a)))) (q (q (q (w 0x21cc47988c50fe2 0x80c2fa82409d7b 0x1d9c38289551396 0x1b7c5a7833d05c6) (w 0x4a400b81071906 0x2c3c5358b67025e 0x13cc06f81bb12fe 0x115422d84511d7a)) (q (w 0x23cc46287f11d76 0x6bc2b249cb90e6 0x2d944b58b211d77 0x23cc46287f10be2) (w 0x5fa75ec45108b6 0x6fc5904ebf9c46 0x1a1c2b085690c76 0x56c5b34ec196ca))) (q (q (w 0x3b020adcb99198e 0x3af646287f11d7a 0x3af2760c6611a29 0x196a0adc4f302b6) (w 0x2e1c31e86e10a66 0x3b0444683370d6e 0x206475f891d125a 0x249453e89171396)) (q (w 0x23143f886f30dee 0x223253ec87311e6 0x35c66b88ebd8d62 0x264c761c3111119) (w 0x35c448b86f5124a 0xad453e8923120a 0x264e482836f06d6 0x248c6b8c4ff1d31)))))) (q (q (q (q (q (w 0x303a762c2b514fa 0x3b14763c91d1c46 0xdac1b789051326 0x3b1607d82e09327) (w 0x2062764c7b3041e 0x1bcc08089250a5a 0x39e41208923043a 0xc3c48e88730bf2)) (q (w 0xc4473c4101911a 0x40441c85251246 0x94244888d09c2 0xb840ff8e231c1e) (w 0x11cc3f987b301f6 0xad44c98ec910ae 0x7f2080c36f06d6 0x97e2c6821d04be))) (q (q (w 0x191c35883110d91 0x34b406b89468a5b 0x97c5fd82eb1482 0x12b44878cf70216) (w 0x21cc47988c50fe2 0x245c0d48a348d93 0x278c36488189327 0x264c46e46c9801e)) (q (w 0x248c29288390d92 0x13842bb89170a5a 0x383c4468489090e 0x7fc711891d0f66) (w 0x3b2442b861b05c2 0x14b608081a90fe6 0xb1c53e8eb71245 0x1ba40ad89248d93)))) (q (q (q (w 0xb1c364836d054e 0x245c14885971a8e 0x36e40ed883903ce 0x14b448288570fe6) (w 0x13c475c415b8202 0x14b44828a7d1246 0x264e37489248d93 0xa9c4c98dad1395)) (q (w 0x1b241b680c705b6 0x4046a382c70c7a 0x82429689050b2e 0xa9e42b815b1032) (w 0x7f445d827104e5 0x4a458d8aef0b1a 0x17e450d83951772 0xa4441c80df0412))) (q (q (w 0xa9c48b895103c2 0x23143f9815b1032 0x4040d4887311e6 0x56e42b852d120a) (w 0x5fc0fec20f0f65 0xc6c4e7417f82b6 0x248c492864704e3 0x20e40f686f70dea)) (q (w 0x56a153c09d012e 0x56460741fd83fa 0x7f40bf8101054e 0x29f449141fd86da) (w 0xe544aa82bb1d32 0x12042b480b1020e 0x13cc09781291442 0x254441c891701be))))) (q (q (q (q (w 0x1fcc1b681fd1342 0x4040d4887311e6 0x56c11b852d120a 0x24920fec17f1032) (w 0x248c3688acd1396 0x21cc34e8b5b199e 0x206406f863d056a 0x76448b84f302fe)) (q (w 0x20e42968905152e 0x4040fe8369155e 0x2c6a0adc15b0fe6 0x215c2ff8c2304e6) (w 0x23141b682b505ae 0x333a0bfc29111e6 0x1bdc49184ff0c82 0x6a43f9895102fe))) (q (q (w 0xcf4332417f81be 0x1dfc39289db0a8e 0x5c20a83990eca 0x29641e680b1020e) (w 0x25fc5b38a6b0aca 0x1a7406f812f0252 0x2d6c24681fd89e6 0x23143f8817f122e)) (q (w 0x4040d4887311e6 0x56c763852d120a 0x40475f88188203 0x2472080c15b123a) (w 0x98c580415b9d7e 0x14ec29989c50ad2 0x1fc427986b70dc2 0xc3c439869d118a)))) (q (q (q (w 0x138422b856882ff 0x122412f814711ba 0x1ecc707800f13c6 0x3cc42b82e10412) (w 0xc3c0bf89051d92 0x267c148888d124a 0x76c0f18db91072 0x23143f987f10352)) (q (w 0x21cc080831f11e6 0x251409b415b82b6 0x1ecc07782e1004a 0x56c439817f8d3a) (w 0x5fa0adc101063e 0x21cc0ad891703ce 0x346a0adc101063e 0x20620bfc0950186))) (q (q (w 0x191c665415b82b6 0xa9e30d82e084bf 0x3b0c3238ebd0d89 0xd8e37b836286d3) (w 0x1bdc36844579246 0x5c60db81708a5b 0x1b3c3158b2d00e6 0x138428b890501be)) (q (w 0xc7c1a7817d0a5a 0xc3c48b86f710e6 0x37c659452d911a 0x138448282090c37) (w 0x1b444ef862b10ae 0x14b41a589b9152e 0x1fcc1ba82b5054a 0x248c37b815b0202))))))) (q (q (q (q (q (q (w 0xda448b84571072 0x37c71b8e308a5b 0x1fc42708517120a 0x249418788f3118a) (w 0x254414883490da2 0x1fcc446852d0352 0x1bdc0ad8101063e 0x245c22b88391246)) (q (w 0x165c328445786d2 0xda449186cf1a82 0x215c61188e48a5b 0x14a42b48ec908b6) (w 0x23cc46281590376 0x199643984e10aae 0xacc29786e71249 0x2fdc23d81210aca))) (q (q (w 0x16841c883950d26 0x14940ff89050b4a 0x40c3328839181e 0x103c31285f105d2) (w 0x1b3c6a0862b0a5a 0x40418f88f30fe2 0xda449188730d3a 0xace270815b08ae)) (q (w 0x3264296cc831a29 0x15a4663853b08b6 0x19960dd85651266 0x16341ca82cd14d1) (w 0x16842d28a7d05d2 0x14940ff8ec1120a 0x18f43328839181e 0xacc37985f1124a)))) (q (q (q (w 0x23cc46287f109c2 0x21cc34e8101063e 0x56c22b83691246 0xb1c16683388567) (w 0x41c37085330cb6 0xb9c760868f0b1a 0x249431e85a105d2 0x23143f886f30be2)) (q (w 0x1a74080831f11e6 0x56c22b892310e6 0x1b441b48c0f03fe 0xce615983691246) (w 0xacc1b486d11245 0x2fdc08182e88567 0x3b2442b8c231696 0x331c33284f3120a))) (q (q (w 0x17c4492863d1266 0xce40dd82b30de6 0x23cc46287f108ae 0x56c34e8101063e) (w 0xace1b4892310e6 0xce6163830511c9 0x12a412681a7152d 0xb9c48780ff0432)) (q (w 0xf0434e8a5f05d2 0x1ecc56280230c16 0x21cc3f982111872 0x24740ad8101063e) (w 0x342417041a78566 0x7dc00787b286d3 0x23cc462869d1772 0x69c42b887301be))))) (q (q (q (q (w 0x56c080831f120a 0xa9a080c2b31d8e 0xacc48e81011c46 0x13fc1898a8c8203) (w 0x69e37a89b082b7 0x13842558c791771 0x3254363890512d6 0x281c4ab8c850812)) (q (w 0x23143f8831317f6 0x215c178881911e6 0x404439869d05de 0x6ac09442a79d7a) (w 0xa9c44641ab820e 0xace4f48b26854f 0xacc24c846f1aa1 0x6ac501812b0096))) (q (q (w 0x115e085869d1772 0x215c47988c51aa1 0x2064085869d05de 0x1996439810105e2) (w 0x2232364c1b71a55 0x35c06e86c91d3e 0xa9c487810b08ae 0xbc440c88f3118a)) (q (w 0x21cc34e82ef10ae 0xd1c52e42a78202 0x2fec4464457820e 0x21cc34e82f11032) (w 0x1b6c5ea46c98202 0x1a1c3428c9b0c5e 0xb4c02880b50256 0x3644a3462f9722)))) (q (q (q (w 0x4a40968e1d00a2 0xb4c05a89868eff 0x1dfc46ecb910f67 0x241417482eb053a) (w 0x23143f8890f0ea6 0xbc440c835111e6 0xbbc42b85ff0aae 0x20e408088730d3a)) (q (w 0x18ba3bfc6c9054e 0x1f8c175829d043a 0x239634e82ea8c5f 0xa7446e494590e6) (w 0xd4447987f1128a 0xbbc42b85ff0aae 0x237636482a70202 0x4c1598de90cc9))) (q (q (w 0x4a4096805700a2 0xbbc42b82f11032 0x199643981010d3a 0x1dfc33288dd14bd) (w 0x40443982f11032 0x17fc3d946658d92 0x1dfe08082ef10ae 0x4943bf8ae71721)) (q (w 0x17fc1a888f30fe2 0xbc440c82ef10ae 0x7da3bfc8730202 0x1b0a3d9c8f3118a) (w 0x165427086c70506 0x1ecc16980510492 0x3af43bf8e1d0bfe 0x1a742ab81e10d92)))))) (q (q (q (q (q (w 0x1d4c48282ef10ae 0x2064332810b121e 0x20e4439810105e2 0x2c453447b3854e) (w 0xb1c139868716f2 0x69c492833d0c82 0x1dfc70e87b3063e 0x42c4878753120a)) (q (w 0x23cc46286c90cca 0x17fc2ab82f11032 0x40443982ef10ae 0x2c5a0d3c2a71072) (w 0x1c4438582a78292 0x34446cb4665940e 0x1bdc368851b0a16 0xce2364c1a71246))) (q (q (w 0x17fc1048337162a 0x186a3a9c63d061e 0x277c368890509c2 0x82417888190c7a) (w 0x248c37b86c9123a 0x4041778857034e 0x186c1b188388c37 0x3a7a0d3c1a71246)) (q (w 0x2c5458d8a6901ae 0x281c2fc82091176 0x186e1878c230d3a 0x15a4482845b0cc9) (w 0x17fc163850f04e6 0x23143f8864d1b2e 0x1a745fd84e111e6 0x2472332c1bb1846)))) (q (q (q (w 0x23cc46286650c36 0x194230dc1bb0c56 0x186c446466599da 0x350417788571072) (w 0x69c48b86d10d9e 0x21cc08082f11032 0x1eac67086668c37 0x19fc11089bf0ab2)) (q (w 0x22ec30b868f0d26 0x8245a582c70436 0x184c326891d125a 0x144c4828d97161e) (w 0x1384315861b12ce 0x1fc436886cf1a82 0xbbc42b88f3118a 0x20640d3891710e6))) (q (q (w 0x1e922acc10105e2 0x2ea4446461b8c82 0x25ba2acc5591246 0xb1c18246c98d6e) (w 0x1ece0e28af90eff 0x135a41cc64115d5 0x33c35784e50a6a 0x1de438a83470312)) (q (w 0x1ea43d882e90c2e 0xc143338a690f56 0x190416382730cfe 0x1abc27286c2819f) (w 0x7dc15080ce8313 0xc14320867f0d5a 0x20e4228845b058e 0x33c5d1888c819f))))) (q (q (q (q (w 0x1fc435e86f90dae 0x21cc34e88f3118a 0x245c17788570bfe 0x4041788819034e) (w 0x2be444640cf8ab2 0xb1c182868708b6 0x1bcc49288f3118a 0x245c2ff80cf1246)) (q (w 0x15641788819034e 0x21cc08082ef10ae 0x308c3c7850689af 0x34ec4a089db08e6) (w 0x1ecc2b484e10842 0x87429986150ce6 0x230c36486df0206 0x223435b83371382))) (q (q (w 0x249447988c50fe2 0x20642ff89230de6 0x215c06784d70d3a 0x69c48b887305de) (w 0x33e080855905e2 0x22944398a3d1119 0xc6464340cf819e 0x69e5a68a388203)) (q (w 0x121226bc71d0f61 0x14bc3644559895e 0x1ec62798eba8f1f 0x1b2c27a877917a9) (w 0x1ece0c48c85139e 0x6bc64189b50d09 0x14dc27b85671a0a 0x1fc622a8cc1059e)))) (q (q (q (w 0x1a1a40cc639199d 0x4da42bc45b05a6 0xccc11548738186 0x223652f810b05d6) (w 0xd7a452c32b1b41 0x167433348c59bae 0x23760b087be8b3b 0x143c20848f38012)) (q (w 0x26e43688d410c9a 0x241600487a30de6 0x243e07982f30b59 0x156248bc5f10fdd) (w 0x292451c455981e6 0x1edc0f784850a4a 0x4e43e182f10352 0x104079890f0b5a))) (q (q (w 0x264049803f0012 0x28e418487ca923b 0x3ac2d682f30f86 0x26404981a903de) (w 0x248e00487b70136 0x14bc51f84a10fcd 0x3ac3d6896509e6 0x1edc491813901aa)) (q (w 0x34022803f0082 0x248e004891d0f7e 0x10451f8abf0ac9 0x3543d684f3008a) (w 0x4fc2d681a903b6 0xfc020892305e2 0x2448e87bf001a 0x41c0d981288b5b))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c0858a28923b 0x249637986d09247 0x1eb44bd8af70909 0x24c0048a551246) (w 0x13843e3809b0132 0x1b4437987a29247 0x1f3c3fb8537125b 0x1efc05e84f10fc6)) (q (w 0x248c06a84e1090a 0x39643e38d790fce 0x248e004800d0b5a 0x1f2a4a2ca5f0f8d) (w 0x254604d80990126 0xccc35881fb0e4d 0x1f1c3e987dd006a 0x1f1c34e895103f7))) (q (q (w 0x243d189250fee 0x267452f80bd0f9e 0x1fdc29c84670216 0x1f8c29b87a3124a) (w 0x1f3c3e38a3f0012 0x7ec1a14333817a 0xba4175829d133a 0x2f43e387dd006a)) (q (w 0xf941c587d883f7 0x104432684650fde 0x1fdc4dc85270a26 0xe143d1833303f6) (w 0x1eb43e785370a72 0x28fc3f18467154a 0x11401f82ab017a 0x1a74004800d0126)))) (q (q (q (w 0x39643e3810b1246 0x116c4d941fb8b5a 0x33c2b285691266 0x369c0dd8a5501ae) (w 0x10443d687ef0c26 0x24942908d95120a 0x1f7401a800918ae 0x1f1c02280430fa6)) (q (w 0xc4436343338dae 0xccc3fb887d0d62 0x39644918009001a 0x2640fd897b0b5a) (w 0x1f2a0fdc0930136 0x340fd87fb180e 0x26c04c87c70012 0x1f2a0fdc7cf0126))) (q (q (w 0x26404983338642 0x7ec17487c70136 0x1a742d68e590216 0x35e43f341fb8f8e) (w 0x2bdc3d641fb83f6 0x2452a8a3f0823 0x31b2482c0d50f8e 0x3448287e7008a)) (q (w 0x248c2d68e590012 0x18243e141fb83f6 0x1fcc5938cdd1a5a 0xbac60b85c30caa) (w 0x125c19e833f0d22 0x42c29b8a5f1d26 0x39da2d6c3c30f8e 0x1bbc66e855307be))))) (q (q (q (q (w 0x12c6ad43df8132 0x34b410e87110e26 0x1f1c3e987dd006a 0x24163b88775053a) (w 0x1fbc2f88b6f0b41 0x1f0c1158d1303e6 0x1dd43b88751120a 0x1f4c3ee87f30772)) (q (w 0x2400680450086 0x167a482c29d0786 0x387a491c9d7003e 0x4c706496f838a) (w 0x1f4c01a83471ab6 0x1fbc61c87ce930f 0x4a44c9c5a3038e 0x560098015002e))) (q (q (w 0x4b400d801d1325 0x261c45880150256 0x89411387c312de 0xf0c24d89050b76) (w 0x11bc3498009001a 0x42c175829d08da 0x16ee3e3869d14be 0x36543fb86370d85)) (q (w 0x6ec2ad87cf0f5a 0x243d187d3038e 0x1f7414e80350e2a 0x4c4a3805c8ab7) (w 0x1c5c2ad8129025a 0x1f4c3ee80350e4a 0x1a12458c29d0f8e 0x19543f789058be2)))) (q (q (q (w 0x11402183df1a26 0x10845fa43df83f6 0xe8c3f789c90b3e 0xd46148489070a) (w 0x261e27086930fba 0x261c73e83a30911 0x13841ef80cf044e 0x4c05780b10ad2)) (q (w 0x7143e18129025a 0x14e424788b11a5a 0x297c175831f0b76 0x1234348846f08da) (w 0x16b43d183c30216 0x1f1c34e8009001a 0x123e47287c687bf 0x182c4aa80af1d1d))) (q (q (w 0x170411287c3002a 0xe8c247829d0b86 0xf0c022803f0fba 0x24ec2f284970a72) (w 0x1304004800d07be 0x42c0fd848d098a 0x123e72c87c70d3a 0x170c4aa80af0b25)) (q (w 0xbac1e187dd053a 0x3a742c487c3002a 0x24ec2f2848f0fde 0x13041ef84970a72) (w 0x42c0fd848d098a 0x343e3869d1cb2 0x18242ea40158012 0xaca247c0450086)))))) (q (q (q (q (q (w 0x1fcc24787c31a5a 0x14e449d83c3002a 0x131426083df092e 0x396408581fb091a) (w 0x2400687c70d3a 0x563e38e5914be 0xa742ad86b10685 0x1f7401a894505d6)) (q (w 0x14e43e3810b0d3a 0x36543fb81c50a62 0x1eb43d181c70f9e 0x5409680090376) (w 0x130408583df092e 0x7ec24684c50b5a 0x1f1c34e800d1cb2 0x295420840158012))) (q (q (w 0x1304239801501aa 0x7ec004800d091a 0x18da00ac7c71cb2 0xd0c0a68ac91732) (w 0x1c540dd81c70fa6 0xd414e872b0e7e 0x2c3c0d987dd038a 0xc446e7414d89e2)) (q (w 0xb6a0a6c14d053b 0xdbc04d809305de 0x27043d186f306e2 0x1fdc3e580090f8e) (w 0x24c25687bf029a 0x1f9c0fd809b0132 0x71c3e781a9002a 0x240068e59063e)))) (q (q (q (w 0x10d426e84a8829b 0x24c02280090082 0x1eb40d4847315ee 0x1f9c004800d0376) (w 0xba4175814d098e 0x543e3869d03f6 0x27dc3f9414d9cb2 0x17c42f282b38fde)) (q (w 0x18f44b643df8086 0x182430580cf0fde 0x2fda208c7d3006a 0x16843438415072a) (w 0x8443f7863d1436 0xf7c208825303fe 0x2d9c3ee8035056a 0x94e01f804305de))) (q (q (w 0x18243f78e49019d 0x94c12682550422 0x94e021803f05de 0x1fcc5f989f70fdd) (w 0x1f74122822515de 0x9563e380430fa6 0x10c2fc85ed0565 0x1a4c2c782648567)) (q (w 0x1c9c3ba83b70b92 0x89412382970e2a 0x1f4c3ee8035127a 0xa5c12342658f8e) (w 0x80c4a381f714d2 0x1fcc4fb87ef17e6 0x1f0c159825504ca 0x12b43df8b6704a6))))) (q (q (q (q (w 0x10c3e987dd0786 0x543f3869d03f6 0x71c3e781b3038a 0x1f1c0818009001a) (w 0x39640a681250242 0x148c456833a829b 0x24c03f420381f2 0x3e404c88f90012)) (q (w 0x1eb40fd84c70406 0x3964004800d0376 0x2b4a0a6c14d0352 0x298c2b2420380ae) (w 0x1140208bc084a7 0x1f640a68009001a 0x543f381fb095a 0x996004892c84ab))) (q (q (w 0x1f9c159c04519a1 0x26dc32e80ce8677 0x1594297833a87bf 0x14bc02083de8823) (w 0x13841328bef0d92 0x543f3887d0822 0x1f3c0fd84c7029a 0x1a7412a87bf017a)) (q (w 0x240068e590f8e 0x1fdc5318ca087bf 0x1f9c022804107be 0x9543df814d002a) (w 0x33d200ac009001a 0x1bcc4dc85211aee 0x14dc364414d924a 0x2494287814c84ab)))) (q (q (q (w 0x29ec3fb82550f46 0x343e3869d10fa 0x1eb40fd84af0fce 0x104178813703b6) (w 0x2400a80f3007e 0x11541688686829b 0x1fdc42686d30c56 0x1f74190815d086e)) (q (w 0x1f1c00487b70fa6 0x11402187f31b4e 0x1f0c54c857f0f96 0x24c3e987dd006a) (w 0x12ec3ec809b0132 0x3b40fd84af0fce 0x534004800d002a 0x16aa0aec7c70d3a))) (q (q (w 0x7bc10880c50a4a 0x574179813705c2 0x104079814d0f6e 0x264049803f0012) (w 0x31600a81fb0976 0x53612080af0489 0x10407582f1026d 0x540aec1db007e)) (q (w 0x4da1efc0090f5a 0x5401f804105e6 0x1f0c745887c8823 0x1f1c00487b70822) (w 0xb0c61f87c28823 0xccc1ac835d0612 0x26404984110352 0x243db80150136))))))) (q (q (q (q (q (q (w 0x5407587c707be 0x94a199c0090f5a 0x35417881370352 0x10455287e712fe) (w 0x13cc00a8045007e 0x3143df800d0666 0x298c4b242538012 0x94c3db8aa50fce)) (q (w 0xccc27980450082 0x2406287bf001a 0x119c25487e684a7 0x1f0a1efc0450082) (w 0x35409b82f31bde 0x259429783df08f6 0x1043db81ef0382 0x5404c8093007e))) (q (q (w 0x3419984f302b2 0x7be00480c50f7e 0x26e423285a907cd 0x3543d1826505c2) (w 0x123451f8255097e 0x1a740498045007e 0x1efc27981fb0f8e 0xbc41298385018a)) (q (w 0x29ec3fb81ef002a 0x561998009001a 0x26e42a784330a51 0x14bc36487a304ca) (w 0x1f1c02280410952 0x10cc33241fb8012 0x543d182651372 0x1fdc0fd87e704aa)))) (q (q (q (w 0xccc0ac887d14f6 0x7bc00480c5001a 0x21f200ac7c70d3a 0x138413280c59382) (w 0x37c511847b0fee 0x119c3e380090216 0x1b5c1a7836e83df 0x13843fb82650dee)) (q (w 0x26c04c847b19b6 0xbc409b80d508ce 0x540f3803f0082 0xe620f7c1ef0f76) (w 0x73c3a287690be2 0x4ac1e380ad002e 0x115c23e8bc50252 0x126400a83510aae))) (q (q (w 0x1f1c233869d0216 0x7ee2ff87c2839f 0x3540fd8c39122d 0x1eb40ae8e59039e) (w 0x3a820e7c00903de 0x7ee3e387d3006a 0x18e43e18d7b1d71 0x1fdc2468e6d03f6)) (q (w 0x39640e784e10a3e 0x7bc00487ad02ba 0x7ee3e3869d002a 0x1fbc61c8ea10f85) (w 0x39b43e9803503f6 0x57472c84e1091a 0x1a740f780090f5a 0x18bc52f41fb8f8e))))) (q (q (q (q (w 0x4b430381850f86 0xe2c1e487f30fde 0x1f7401a81fb193e 0x12643f185570fa6) (w 0x147c3fb84670216 0x39640e784e1154a 0x7bc00487ad02ba 0x1f1c34e801506a2)) (q (w 0x174c3128c5083f7 0x327c1c587f30fde 0x1f1c02280430786 0x15d41f4425388e6) (w 0x7ec12987d907ce 0x143428e8aa5070a 0x54022803f09c2 0x7bc3d6815d1cb2))) (q (q (w 0x117c03f41fb8012 0x24c022803f07ce 0x2a941c287d9002a 0x364c3fd42538012) (w 0x2c1c37b86f50fee 0x1234736817b04a6 0x1f8c29781e10fb2 0x7bc3d6815d1cb2)) (q (w 0x540fd87c70012 0x254c2e0869484a7 0x19c4309877884ab 0x1fcc1dc85d30ede) (w 0x1f7436b86ab04aa 0x26c02280430fa6 0x3932021c7c70216 0x337437680cf063e)))) (q (q (q (w 0x112c320867d0caa 0x10c3d186f50b06 0x42c233800909f6 0x1f1c3f184cb0a5e) (w 0x396408580c48087 0x7bc3d687c702ba 0x10c12940c58012 0x160c26183e10786)) (q (w 0x3143d186f50b02 0x73c0fd83630fee 0x42c3f184990a5e 0x1eb40f0815d1cb2) (w 0x1f1c34e800903de 0x119c2468473002a 0x31621584628087 0x243db8a3d10f9))) (q (q (w 0x1fea021c7c70086 0x10460c84a10f1e 0x2bb20aec7c7008a 0x1e54385877909fa) (w 0x40c5d786210f2e 0x2fbc36489c51c6e 0x1f7401a83371382 0x2ed43e38bfb0fa6)) (q (w 0xcea0e7c30f01be 0x1f9c00487a30a96 0x12c40e787d883df 0x1f9c2ab8e5902ba) (w 0x1a7400a804303de 0x12cc250415d8f8e 0x7bc364852f02ba 0x1f1c34e80450082)))))) (q (q (q (q (q (w 0x57602187e7002a 0x12cc0f382f1027d 0x1f2a0e7c03f0082 0x264049809b02ba) (w 0x2d41c383d082bb 0x14c310812f0ef2 0x12c40a787d9060e 0x12843b8873b0e56)) (q (w 0xa7c3cb87950f32 0x2ebc081852f1736 0x230c364833717de 0xd40208bfb1382) (w 0x1f1c3f3869d008a 0x155c3ee87d301a6 0x26404987cb002a 0x1f9c0e78e590136))) (q (q (w 0x1f3c0ae80150086 0x5dc0628be6806b 0x12c423d815709c2 0x152c25083df19a6) (w 0x11402080350f46 0x10c3f380990126 0x5743d6801503c2 0x10d201ac7cf0012)) (q (w 0x1e8c2a58cd302ae 0x1f9c04c80930012 0x14bc15940d383c2 0x1f1c004887d0d92) (w 0x1eb401a80d501a6 0x1f9c3e7800902ba 0x1f1c34e80150086 0x152c47987fa806b)))) (q (q (q (w 0x2f43dd84b30942 0x11cc02187e7006a 0xd600a80450082 0x25ec00a84ab1af1) (w 0x24c04d8099006a 0x1165d489508087 0x1f3c02289df0fed 0x26401a897b002a)) (q (w 0x1f2a022c0930136 0x1f1c02187e7129e 0x24c04d8099008a 0x6a46f787ac8087) (w 0x2448787c3008a 0xfc020813903ba 0x10c3dd84b901e6 0x26401a897b002a))) (q (q (w 0x362a004c0930136 0x16dc307401589e2 0xfe2db83c0806b 0x33a020c5b70c19) (w 0x175406740438b9e 0x24e2e880ce808b 0x33a04cc5d3019d 0x16dc11a409b8bb2)) (q (w 0x53e2db866e81a7 0x33a0aec605019d 0x181c06741778c12 0x7be33480ce839f) (w 0x33a0fdc66d019d 0x17340674235877a 0x8be11780ce84a7 0x33a12ac995019d))))) (q (q (q (q (w 0x27ac067426593ee 0xcce56880ce8567 0x33a19dc8bf019d 0x19dc067436396c2) (w 0xe7e1cf80ce877b 0x33a1e0cc25019d 0x2b6406743c79676 0xf7e2db8c4687a3)) (q (w 0x33a1f0ccbb019d 0x26dc06744118bae 0x10d625380ce8857 0x33a0f8c1f1019d) (w 0x2acc067443793aa 0x11964b180ce88af 0x33a08cc119019d 0x4c4067448f966e))) (q (q (w 0x129e5b880ce8263 0x33a260c5b70bcd 0x283c06744c39ce6 0x33e6dd80ce8a1b) (w 0x1b0a28ec5b71669 0x13c431c80150d22 0x148e1778374802b 0x2bdc3d68a570fa1)) (q (w 0x1edc05e87bf0fd6 0x156e004887d124a 0x155c25c8d3919c9 0x21f44a787d08aeb) (w 0x16b60d887de8b57 0x1eb42dbca331645 0x1004205840d15ee 0x20ba2ddc009017a)))) (q (q (q (w 0x10342dd87eb0b6e 0x2f43df84010816 0x20ba2d6c0090b5a 0x2f43df840d062a) (w 0x156c3d145b78012 0x13542d585468ab7 0x1cac3cc882f02d6 0xd7c14b8569016e)) (q (w 0x16dc1ac81910ec6 0x34e40e384e10aca 0x2f43df85ad0ab6 0x5ae0048793081a) (w 0x34e44178d830fa1 0x2420680bd0f7e 0x102c20687eb1646 0x2405e87bf0802))) (q (q (w 0x156c06a816a8ab7 0x23720b5c1b10fbe 0x1004205840d0aea 0x1f5434b86d701da) (w 0x3b6004835102d6 0x1eb442680e90fd5 0x3a60048473081a 0x15922adc4ad093d)) (q (w 0x1d7a2bac53b1726 0x2ba409545ab8072 0x9aa2d6cbb900ae 0x824513426b876e) (w 0x51e18781468b6f 0x1b2a2ddc4f90d95 0xbc417045c189e2 0x28e00480a28b9b)))))))) (q (q (q (q (q (q (w 0x27b22e7c00911f9 0x244ee45d18012 0x1756004899e8ba7 0x1032200c0090801) (w 0x244c4440d8012 0x102e004840a8baf 0x30da1c0c0090701 0x244d045d98012)) (q (w 0x18160048cb08bcf 0x3592303c009152d 0x2403246098012 0x18360048db880cb) (w 0x1faa08cc0090231 0x24719460f8012 0x19960048e0e8c5f 0x2702004c0091d65))) (q (q (w 0x9ec33f46698216 0x65c1b8466d8506 0x2ef20cbc11b0346 0x230c4e0822b0206) (w 0x19de71b81468cdf 0x23622d7c64d0b5d 0x3b1239dc815163a 0x4ca3a2c00d1bce)) (q (w 0xc7c30c413385de 0xc0448d89791216 0x1d0c536830f111a 0x25043a58bcd04c6) (w 0x22f447587050e26 0x1a740ac89190fd2 0x8144808815054e 0x2ed41538bf70b42)))) (q (q (q (w 0x332c1c883951112 0xd4411b87e911d6 0x24040998b8301aa 0x21bc40a85f10e8a) (w 0x242a153c63d05de 0x131c01f8c6d193e 0x2b140e7860b11b2 0x2054153891501fa)) (q (w 0x24040998b8302b2 0xa9e43782ef0e8a 0xa9c180c0ef0019 0x9fc2d241338266) (w 0x1d162568254854f 0xb06160832906b9 0x2222099c13315b5 0x4cc429886f1d16))) (q (q (w 0x368c69c84888ebf 0x1e3e48c82150756 0xd5a185c30b101d 0x95221cc35d0872) (w 0xd2c67a84ad0236 0x1cec3a9891b08ae 0x20d445e88eb102a 0x307c10482c70c4a)) (q (w 0x2224429886f122a 0x34e432681330a1e 0x22844b386cf0da2 0x123a12ac9190ebe) (w 0x1cee25783bf0c22 0x85c243875393c6 0x95417882e10cca 0x34e43268915183e))))) (q (q (q (q (w 0x391443786d10d9e 0x214c48c875f1142 0x8543a942558266 0x19940068bc3090e) (w 0x21bc17882e11112 0x25e409988531c8a 0x1d7c450891904aa 0x1844067890a8ea7)) (q (w 0xcdc3c784a714be 0x1a74444800d0d6e 0x9544bc8e4510de 0x2054099875f1232) (w 0x2f0c44440cf8ea6 0x21bc12a8979019e 0x24643af813310a6 0x9561788d3a819f))) (q (q (w 0x16a3a9c6d31231 0x1e1c38d870b17ae 0xe545e7845d1726 0x169445d8caf0d1e) (w 0x289c12082491696 0x8243f488bd0d2e 0x1e3e16385ff0d0e 0x228448c89251235)) (q (w 0x1e3c48a47bb8ebe 0x104c3a9862b0c9e 0x240409988531232 0x1e3a209c7bb019e) (w 0x82431e85a50722 0x95436847538bfe 0x4cc3a9885284ab 0x1e3e3dd80cf1202)))) (q (q (q (w 0xbc400683011819 0x23ac02b8b588603 0x1f0e2ff87e9117a 0x2ee43e182bd138d) (w 0x1a1c45e88eb01be 0x1f0e2ff867f0cb2 0x9545c18c0d0019 0xb1c18088150f86)) (q (w 0x366c26486d30c56 0x214c3c7891516be 0x24643af88a10266 0x104c3dd80cf1202) (w 0x2fe05f819e801b 0x270c30284570b9e 0x21bc6768c1f01d6 0x25e44dc8d410ca2))) (q (q (w 0x4cc42987531236 0xbc400680cf1202 0x228418089151232 0x25e430c419f8ebe) (w 0x33c48c875f1236 0x2694212828684ab 0x2bbc74f831d04ce 0x904124822100a2)) (q (w 0xa1e18282730d3a 0x2224343845315f1 0x246c23489410c86 0x19341c289b908f2) (w 0x7fc10489151b46 0x1c8c3aa875b050e 0x9cc1828b0f0e16 0x22843f488bd11d6)))))) (q (q (q (q (q (w 0x240427085ff0ebe 0xb1c0cf8815019e 0x184c0ac813310a6 0x246429385131b36) (w 0x952143c86f001a 0x314c382831f169e 0x9cc1828b0f08f6 0x21bc51f890b1772)) (q (w 0xb1c143883501be 0x34270819f102a 0x1fa445e88eb0bfe 0x33c480813310a6) (w 0x33e3328486801b 0x1d02099c2f51501 0x27044e78e3f1cd2 0x1aac188833702b6))) (q (q (w 0x34188888882b7 0x1b143588888833f 0x360cf800d0c82 0x38620cfc60b1401) (w 0x1024414801f09fe 0x1a3c2cf85a10d96 0x69a12ac5f10d8a 0xb1c2ff8317017a)) (q (w 0xa1e32a809a834f 0x10541cb8e9708b9 0x91c02887108603 0x8d463644138c2e) (w 0x114e19b84a6884b 0x129e21e84410b89 0x110421d82d10d09 0x1a4c25345cf8bda)))) (q (q (q (w 0xe2c1e74617892a 0x10fc2208cfe8c33 0x180c02b83d48e47 0x1d562788ab08ea7) (w 0x1123adc5fd1301 0x2c3c9475f846a 0xe7e327839e8f1f 0x3225bc4b70019)) (q (w 0x78400646f78dee 0x1bd637a800c83c3 0x32378c6f10019 0x12e400645178a2e) (w 0x15c62b8800c8973 0x322b5c56b0019 0x774006451f8a3e 0x146628c800c83bb))) (q (q (w 0x3222fc45f0019 0x1454006451b8a36 0x152e2a5800c8a2b 0x322a4c5490019) (w 0x15b4006454d8a9a 0x15be2b7800c8adb 0x32230c4610019 0x12f400645738ae6)) (q (w 0x12c6258800c897b 0x32259c4b30019 0x12ac006457b8af6 0x79e0f3800c8957) (w 0x322bbc5770019 0x15e400645098a12 0x142e285800c8af3 0x320ecc1d90019))))) (q (q (q (q (w 0x7a400641d783ae 0x7960f2800c83d3 0x322c3c5870019 0x1604006457d8afa) (w 0x160e2c1800c8b03 0x154a006c5850019 0x155c2aa45538aae 0x16162ab86fe8aab)) (q (w 0x14a2262c5570989 0x155c29545298aae 0x7b62ab81ec8a57 0x12fa263c557098d) (w 0x155c37c44bf8aae 0x1be628b8d6e8aaf 0x1b22078c4bb01e1 0x1a8c5f746c98d46))) (q (q (w 0x22618b80888dff 0x3aaa350c6a11d25 0x1a946c047bb8bd2 0x61e35181868f87) (w 0x3712101c5ef0405 0x1adc0c547c78306 0xa6e35b829a8317 0x359a3e5c6a91535)) (q (w 0x1a8c54447cf866e 0x1f663538e528fa7 0x2e9212ac63904a9 0x6ec0fe47dd8d52) (w 0x19de187867683fb 0x110436e86b71101 0x1fa634b87e7887e 0x1e4a3f5c3510ec2)))) (w 0x212c1378211033e 0x23404385ff0be2 0xfe41fb83ef011e 0xfdf))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8117522243524337041449),(3,14942159955973048942596),(4,14295834821),(5,128657491853445),(6,9445732883617782431840),(8,23576857594766550171230217),(10,563005485268770889),(12,663568504858268763906239594512),(16,454903696485195781),(26,128106527785063),(31,13423403111),(32,128108407095399),(33,130857454583910),(34,127556637737062),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,70124818809616195195641989),(50,534855083523274103454310801556),(52,70125113998062017867710609),(54,941344691298836612),(55,900812295524974729),(61,529870376669163829950157144080),(62,7047376898419024076933),(64,8117522247922920652924),(68,563003284097671193),(72,14942214005766452543494),(73,130857454321766),(76,1071984267951915110),(77,130855172620390),(79,9445602261633181343881),(80,60480119504937),(81,11678236816),(83,572014334193680422),(92,436871705521168396),(94,5704785945),(95,7047453461262560821393),(98,114912388055181),(103,118761551339668),(105,11678310503),(114,1026937271796375576),(116,959350842128826396),(118,139097080324161),(120,990909029500002437),(128,37781809852305973625200646),(136,10256632915856673923090),(137,10256777031044749778962),(138,18444864046566870888793636277804122116),(139,10256777044239291965458),(140,8449577170191120539750),(141,10604445847),(142,14362591383),(152,1031432078150107238),(153,70125113998057619821215897),(161,8523358267),(163,21103076624461450025384167035493203972),(166,468396903785332753),(167,131407344418919),(169,10537312280),(173,38388006841631757394468919),(174,128108474212454),(176,8523522113),(177,3726634162791054057501),(178,4362338333),(181,8858902553),(183,3136293302689226506260),(184,27807507591043450595844108),(187,128106594902118),(191,65289890294413172076126353),(195,571991241227755547),(196,68726725288027),(197,572022027889106975),(199,53332488216599),(203,1153027619291332759),(205,2535494339052261692928522721665030),(206,14362566807),(207,1031434826929176709),(211,37781809852305972685668377),(213,247715023881969684),(216,8389140505),(225,23576710106392798909505540),(231,128108473950310),(232,1026926279431553061),(235,88521357598816),(236,106113677910112),(238,88521223381088),(240,106113677893728),(242,88520954880096),(243,106113677860960),(244,106113677795424),(246,5940563246247708852321),(247,140203773485158),(248,626466878777741197398378332246),(250,119988322760644801400455172),(251,2393517471826589296975702453780484),(253,140203772993638),(254,16617317553994381932070272602103554054),(257,3800358072196287201305),(269,6778331174),(277,10847144907794660253730),(278,10847144912193109418018),(279,96218610196582),(280,11678318759),(281,2147688455),(282,118210990497894),(287,53330676506649),(296,8560081976655388672039),(297,128106460668006),(298,37782658456580408822169629),(301,15906668763),(303,4612154448319676448788),(306,1031442525658071142),(308,1564843),(309,807172572763133256171920867363),(311,564532698138107373520033136656),(312,69827377856541),(313,468404601037856803),(316,108311895253074),(323,108862792130662),(333,572022027889106991),(334,68725986992187),(339,3837377668281440542756),(340,11476992167),(341,3579060210200169652249),(342,140754602549415),(345,1031441426146426982),(350,46734680629268),(352,35737819275296),(359,572010485164728393),(374,571989591960371222),(379,864783498438967444),(380,106115221397558),(381,35738154672145),(384,29017319088586640263872516),(386,468400752277266437),(389,292766415063482397),(403,116558500888616),(407,1153060608466002085),(409,1031442525658087526),(412,2109620686244198102862458542825488),(413,1148547113166618726),(416,1582186424452580546205703156662278),(417,2555776748051376657561661292544006),(418,57177356419080),(419,34636696854548),(422,105565935485089),(426,141304291393633),(429,138549807849596),(432,17614096571487847502423012084151386128),(433,71939646024751076688076836),(434,468400752277372933),(436,8560320691077555617956),(443,1081411),(448,1613956),(449,1630340),(457,414377900129853445),(459,11953868503918762827780),(460,11953940561512800755716),(461,11953940565911115702276),(463,1139536613565079654),(470,954875284611965060),(471,1026932878649892996),(472,348491185187331928361271512289538183700616),(475,179226167279687),(476,179227241021511),(477,179227241136199),(478,1062975419631042662),(479,14362935495),(480,1071967225521750118),(483,1144042963783434342),(488,1071984269093052518),(494,125357748953229),(495,9445881505155003195495),(496,1153061705292832870),(504,887268507200036900),(510,14942340130748496445506),(511,160630226750391141527820944769468277506052),(512,1679492),(515,563009332217085981),(516,68724644610077),(517,1794180),(518,1925252),(520,8781618563517892575334),(521,1159744929389318352770362647511200806327173126),(530,972895730502140006),(533,999917328266346598),(536,9298023790596242014249),(538,8191327264457543041126),(539,7933005282983690838118),(540,3136315823438357200925),(545,105564458917952),(546,53332488200209),(547,140200484135007),(548,53330676514833),(553,8559861274430962884663),(555,1153061708111528038),(558,12396644407632368042000),(559,114912724066400),(560,114912455172192),(561,114912656949392),(562,1071982616738316390),(568,14647120165776485146642),(570,3837377677628765667349),(575,445906946349367316),(577,120960776315013),(583,127556637753446),(595,531481937547378767),(597,119311441764448),(600,119311441666144),(601,119311441272928),(603,119311307448416),(604,119311307055200),(606,119310501748832),(607,977398781112287329),(608,109958075785283),(609,1031441426146713702),(610,977398780306587745),(611,977397680794959969),(615,563007134804508737),(619,3006729),(622,1826971),(640,68725651382332),(641,2150173130585465956269840052797468),(642,743134073912107033),(644,121510733455456),(645,139103053766752),(646,1062975417483559014),(650,121510330736736),(651,139103053717600),(652,121510330343520),(653,139103053652064),(654,131407344443495),(655,139103053258848),(657,1153027619291472032),(660,8154442781860312612961),(661,9298154428527721807969),(662,21103604053775410826862534901933146118),(670,95043462222458291947203576251559880482925205348466692),(671,68726255288356),(673,12913153249393756520478),(674,68723839262767),(675,12913288357382577635358),(676,140202699612256),(677,140202699579488),(678,140202699120736),(680,4058752104115674095654),(681,1004422578033639521),(682,1144036915529629793),(683,141304291885153),(684,120960709206169),(685,999917329072070854),(686,92367500091446),(693,122610379333728),(694,122610379268192),(695,122610378874976),(696,141302211223648),(697,122609573568608),(698,4686022498754461663263),(699,121510598811744),(700,141302076547168),(701,141301808111712),(702,9445732885817342951520),(703,2089328375840758014932640925556742),(704,9445732885817342558304),(705,9445732885816805687392),(706,141304157175905),(707,9445723876418527690848),(713,495453136836763657),(714,990908476992716841),(716,4362313753),(717,3837233542096906035205),(718,10884146518071693852718),(725,212945636025510547506212257796),(726,17281546153912186219058232823268933636),(727,9335110973117842399401),(731,486444290798067753),(733,563009333559263261),(735,6979969072),(736,563009333559468092),(742,106113879187604),(743,56630150963241),(744,122607426191521),(745,131403519107230),(746,140200686117008),(747,1044953874295750788),(748,125908578640020),(752,486445391383535689),(753,495452590638030889),(755,106114550341789),(757,463924643527991334),(765,3726656680789190975524),(768,55530236706857),(770,9445881489759491457181),(771,106114751733918),(772,125908511531161),(774,106114550341785),(775,120960574455940),(779,35667149065321336745353286),(780,3837377677628564643910),(781,68727664812117),(791,14765719765),(793,68726658211932),(795,15053106174029839581250),(802,563017030409297997),(805,105561505398844),(813,172881389083390622154782520503118493630470),(817,35738288988189),(818,1613989),(819,13503584176538450182190),(820,572004985391734809),(822,60480119349285),(823,172880391391568124506847047286924408569860),(824,139654017663150),(826,572025876515373116),(827,2576059158259454348799028551008260),(833,60480387555345),(838,1159778962943530988709957474658654256957014020),(848,572010484829044758),(863,563017030140862524),(864,69827377725499),(868,69825297080375),(881,69826371108926),(882,531476438915391510),(888,141304359002208),(890,141304358510688),(891,141304224292960),(892,1139532208202743836),(894,9445872431976057217044),(895,69826370822199),(896,10219793473103403728900),(897,14905536726140376105006),(898,14499438098204019703812),(899,328780366661976081),(900,1825580282690812405835944039596036),(901,14647012050793696116740),(902,19607857388478132486783196225186349060),(903,14794766178158820032578),(904,14610172612439680614406),(905,15089733908562725355524),(906,15089787958356128956422),(909,3252489),(910,3350793),(911,139103590523037),(912,3219725),(913,69827377938511),(914,14351918195407746891782),(915,14462598659850004201478),(916,14757800630218742456338),(917,14794640053176776130566),(918,14499618279578013556770),(919,1315893708236805254329856215789287278739849222),(920,499958389288804420),(921,55531847360577),(923,3252503),(925,68916778564338535971889254),(926,2150187987981889525463080228667396),(928,166075907614470545595699802427886271692823),(929,572016533485404219),(930,968391031363125350),(932,3350817),(934,3252519),(936,3350823),(937,360328107062009881),(938,68725986992207),(940,3219773),(941,7248404553),(942,3350845),(943,1044953324540182630),(944,1157564200911495232),(945,1081351),(947,3219781),(948,3252549),(949,3318085),(952,3252551),(953,3285319),(955,147019596748406151595960239036282521747460),(956,14499618272979467206722),(957,14610298737421724516418),(958,572024230805069886),(959,57177356312581),(960,15053020595190753755202),(965,76473302901284455144685592),(966,3318111),(967,128657491853391),(969,1081423),(973,53332488224785),(974,13422854216),(976,11275370536),(977,17046732926),(978,563017030879158357),(979,15301902436),(982,10470064156),(984,436900846605951005),(985,2535576055789940859692507720024110),(986,14362378326),(987,12885983296),(989,531481385576554537),(991,14228160596),(993,463922444504809545),(995,64874877296671),(997,252568180981081323446043262992),(999,727947130257982405570657108008),(1000,1081398),(1001,7969961783585560551479),(1002,10201628696),(1004,255039224581520293042931761156),(1005,436900847075696665),(1006,16949563708187679802494784191038799876),(1007,16912515196),(1009,423386199433338905),(1011,8523792463),(1012,1040463),(1013,141304224292943),(1015,13489741903),(1016,21103888014939618212027504527107399686),(1028,64382089016960940734840968),(1031,292766965087789104),(1036,563005484933226516),(1047,1139539363417989148),(1052,68726456713257),(1059,549504032503906339),(1067,486445940870553617),(1073,1416263397510015110796392331549878649561858052),(1076,53332622811168),(1081,55617118570335098304102545),(1086,1081402),(1089,995363693007388700),(1098,130306423758996),(1101,68916741670850390498902153),(1106,15952378985548133978257422431836897286),(1111,7121298997547969519769),(1113,139648514039934),(1115,309514329150460072294183280646),(1117,486445941138989091),(1121,69822948237350),(1122,17281911249664150295023735497784786968),(1123,97318457376927),(1125,57181383295024),(1127,8560320691077555454084),(1129,57177356419108),(1140,486444291670220836),(1142,1031445275377049801),(1144,8560118005452407636017),(1146,12348334101),(1154,60479918178352),(1166,436879402505281556),(1169,3984965150914137309189),(1170,140204712886465),(1172,4362584124),(1173,15301681206),(1175,1031445275444158665),(1176,436899197472735261),(1177,53331481591837),(1178,47833118335007),(1179,468430992672481327),(1180,4353823461296977666073),(1182,56629010030633),(1183,8389099579),(1184,2150158270771006118228631549427716),(1185,12886466705),(1187,1582191373794258791636246970105860),(1188,125236872338649382153830038803065212108806),(1189,436884902144081945),(1190,8560320664682497744916),(1193,56628540129302),(1194,193140408490553001469529890820),(1195,68725181472797),(1196,35667370430758769427669033),(1197,139104060350621),(1198,1004372544080232558),(1199,292766963879616537),(1200,572010485164728352),(1203,140754468642973),(1204,1134975280180854832),(1205,2150158270771006118235229424582662),(1206,2190757759855970693670736626958342),(1207,436900842579345425),(1208,1031434826929193113),(1209,101715093749800),(1210,7859218300090709098632),(1211,990910679573102745),(1212,1157564200911634496),(1214,27204003916433218269806615),(1216,7248609359),(1217,16911933469),(1218,77378373727303969975492752),(1221,56631627382820),(1222,1031441426146468004),(1223,16118755594002768487900849653464219652),(1224,68727664844860),(1227,57177826205703),(1228,140754467790941),(1229,53330676416541),(1233,860276043876368432),(1235,68726255484988),(1236,16911966233),(1237,572024229395619902),(1238,1135008272509730940),(1239,9371810715761507786807),(1242,172883050740072379654446714704344276664326),(1244,140204713017537),(1245,572016533284118608),(1246,1062977070777934025),(1248,69822948237334),(1250,571991241563529258),(1254,138548733976700),(1255,69827377856572),(1256,486445940870610961),(1257,486445940870750225),(1259,59380540940324),(1260,9297987768399715377213),(1261,14352044320389790793794),(1264,8560248627436069265541),(1265,117111478493317),(1266,436900844995321877),(1267,1044961021926908037),(1271,76473007690320083976093829),(1272,3800484172986323378212),(1273,4612172464368527048740),(1274,7919296519),(1276,1139531659386617904),(1277,436889300727308313),(1278,554002134774620196),(1279,37782916828106975730958372),(1280,1044961021121560709),(1281,328785314464317460),(1282,14631002263),(1283,531457195314110505),(1284,966663),(1285,101553827599752209413570576),(1286,6174711875),(1288,328785314934104084),(1289,3579051196402905620505),(1290,4362567712),(1291,3837377681477190885412),(1292,454911396825079828),(1293,3837377677627759034388),(1294,1135035763589218428),(1295,6913040420),(1296,3726679198787327729689),(1298,752158315597078564),(1299,486444290798067748),(1301,1031430428882346045),(1302,454903698901245960),(1303,292768064666312729),(1304,2080887),(1306,53332488560672),(1307,463906499706937385),(1308,35738154770464),(1309,35738087776304),(1310,4362559543),(1311,50583374045204),(1313,436884902009765917),(1314,91817140273207),(1315,531460494117494822),(1317,237708971094752496350132379657),(1318,53330676359197),(1319,2150158270771006118232481115291654),(1320,69825901404230),(1321,6510092317),(1322,3579060193705750372372),(1324,436895898468065305),(1325,463926292795432998),(1326,47832917008406),(1327,47832917008409),(1328,752176461297090601),(1330,125905088127045),(1331,468427692459982856),(1332,1582191373794443236556237485244420),(1333,67626139820052),(1334,58830785101883),(1335,68726255263803),(1336,3837359656632314044433),(1337,990910129817329812),(1338,16980344941),(1339,106114214822036),(1340,563017030140657693),(1341,68725986779165),(1343,247711724743057416),(1345,391843405828882440),(1346,572025880072405054),(1347,531478088451285062),(1349,122060287959063),(1351,486445940870815792),(1352,531472590490353686),(1353,67626139820100),(1354,563000536661000252),(1358,119686534117683002794442758),(1359,995415928669397190),(1360,866596112242180292797012377630),(1361,531481937547378695),(1362,50583374045252),(1363,9298154428528259072029),(1364,1153027619291398207),(1365,1753207),(1366,495453140125294609),(1368,6510313551),(1370,17047216273),(1371,1947304454500553425822304321011718),(1372,1582186419313723367543556622385158),(1373,900812291498090536),(1374,7969714099905612546069),(1376,10256772556582583205911),(1377,572010484829167686),(1378,1044961018973954181),(1379,21103644603738431148913084906686513158),(1380,69827377856604),(1381,65289410679062857581273236),(1383,140203706007647),(1386,531472588476825625),(1387,10469515325),(1390,69825901404198),(1391,8389140539),(1392,59380607877185),(1393,3763523139640452431888),(1394,468404600568045576),(1398,414377899861417989),(1399,1582191373794258791633498526580740),(1400,129757741752453),(1401,486445937112391697),(1402,382846103252606981),(1404,2576059158259343650326785458044932),(1405,35738289135657),(1406,130299107868720),(1407,21103969149527676949783973099494047750),(1408,262472608100405034160608231430),(1409,727940178934492593807220350984),(1410,55531042054180),(1412,1139531658983768112),(1413,69822679736361),(1414,1053962173263904832),(1415,50583239335955),(1416,57177356402696),(1417,468396903650959368),(1418,3984766958441309904913),(1419,382836206641291283),(1420,463903199762612259),(1421,12961311734124079252163651856108781572),(1422,328789163828871193),(1423,436871705521192977),(1424,2576128492272046993798200480104454),(1425,128657491853370),(1426,4353895527687310065702),(1427,3763460089245669244944),(1428,69827176489022),(1429,896273505820680260),(1431,2576128492272047016320048250077190),(1432,831924723608161131886698168329),(1433,123314344747336099095494722),(1436,68727664771149),(1438,1582208708279871308746537518120969),(1439,69825901084731),(1440,127558718398597),(1441,572010484828979259),(1442,436895898602283033),(1443,128657491853366),(1444,468429893160902705),(1445,486445941139456041),(1446,2535558717374950363343860764254236),(1447,118479416146543790589607942),(1448,1677885447),(1449,1053962173263609884),(1450,436896998315237401),(1451,101166076862597),(1454,1053962173800874068),(1455,139103993372892),(1457,572022027821768727),(1458,572015983528288304),(1459,53332421550100),(1460,58830852235300),(1461,69827176489054),(1462,1053962173263708200),(1463,14610312254268725903426),(1465,436899747496984607),(1466,6571802804619064137118792552833028),(1467,6510207008),(1468,257510570782376071020819980296),(1469,141574248110181199457729880137267545161732),(1470,8389492795),(1471,69826907693103),(1472,68727664713805),(1474,468400752277348360),(1475,572022030372134943),(1476,8523792451),(1477,138546988892239),(1478,60480388137001),(1479,1926992330709070757955680631570436),(1480,1947304459941199242945950717706246),(1481,572024230804463647),(1482,136127071398036826470888273034426607255556),(1483,25692736069540179337207812),(1484,572010485097603098),(1485,52232909922324),(1486,495233748711197223085636001940),(1487,26391030841352),(1488,53332622876749),(1491,292766965087723561),(1492,1024059),(1493,797194311400996900),(1494,5704802324),(1495,105784551419031454325391380),(1496,3837251568591855493145),(1497,11342749750),(1498,409874299294556180),(1499,138554371817693),(1500,184663529318678545),(1501,436879402505281544),(1503,118779396932022974044848134),(1505,572013781484757033),(1506,46734747738132),(1507,60480119676976),(1508,9298122851643283415063),(1509,58830852235305),(1511,2190757757739575665019350268755984),(1512,35738288988192),(1513,53331616079897),(1515,382823562593116179),(1516,549504032302604307),(1517,973052306676266550019525984292),(1518,386269332112014665571836854288),(1519,531457195313979414),(1520,628911625031406149845175746576),(1521,16912449601),(1522,807172572763133262769930436646),(1524,11274821639),(1525,16912449655),(1526,4686022466316049661978),(1528,48851238468250528386815992754096848904),(1529,3837377677625947004933),(1531,250093812170447533423001124868),(1532,101166411595804),(1533,531457195313979417),(1534,486447590608248900),(1535,1153027618216861745),(1536,148635831811342344),(1537,499956736397221924),(1538,207996898847158477818741964804),(1539,572010484828954679),(1540,549504033175199826),(1541,109961162588188),(1542,125906430623877),(1544,3984965149814021595204),(1545,563007134804754473),(1546,144295842330118957532808900163662967341062),(1547,572024230268117079),(1549,463926291318890537),(1550,9777152703221035737092),(1551,56631627276329),(1552,38387305919409498479984711),(1553,184665178854596613),(1555,117655663714311),(1557,8523358237),(1558,215510050996295),(1559,212947450041573385342862540804),(1560,436884902144081951),(1561,436884902009823263),(1562,16912441398),(1564,125907034775700),(1565,1139541013222342714),(1566,454903698901245977),(1567,92919000678428),(1568,141574580437425411345925012702853777719300),(1569,9445602261633785397393),(1570,572017632325853267),(1572,436884902143926297),(1573,140754468692181),(1574,495449290224042025),(1575,35667370430758769427931209),(1578,572022031244836955),(1580,2150175607069896720337866078683142),(1581,67103352950386161659338793),(1582,3837377674879584247878),(1583,2576170576490284032236265043787782),(1584,21103583761458660083450233115375697926),(1585,4381456084685895995382613198315558),(1586,106113879220377),(1587,531476438915391558),(1588,10268876858),(1589,2576158201925594456900828844392454),(1590,118761685827736),(1591,53332622778400),(1592,68723839320112),(1593,887268507200036962),(1594,118761551593625),(1595,68726725304412),(1597,463918595744276488),(1598,463918595274252305),(1599,572016533216960585),(1600,8560118005452541960325),(1601,314470320990737138909272211462),(1602,8389484604),(1604,4612172464368527310916),(1605,4612172464368527114300),(1606,454903697760395289),(1607,14967029911),(1608,436884902009708561),(1609,144295842289536806560234485352461299482630),(1610,68725584134173),(1611,68725987041340),(1612,21103887980270949476648556491102617606),(1613,118780098020886115820675078),(1614,973046562987099060803037364230),(1615,3800421139085892444185),(1617,463918594066268185),(1618,127558718357541),(1619,14462814860124271362078),(1620,9445602264933327044641),(1621,53332622319625),(1622,860218),(1623,59380607361033),(1626,35666890761363059643064389),(1627,1144015471428968574),(1628,1153061708312879279),(1630,2150185509078721673959301611405318),(1631,59380540940329),(1632,572010485097562141),(1633,4686004476659773489190),(1634,53332622934089),(1635,572010485097168925),(1636,3837377681477190918164),(1637,3984965149813551693844),(1638,68726658211900),(1642,549473243359322138),(1643,139649319379070),(1644,572013784035156041),(1647,15053110669932885622814),(1648,7951019038277249810684646955024390),(1649,68726389776420),(1650,8634067138275356352716),(1651,69825901060151),(1652,116561118134321),(1653,120960574849181),(1655,139649319477374),(1656,8523849788),(1657,68916741670833345115881609),(1660,2535524053240387856300673834663942),(1661,125354325606428),(1662,680108420758151238),(1663,572025880072536158),(1664,3837359656632313913361),(1665,1026890540740255807),(1667,125906430664837),(1669,138554506059980),(1670,9335106465120168443968),(1671,68727664844892),(1672,140754468823269),(1674,60480119676975),(1675,97314027667536),(1676,495452589698654230),(1678,65289890294408774029615249),(1679,130300517253180),(1680,463918594066292761),(1681,1031443076219478164),(1682,1144042962843959422),(1683,8032074386990134681119709544562694),(1684,212949262803023434589264822288),(1687,572024230804963375),(1688,3984965149813551734804),(1689,486444290798067732),(1690,1031445275242299525),(1691,55531042054185),(1693,77681601432501592968593449),(1694,4686004479408149856347),(1695,1139539363417989174),(1696,17181941965),(1697,972894630990553221),(1698,563007134804508708),(1700,572025878663061566),(1701,807168341448950607077274099729),(1702,14462679743887837822992),(1703,54429986775078),(1705,671105071203450965),(1706,60480388079689),(1707,35738289143849),(1708,68723839320105),(1709,34636696854536),(1710,531454995149824019),(1711,76473192162263870943240276),(1712,9372085521654668328988),(1713,68726255222843),(1716,531454995149791251),(1717,122060220710935),(1718,3984965149813551734820),(1720,8389304349),(1721,999917329072046233),(1722,292185285143130405016711774231),(1725,106114214690853),(1726,463904850170945558),(1727,76170775933593878190686236),(1729,436884901942714397),(1730,69827377766429),(1731,101166076895316),(1732,463922444504834121),(1734,14647039066893768007684),(1735,572013783833829398),(1736,309508586679029926511235260422),(1737,8523849820),(1738,1148557007496159389),(1740,1053968221517553861),(1742,1053962173935091798),(1743,9372085528807870210174),(1745,1139539913710534820),(1746,138549539078184),(1748,43985364631620),(1749,139648178249752),(1751,495449290224181289),(1752,905319193217540233),(1753,20937592543552548705730212672303054852),(1754,1053967671761666148),(1755,35738154885167),(1758,3837377684775725506565),(1759,121502545199136),(1760,1053962173263577112),(1761,53330676531229),(1763,11274821672),(1764,4353854987594686259231),(1765,119686534126683053747314694),(1766,10469515292),(1768,117108190126104),(1769,64877494984711),(1770,76776124651994073097543806),(1772,119686017473725005375406096),(1773,963840147165290563),(1774,1144040211782770814),(1775,468429892825489444),(1776,117659086921814),(1777,116559575294036),(1778,1947304460244021115257156656103430),(1781,572022030372397118),(1782,53332622581777),(1783,35736879628317),(1784,84024698282157930170220562),(1785,21103887980272460892195515005181083654),(1786,531485783086260271),(1787,8412688192242479046804),(1788,8523358271),(1789,101166412365957),(1790,2576175538224595779991507235373062),(1791,15369281590),(1792,15369281576),(1793,17282033001073361610727133560252383248),(1794,314472437127551913359810486310),(1795,116559575195732),(1796,5755956143887875383324),(1797,5354813648654648176182131672875017),(1800,549504032302620757),(1801,1416244338872533471694243988161708111012429830),(1802,53332018831392),(1803,17181941853),(1805,531475889428029510),(1806,382828510462550021),(1808,3837377678728411848740),(1810,2760969),(1811,138548465336348),(1812,92919806754840),(1813,4161200135),(1814,4362584096),(1815,53330676531225),(1818,57179973951495),(1819,571991241563529251),(1820,90720178602012),(1821,8389435451),(1822,6913040425),(1823,68725584339004),(1824,531483586881970246),(1825,531485236149411907),(1827,454910297112158237),(1829,60480119676993),(1831,15052975561944064507934),(1832,3800358068347996520473),(1834,59380608049219),(1835,10847144907794861588519),(1837,1053962173263970376),(1838,237708971094869580593655521284),(1839,9866295829585907323077916081015823115552981106728),(1840,1134976933407760447),(1841,68725584339012),(1842,4362584093),(1843,125357211492416),(1844,68725181620284),(1845,8389361724),(1847,51682885673030),(1848,138553767493696),(1850,68726859563056),(1853,138546787131455),(1855,9298154421375527026716),(1856,16913006653),(1857,56628808589347),(1858,14631051419),(1859,50583642480660),(1860,68726255222825),(1861,35738087776297),(1862,1026875694984388649),(1864,17946687568739808141420639915704778758),(1866,116558232453148),(1868,8389361693),(1869,2150158270771006118236879430336518),(1872,2393539760490063061418906965188614),(1873,4353868498392762802198),(1874,563014831184691259),(1875,7969961783589318647863),(1876,468396903785177096),(1878,71637488915333850774798436),(1879,16949360856853033301863918540675104772),(1880,1139531660460294208),(1882,13540234422471194910724),(1883,8389402653),(1884,4612172464368527310884),(1888,69825968513071),(1890,117110337732741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482593 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b423f9c4e11561 0x152c37347f78a2e 0x18ac3f789808ff7 0x1e3a3f5c7eb0d9e) (w 0x1fbe3688d410a16 0x12ec25b8bd31019 0x260048486902b 0x20a63f58bd31131)) (q (w 0x20a441ac6f10fed 0x145a414c8fb101a 0x10ec24284e10ac2 0x226440a80f3087e) (w 0x39ba414c8290fd6 0x1e3a426c43f087a 0xcec1f4854f0742 0x213403d8235093e))) (q (q (w 0x234043879300c6 0xfe41fb83ef011e 0x238c05e880d11f6 0xcee3f588991052) (w 0x212c168890511dd 0x1e3e42688e68743 0x2f4406833b096a 0x1fac44c882911c6)) (q (w 0x1fac0b088988677 0x226407d80ec9053 0xcec41488e30fd6 0x21be28b848490a7) (w 0x20a447188150011 0xcec42987eb1132 0x5dc0ae83a08013 0x2264220843b0012)))) (q (q (q (w 0xb2c2df40098fd6 0x18ac3ad433b8bfa 0x17dc30c43a18d9e 0x23422dfc43d0876) (w 0x1d821d0c0090742 0x2446883a10676 0xcee2f280098fd2 0x1a9421f843d0c2d)) (q (w 0xcee00488e70676 0x129a1d0c84d11c5 0x129e004868f0d12 0x26e230bc5ed0011) (w 0x2dac33e88fb0c56 0x2421f84410876 0x22644258617094e 0x129c2e78008894f))) (q (q (w 0xa43c944a79096 0xbcc075817b05c2 0x6a40e0880d105a 0x129c3f98b7717a6) (w 0x185e0778a768b9f 0x13cc5584619841e 0x3ec07a88e317ba 0x234043820f14ee)) (q (w 0xfe41fb83ef011e 0x1e4c2e78899094e 0x1fbc31286e6894f 0xcec47d89b90a96) (w 0xcee3f484a70dee 0x10ec2f282cb0d09 0x2419d88990882 0x1604064857c8013))))) (q (q (q (q (w 0xcee11a855a8193 0x1aac253c6970db9 0x156e47b843f0882 0x26f22bec72311f5) (w 0x3cc03645cf82ba 0xfa41f18211042a 0x130c1d182b31a46 0x17f4468406d896e)) (q (w 0x17942ed806d07d3 0x1a242f888ee8d13 0x10ec320867c8d13 0x1a2400488f70882) (w 0x1b60ae806c8d13 0x10ec1e78a650cf9 0x844391c441087a 0x1d6c41c884a8eb7))) (q (q (w 0x23dc2a5857c8eb7 0x18e42f8867c8afb 0x2447b84410876 0xf3c1d183e88ec3) (w 0x10ec1c283a311a2 0x33ac41643e9887a 0x10ec2b084e109f2 0x2447b8689087e)) (q (w 0x1d8447743e987d2 0x219a1f4c3e9087f 0x1d5447146898d3a 0x1e4e00488f707d2) (w 0x1d6a391c5fd0e45 0x10ec2df826f0bfa 0xfbc047808d010e 0x2447b83f907ee)))) (q (q (q (w 0x127a2dfc3e911c6 0x8644b8475b846a 0x179462d85cb1096 0x9bc220843d0eb6) (w 0x2f440684bd0ec2 0x238c426807b0a96 0x2341f783f707d2 0x219c1fc8087011e)) (q (w 0x16fc46887930df6 0x1bee34488990012 0x1bd43adcb8b11f5 0x2434487930df6) (w 0xe861f483a08d13 0x12c437dc54b093d 0x238c00488f70eaa 0xe8403d823507d2))) (q (q (w 0x23c04683ef07ee 0x23ea03dc3f9010e 0x1ee004807b0ab6 0x1c8a1d0c69d0fcd) (w 0x156e03d88d10422 0x2447b843b1071 0x23442ad884b0c06 0x12c41f1407b80f6)) (q (w 0x153437643e3846a 0x1ec21f443b8696 0x11840f4800c80f7 0xe8437588fa887f) (w 0x172a1d0c68910ce 0x1d6a2a6c5ed044a 0x2421f83a10baa 0x12c403d86990d12)))))) (q (q (q (q (q (w 0x95c15180d28743 0x844305897101a7 0x203442582f300d6 0x1ec1f488e3017a) (w 0x9bc2a683a11132 0x110421e88670ec2 0xfbc047808d010e 0x1ec34c83f907ee)) (q (w 0x21c2df88d0810f 0x1ec34c80090afa 0x1e4c1f488e30f1e 0x1ee0ff82e08013) (w 0x1dc43bc83b71c81 0x21e00487970f2a 0xaec342408d8a8e 0x119c21c408f8cbe))) (q (q (w 0xa8e23083e484df 0xe86586800b01d9 0x231a1f2c2c71639 0x154571409d813a) (w 0x2e1c22a83cf07ae 0x17f442443e996fe 0xfde004894887df 0x29a21fcc00912a9)) (q (w 0x2457c44398012 0x11060048b1a887b 0x1dea230c0090e21 0x24577454d8012) (w 0x15f600487248ab7 0x1c9a048c0090121 0x2439545bf8012 0x1a2600487148cbf)))) (q (q (q (w 0x1de2388c0090f01 0x2438747158012 0x1c8e00489da8e1f 0xd821fec00907f9) (w 0x245ed43618012 0x140e00485028e4b 0x2d3a393c00912d5 0x245ca472b8012)) (q (w 0x7de00481f68eab 0x2a723adc0091721 0x2432d47618012 0x1cbe004872e8cb7) (w 0x30523bcc0091881 0x241a1477b8012 0x1d0600487408687 0x251a3c0c0091925))) (q (q (w 0x24630478f8012 0x1f9e0048ce08f27 0x32f23f4c0091665 0x2469347eb8012) (w 0x1a36004868c8fdf 0x372a3f9c009156d 0x2455c480d8012 0xd060048340902b)) (q (w 0x317a414c00917ed 0x246f2482d8012 0x4600480109097 0x33e2426c0091a51) (w 0x2470948538012 0x22060048b3c90cf 0x1f62444c0091cbd 0x244a047d98012))))) (q (q (q (q (w 0x18de0048636911b 0x2dea44cc009116d 0x240e148a18012 0x22b60048d908387) (w 0x66a458c009149d 0x240a3419b8012 0x22de00489b4828f 0x2dba45ec0091d35)) (q (w 0x2429e48bf8012 0x15fe004857e8a7b 0x2d32462c0091189 0x2419c48c78012) (w 0x7f600481fc8673 0x1eca2d6c0090b59 0x2408047b38012 0x1fc600487f08203))) (q (q (w 0x56a33bc0090ced 0x2412a415b8012 0x69e00481a684ab 0x1d6a004c0090825) (w 0x19540214413815a 0x2366385846091a3 0x126c026846f0a72 0xed422a8c7b0932)) (q (w 0x238e31e887091bb 0xa3c343841b0021 0x2e9c1ab83250492 0x462ff82c30612) (w 0x19fc46382a10335 0xc5c1af81830c82 0x106e60e805c8337 0x21dc37981ef0dcd)))) (q (q (q (w 0x217c2b289610a5e 0x34fc4418a530376 0x231e23986bd09c2 0xe5c472c7690a99) (w 0xd7c184885c91cf 0x23ae42f82cb038e 0x21c4104883f14ee 0x238c14748ef83fe)) (q (w 0xcc6d1830f00e2 0x12240238d3f1106 0x2c7443283a50492 0x1f442ff82c710ba) (w 0x1af42398a77107e 0xe14675403391d6 0x11cc41088830b4a 0x238c49581ff0d7a))) (q (q (w 0x3ec3e8488390e2 0x2194297833a91d7 0x231c51a856510da 0x16941c2848909c2) (w 0x21c4471892b13ae 0x231e47588ef0376 0x231c44188ef0065 0xce463882101f2)) (q (w 0x121a441c7730f31 0x3cc17881411136 0x3cc178813a9137 0x238e2858b5c918f) (w 0x2ca2475c6f90da1 0x152c37548ef8d56 0xadc162843891e7 0x80c7288ae5040e))))))) (q (q (q (q (q (q (w 0x238a47bc22500ae 0x238e37886d11a82 0x18e4361868f11d1 0x7640f480a291f3) (w 0x23f618c8a2e91f7 0x1842480c235153d 0x67c3df490b846a 0x24561778d86921f)) (q (w 0x10a48bc3251861 0x98c3934919877e 0x331c32d82cd10ce 0x24cc31e8b8716fe) (w 0x1944207852890cf 0x24944dc8d411237 0x241c43389091257 0x17c43f088b51752))) (q (q (w 0x21aa433c1591206 0x2274433892d8d3a 0x219e4088a530376 0xce442786070a45) (w 0x17c445a831f0696 0x194431286e91277 0x24244dc8d4110d6 0x25060e281a91206)) (q (w 0x40c1158471108d 0x2ca417383390a66 0xcdc3648c071382 0x244230874f10d6) (w 0x7144a086b716fe 0x241c3f088b50366 0x8fc44e892d1752 0xce648185f11022)))) (q (q (q (w 0x1ca43a788470455 0xb1c166865f0122 0xb9c29981030cb6 0x1b2460389c11652) (w 0x2e1c35b863d066e 0x22d443585f116fe 0x24ea238c92d0fc2 0x1bb443585d503be)) (q (w 0x15a4312852f08b6 0x350427086510aca 0x11c448489251372 0x22745d489070672) (w 0x20444338831047e 0x2fc2ea43399206 0x76c075860506de 0x24ac48340bf85e2))) (q (q (w 0x242405f8ba91212 0x52c32d40bf8672 0xcdc585818b0606 0x1a5c35b85f10c7a) (w 0x213c43582c7061e 0x240c3f088b51c0e 0x2614125813688e3 0xdbc1528ab505b6)) (q (w 0x76c0758c6506ea 0x2fc36b84711062 0x4205fc33905e2 0x18f4703884f0412) (w 0x7046f783268023 0xce405f889d0022 0x28f443540119206 0xf3418040bf913a))))) (q (q (q (q (w 0x16943438caf002e 0x18f410482c70492 0xdbc0ec86068497 0x92a180c2ef06da) (w 0xc04427824b8be2 0x5240a5888c864f 0x240c008824a8293 0x13543c685428673)) (q (w 0x1adc3e783030e9e 0x11c66f18d86879b 0xa6c59f83cd0dc1 0x20c41878a5f17f6) (w 0x1a5c703881108e2 0xbbc18f89090d6e 0xf36193884f10d6 0x175430381e906e9))) (q (q (w 0xbbc1e684d58696 0x2fc1938339109e 0x1f9a008c9030022 0x5c34783970ece) (w 0x169422a845108b6 0x2c2c34382491696 0x8242f8863d0496 0x1dac3d740bf858e)) (q (w 0x114400b8667072e 0x300c5e585a508aa 0x92c343867f0492 0xb1c10485f10c7a) (w 0xce605f8327983e 0x26a008c0111109 0x1b321e6c2190766 0x10a400646058a36)))) (q (q (q (w 0x2943ec44298b02 0x142c28d8b5c8e53 0x1e3668387be8ed7 0x22123e7ca3d1109) (w 0x1f3c43548679752 0x7fc31583bc8f9f 0x86432a82410cfe 0x131c0ae826507a2)) (q (w 0x57424742658bfe 0xef60088237097e 0x20e431586cf120d 0x12d446a84550d0e) (w 0xb1c2ff83bd04ca 0x381c26342658022 0x9944278211121e 0x8543df42658022))) (q (q (w 0xefc0ae83d90b66 0xf66178878c877b 0x131c495c7cf113a 0x4413283bd046a) (w 0xbbc478868684cb 0x233c0138ae1113a 0x73c2d983c308aa 0x9e108850d0c56)) (q (w 0x9c1dec90f11a9 0x144c36840278422 0x9c2fe83bc91e3 0xfaa013c0110422) (w 0x9221dec09914c2 0xfae02383db194a 0xfac1f683a70f7d 0x19fc2258655077a)))))) (q (q (q (q (q (w 0x18ac2ff815d0d0e 0xef454788d4877b 0x99400886cf0c56 0x9c42785ff058e) (w 0x9961638a8e804f 0x241a1dec6410bfe 0x9e01383eb90ce 0x2d741f6c50b0da1)) (q (w 0x146c00886cf0c9a 0x9c23dfc0270da2 0x1efc48382718c82 0x193447147bf9062) (w 0x2212471c0110d9e 0xc6c32086c50d62 0x238c483490f9062 0x9c3df8909121e))) (q (q (w 0xfac0ac88ea8f7f 0x2d72013c0270f7e 0x9c3688d4107be 0x241c00886cf0c9a) (w 0x2cfc48447bf90ce 0x221418f80270f7e 0x2ca419b886a8f7f 0x147437689090d6e)) (q (w 0x9c3df836d110a 0x1b3c3268b5d09b2 0x219c48386d11a82 0x64417247bf8022) (w 0x8942b2896d031e 0xbbc427886b058e 0xf6440881bb0f7e 0x2d7426488f11062)))) (q (q (q (w 0x1384315864d0ed6 0x241c3688d410d9e 0x443f088b510ce 0x20c23dfc0270bca) (w 0x1dac5ae88f11336 0x1b446a086cf0c9a 0x1efc44e8ce90022 0x219e0cd8c708023)) (q (w 0x22746748011120e 0x22d401385e50f7e 0x12412440118fc2 0x145c366402785a6) (w 0x38c06d88288093 0x81444648e38b3e 0x11a423580e308ea 0x1c42475c4790902))) (q (q (w 0x11e438984eb09fa 0x1a4c2c6801b01b6 0x167c69885a517fa 0x3ae2478c5f70716) (w 0x22cc170490f80f6 0x22a4496c2ef19de 0x24ee66b881d017a 0x97a4a0ceb1124d)) (q (w 0x13cc4a0425f8be2 0x37c24084e109fe 0x207405e893b107a 0x2ad40f6493b99ae) (w 0x37c27f881883db 0x2f4454892d107a 0xf9a40cccd7103a 0x23411a804702ee))))) (q (q (q (q (w 0x244c09785650896 0x6ec52c81ab16ce 0x20f406f8a5509e6 0x249c37b892d0be2) (w 0x21dc4668a311032 0x335c40e80bd1152 0xe2c4708391070a 0x35ac094408d9276)) (q (w 0xf9e29481bb09b2 0x12c41f1856d093d 0x32021f1c23507ce 0x29dc3d1802301a6) (w 0x11cc1f189d703fe 0x18ac6a0838505de 0x37c51f89130d9e 0x1b44270892d107a))) (q (q (w 0x23449d838b11c2 0x335c40e80bd1152 0x1684102868c81a7 0x20a406985db02ee) (w 0x1fe45878e8708f6 0x23841ca8391119a 0x1b3c315893b0716 0x37c04686d109c2)) (q (w 0x2f4454892d107a 0x249a046ccd7103a 0x142a046c08d1032 0x13846928a3f03fa) (w 0x1b3c3688d410c9a 0x37c49088cd0ff2 0x34c6b8892681a7 0x2f4454892d107a)))) (q (q (q (w 0x7f21f1ccd7103a 0x255c49386f714aa 0x2f445488cd0ff2 0x20f444883e301be) (w 0x22a443b808d125a 0x23666b881d017a 0xbbc6778ec50f45 0x21dc51e889087c7)) (q (w 0x23448483e31152 0xf8e2898dd4811b 0x2f145b3891d06c1 0x22321f3c46b01b2) (w 0x1fa42b28e150a6a 0xf9c3c787130366 0x4521f3c221043a 0x19fc5dd812b01b2))) (q (q (w 0x2da431682390476 0x156c1f383fb07ea 0x8e610e85ff17e6 0x16fa11dc0511d51) (w 0x9021f3c439193a 0xfd611085f9057e 0x36f22b6c60d0281 0x11fe071839508fe)) (q (w 0x20664598c0d0f45 0x118421c877104d5 0x1a02135c10b020e 0xb1c728492d8cce) (w 0x250617c88209277 0x19644a2c70f0f31 0x1b2437f8a5f0a86 0x4aa4a3cbfb066e)))))))) (q (q (q (q (q (q (q (w 0x1002209c1290826 0x14dc6f6494981f6 0x254640a8c6e929f 0x3314641841d07ad) (w 0x1084343495588aa 0xee42b0876f0e2a 0x1ad435984951602 0x376c4d5894f0d22)) (q (w 0x255e0418537091a 0x159a05ac0b50ac1 0xa12055c0a90156 0x1c2c0f981f9063a) (w 0x1d743c88507071a 0x1074388870f0a9a 0x6fc0e480a907ae 0x301c4ab894f1956))) (q (q (w 0x2642ed810d1a92 0x159c10c86550766 0x12542e18b010ac2 0x43c173829f0d22) (w 0x376c37186b314ba 0x26ac35a8e2b091a 0x8aa054c5370d3a 0xf5c44080590006)) (q (w 0x20b438b874f083a 0x2a42be80910f96 0x26458085db0ac2 0x86414f83b30b86) (w 0x1acc32a82e7092a 0x43c08686910d6a 0x376c52e89ab0dc6 0x14dc246869d1c56)))) (q (q (q (w 0x381c408400394be 0x1ac25d814080b3 0x7e661f88028153 0x17946c782e3014d) (w 0x305a142c0030a6e 0x3812171c68f0b7a 0xb8c24a441d9aea 0xbaa283c5370d26)) (q (w 0xc74146441d883a 0x1fc464184210846 0x8ac72b81f3059e 0x376c35e8337065a) (w 0x1d64593846d091a 0x25bc048874f0e56 0x176c19e833f1ba6 0x1a4460b86550132))) (q (q (w 0xbac10c8285092e 0x1a7424d83b30006 0x255218ec5370216 0x2642ed831d00ae) (w 0x2c9c10c8c170caa 0xbac348846d0766 0x374c24b849b12de 0x123434e810b1bb6)) (q (w 0xc19e833f0a6e 0x10841674099850a 0xcfc348882d0f96 0x12346ed8003067a) (w 0xc7629b869d1ba6 0x12346ed87f112a1 0x2052211c5371ba6 0x2c04434856109ee))))) (q (q (q (q (w 0x3114236c6591906 0x108c59387cb150e 0x14dc6e9848d1bb6 0x2d605a85648847) (w 0x32b20cfc213033d 0x11b2109c003066e 0x31a453b446d950e 0x176e420880310f2)) (q (w 0x25cc40282ef0ffd 0x116c2708b088e2f 0x14dc211894f016a 0xc19e833f065a) (w 0x1a741098099050a 0x84e07d89ee8133 0x13d440181c515fd 0x223c1b782f109ca))) (q (q (w 0xcdc196831f10f2 0x376c04c8003067e 0x6a434e8dd3091a 0xb3c32c853718de) (w 0x2642ab80030db2 0x253c18e42858dae 0x115460b86850cfa 0xa161428cd90bfa)) (q (w 0x107218ec2f1115d 0x2c9c28385b90b86 0x11b420ec33d067e 0x12346ed8285065a) (w 0xcf405a85650376 0xcfc29b869d1ba6 0x33fc44744238006 0xc19b85370846)))) (q (q (q (w 0x223a211c69d0132 0xc19b842309f2 0x2efc11544238132 0x188430a828903e6) (w 0x1dbc3ba87150ea2 0xbac23785c30772 0x15320f9cdd3092e 0x18741dc846d8ee2)) (q (w 0x1244171c69505c6 0x253c27a84e503e6 0xcf420e80b50156 0x12346ed86ab050a) (w 0x1a7429b8cff0006 0x7ce21888248157 0x21fc25d8d4310f9 0x1a8220ec823110a))) (q (q (w 0x1074401810b0156 0x2640018337111e 0x223a142c423050a 0xcdc04c8e6f0156) (w 0xe29b82850006 0x1c5204cc6d905c5 0xee460b876f0d66 0x20542b240998132)) (q (w 0x266455240ab816a 0x208a142c38b144e 0xb8e41d8cf10622 0x185a20ec4bd1595) (w 0x108e40f87ad1c72 0x68c5ce84bd0275 0x1eb2218c2e1069e 0x108c11b843101de)))))) (q (q (q (q (q (w 0x1bdc1b78375054a 0xc36b82f103ce 0x3824412443185c6 0x2d5c07644918862) (w 0x124440f82f31c72 0xb8e1718431104a 0x1ff408589c11045 0xc5c33a42e385c6)) (q (w 0x75c0514431865a 0x10641e7449183ca 0x12ac37d4507883e 0x185e26c85528b73) (w 0x187603584bd027d 0x1974594868f0b8d 0x51e71b81468b8f 0x171e34c85e50b8d))) (q (q (w 0x329a33ac68f0605 0x1a865e28b9b0e2a 0xfc236cc42f0da5 0xecc67e43f183fe) (w 0x36c40f282a3027e 0xe144c5413f8146 0xa8e1df809a83cb 0x18ba37dc6f10da1)) (q (w 0x1cc0a347518956 0x111c2b0407380ee 0x329a0a3c455189a 0x12643e187150212) (w 0x18ba084c3b51c36 0x1d6628b8447896e 0x29442cf83c50cf9 0x1fda1e2c5890cba)))) (q (q (q (w 0x10641eb475d8dee 0x9e40a04791883e 0x12f404b8067027e 0xcfc2a1413f88ce) (w 0x256213cc6dd0dbe 0x91a2a1c69d0bda 0x17dc50b4869856a 0x4c00d82449103)) (q (w 0x1ab4357854c8037 0x253e29787c2915f 0x167c5fe85890ccd 0x169c468867c92a3) (w 0xff43d745a78c56 0x170c57148d18cce 0x2cbc1eb83cf00a6 0x170e14f85f70e62))) (q (q (w 0x29da398c74d08c1 0x2dca4aac0f90cca 0x14bc62d49578366 0x147c37d4963814e) (w 0x39605e80e48df7 0x259607982f30151 0xc84362863f1159 0x147c368463f8d62)) (q (w 0x7400b812e915b 0x14ec0c94397872e 0x2e7a4b5c107030e 0xca46a7496f9c16) (w 0x22324b8c9370452 0x31643e5497b9c82 0x6d4195835c8f97 0x26061948df492ff))))) (q (q (q (q (w 0x121230fc61f1811 0x17c464549878956 0x3ec24349898c72 0x19c2b6498b874a) (w 0x251a033c2f101e6 0x28d22b6c6c90996 0x79c0a049478376 0x1d044e04993897a)) (q (w 0x6cc19f896a8e83 0x23cc21f85d492d7 0x4ca21fc4b10a96 0x8944b14133845e) (w 0xbaa4b1c5ff0cba 0x116434349958f1e 0x267635b84529333 0x5e40ca825b02ad))) (q (q (w 0x183c109802b02f6 0x3e4292895b112a 0x55e29280f90912 0x33aa0cac22f0499) (w 0x84c307495592aa 0x256e292871f01f2 0x2274238c2ef08e1 0x1c7c6888d5e933f)) (q (w 0xb1c465471f8da2 0x1efc37b84551197 0x268642786031206 0x153459087711a95) (w 0x138469e82cf198a 0x197431586430da6 0x313434386590cc2 0x242422a8697058e)))) (q (q (q (w 0x268438f86f30dee 0x1f844cf884f0c06 0x55e0ab889d116a 0x221238fc00310d5) (w 0x23fc43583331786 0x1bcc48486f70e3e 0x1c7c47f499f909e 0x267e4cf889c8e3f)) (q (w 0x15324d0c6430cf9 0x18c43218c2118aa 0x1a2419f8792934b 0x26ec33f80b708a2) (w 0xedc3ba8771134a 0x11c44cf49a58cba 0x3aba4cfc89d11aa 0x16943308451002e))) (q (q (w 0x22ec33f86870492 0xb1c10480bf0436 0x18f43f08471109e 0x1bcc48486f70be2) (w 0x7fc48a884e88e3 0x18f423889d7197e 0x1efc44e899f1206 0x1eda238c89d02ae)) (q (w 0x11c42928ceb074a 0xcc17888008f7f 0xc409403385f2 0x216a48ac81d05f3) (w 0x26c6490899f864e 0x243442887e5017d 0x255401989b10006 0x256c53987bf1b2a))))))) (q (q (q (q (q (q (w 0x1efe238852501f2 0x1d624d8c2cd13a1 0x21223dfc4710f7e 0x14940198955017e) (w 0x236c6ca88e10fae 0x1efc44b875d12b6 0x234a019c47102ae 0x13ac23c40bf844a)) (q (w 0x38dc0a4415788d2 0x11c618786b719aa 0x23aa3dfc4ab1d4d 0x18d42fb838b141a) (w 0x11a444646358c92 0x20fa469c47908d6 0x203c44748eb97f2 0x26ce271847892ab))) (q (q (w 0x26d613f827b13ad 0x16fa4dbc68919bd 0x159a0e4c1b50392 0x14cc62a49bd8996) (w 0x134c2668560937f 0x134e4de8568899b 0x23ae40082f311d5 0x26f640884ab1025)) (q (w 0xe6a4e1c4ab093d 0x218a4e3c37911ca 0x170c1c5838f0712 0x195432c84111056) (w 0x1b2437f81030432 0x2ca44b589c105ce 0x1adc34e88270f7a 0xe3e1718833066e)))) (q (q (q (w 0x8dc1c784230ff9 0x261421a438f9042 0x3428d8ab508c6 0x79c259858106de) (w 0x1c2a21ac6f705ea 0x134437c8aed108e 0x37cc2c1856d08c2 0x1a1c225844f08b2)) (q (w 0x17c41ba82b50c7a 0x2dfc37b83370d6e 0x1a745fd86c90a5e 0x3a9a268c9c10206) (w 0x3546bd456d8aee 0x13422bbcd33144e 0x18ac17786d50ada 0x20ac3df88310aee))) (q (q (w 0x1ff417382190822 0x1bfc2978655086a 0x209c3de86c9167e 0x20cc19b86d70d3a) (w 0xe3c37b882105c6 0xdd41a58606871f 0x14a40ec441186de 0x7a221ac60704b6)) (q (w 0x10d41b685d51236 0x1eb221ac2ef0822 0x10d4268ce391d8a 0xbbc49289b91a82) (w 0x20dc1c7883d0de6 0x38ec41d438f846e 0x1a321c7c837071e 0x10d62c4838b0722))))) (q (q (q (q (w 0xdba268c23709a1 0x15b617881e70dee 0x2ad40d182a50145 0x16ca2bbc36f06ea) (w 0x30e456285c38702 0x103432846d58422 0x24944dc84330df3 0x95c2e886ea908f)) (q (w 0x320401185d5055a 0x1b5416f884700be 0x1be2011c6f30822 0x1b540118a77041e) (w 0x8e4dc89250866 0x118202fca3511ad 0x254433f42ad8ee2 0x104631c8a8e85bf))) (q (q (w 0x42c113822911b9 0xed468086a51946 0x254c2c88438844f 0x8a611286a712b2) (w 0x174606c84fb1051 0x1a9e2c8821f1985 0x164410f877317c9 0x45e08b85ab0e72)) (q (w 0x87e69780b50b7d 0x2ce22d5c3371389 0x34f40c446d589ea 0xd1c20944e589ca) (w 0x13fc274888d01b2 0x12523b9cbf30c8a 0x26fc37186910132 0x140204cc537182e)))) (q (q (q (w 0x101c388450189ea 0x212c3448c950c6e 0x31c41648317190a 0x18de29c8dc8880f) (w 0x211e0f386f506e5 0x29b2425c5fd151d 0x2c0433e48638b1e 0x287428f8b5291bb)) (q (w 0x246c28d8e7e9237 0x204c05e88fe9237 0x256605e881692a3 0x1a224e2c00b0705) (w 0x1c9a4e4c53b14e2 0x3a1c587878f0726 0x88401d80df0356 0x26c48580928727))) (q (q (w 0x1f1c0c9490b8c4a 0x14ec19f818f030e 0x1543c88714830f 0x64e1dd8ae30ede) (w 0x1ac45be8c970e81 0x1b023a0c311066e 0x226a360c74109ea 0x1eea3a0c4b303ce)) (q (w 0x1cbc2c78b211842 0x116c22885370a76 0x14ee2f4865d08aa 0x171438a86371859) (w 0x1a3c34886b3105a 0x29c37186dd0446 0x116c22889bf0a76 0x29e2f4865d08aa)))))) (q (q (q (q (q (w 0xa6634382990cf9 0x200a2e2c5170da5 0x12dc497472f8286 0xe4454986448f23) (w 0x8540ae8a008c8b 0x142c28d8dc0925f 0xc36186863e9397 0x18fe3688d111395)) (q (w 0x275c2d0858d0a79 0x274639788048a7b 0x275637886f7103a 0x7fc17082090e2d) (w 0x276e4ea863f102e 0x2a941ca863d0a79 0x2da43dc880709c2 0x1a5c14285f11c42))) (q (q (w 0x1b444ea863f102e 0x385c51f428593aa 0x1cbc14289db01aa 0x2754368428593aa) (w 0x1adc19b8cd48a7b 0x83410285db0292 0x33243fe86130412 0x14f4270851f1396)) (q (w 0x201c0ff89db01aa 0x18fc40b85f10f72 0x1ffa29ec9d50e5e 0x26c0bb82190436) (w 0x275c405823507a2 0x1b3c31e88f10c4a 0x201c28f89cb0ffa 0x275431f88170f72)))) (q (q (q (w 0xa14409853d0da2 0x1fdc408428593aa 0xa1640089d5050a 0x904071821d0fb9) (w 0x1b9c409852f147e 0x16dc60f880b087e 0x1ee44038209058e 0xc0221fc8010be2)) (q (w 0x10fc3ff871709aa 0x9bc409443f86a2 0x1ba226ac6e70a96 0x1b3c36889cb0c4a) (w 0x14f64ea8285103a 0xb2c29e831f09a9 0x1ff4312843f100a 0x18ac27089cb1022))) (q (q (w 0x1b443fb86fb102e 0xa1440e863f0d9e 0x8d404d428593aa 0x1a2462e8710887f) (w 0x33040e544d595c6 0x2c84393874718de 0x2f1a29ec4550cbe 0x864143463f858e)) (q (w 0x2f0c11a88c30dbe 0xb3432d4287866e 0x2dfc5c38deb1932 0x29da37dc63d0be2) (w 0x1ffc6e887dd9c52 0x1ee44eac3391397 0x16924edc4731002 0x114421385ab04ea))))) (q (q (q (q (w 0x17c437d84ef0722 0x9d619b86a30c7a 0x114421382810b49 0x1bec13a84ef0722) (w 0xcdc351863d0be2 0x1ee440389db1022 0x1a1a13ac801050a 0x115453882d30326)) (q (w 0x26920c9c45509aa 0x16243518a51126e 0x201413a88028503 0x350429444d58e5e) (w 0x355440546fb8da2 0x1b9c32a87d5125e 0xa14367862b07be 0x35046888dc109b2))) (q (q (w 0x345c0cb49a58da2 0x131c2fe84550946 0x18ac3ea892f1016 0x34446e084d90d9e) (w 0x269448a86d11a82 0x200a0cbc2851002 0x20740cb865d0dfe 0x1f20cbc801134a)) (q (w 0x275203ec5e702a6 0x175403e86fb08e6 0x9d440e86e91972 0x200c40082850f72) (w 0x35046e086cf0c4a 0x9d440e407d8faa 0x200c03e81538de6 0x135440e407d902e)))) (q (q (q (w 0x65c12d4275924a 0x3a9a0cbc50f0d9e 0x2ca43ea892f098e 0x205c35b8337122a) (w 0x1bcc0a9881d1b56 0xa142878803032e 0x32bc29e41539002 0xf3c1ea8659070e)) (q (w 0xecc37f8b7f170e 0x84c40884c718da 0x202c2fe84550faa 0x100c14287b9100e) (w 0x65e40086d30c56 0x2ca40ae8235078d 0x103c35b8337032e 0x200448a8dab103a))) (q (q (w 0x9d440b8803050a 0x54e1a88153124a 0x9d440b864d0f15 0x1f4a0cbc1530da6) (w 0x2ca43ea892f098e 0xcdc35b8285122a 0x19344dc881d1006 0x20040a9807d1b82)) (q (w 0x9d457887d484eb 0x54c03e8dc10c9a 0x16d410a87d484eb 0x1f413a864f085a) (w 0x2e3203ec153032e 0xecc63641538c56 0x1a742f682250b96 0x6c6b48c2e832f))))))))) (q (q (q (q (q (q (q (q (w 0x131c278847b0786 0x9d63dc88071022 0x6c6b4870101cd 0xa0c13f824081cf) (w 0x9fe34786c718ee 0x3e424483ab0fa9 0x9fc27084f90ffa 0x205c246819704ea)) (q (w 0x172c2c886930bc6 0x1a742f68543044a 0x1ff20cbc07d1036 0x9d627084f919d6) (w 0xe8c13a864118ed 0x27943858dd884eb 0x1afc2b280b50036 0x9d440884f108f6))) (q (q (w 0x15fc08684931016 0x1ee440381971026 0x1a3c2f1881706a2 0x6342e585910d26) (w 0x150c49e822505d6 0x1a742f6807d1036 0xe6420f8c76832f 0x6c6b487130eda)) (q (w 0x1ee4403847b08f2 0x9d61e1869d0d26 0x43444688bd06c9 0x13ec38a876f076e) (w 0x201c1e1827509d2 0x9d634e82eb0f72 0x91c14b82c50e4d 0x37c4065847d0792)))) (q (q (q (w 0x13a427d87150e6a 0x24f411282eb031a 0x32e1da869d0bda 0x11ec00d8d690e19) (w 0x17b411283b50196 0x9d440540cb8d3a 0x1a4c3dc88070196 0xbac0c6858f0b22)) (q (w 0x1a742f6893d044a 0x117434487888197 0x105c05b829704eb 0x190463b867d0cfe) (w 0x207205bc7b90786 0x26f42dc8c5b12ba 0x2dc40583b51026 0xecc0cb80cb1022))) (q (q (w 0x24f417585cb031a 0x206c2f185430d1e 0x8942f6869d00fa 0x201451b8802816f) (w 0xa5c21c40b7816e 0x48c090801b16f2 0x39441b28c2e8197 0xbac08582c70243)) (q (w 0x8942f6869d1aba 0x172c2c887ed1182 0x150c11285ed0d3a 0xd941144123983e) (w 0x8944b88e430476 0x6c58f419785a2 0x1dbc3ba87050d12 0x48e09180b684ff))))) (q (q (q (q (w 0x11ec5e284eb06c1 0x24ea141c0df1772 0x258c47043c7844a 0xfc46b85b90956) (w 0xf1e28b83c70f22 0xedc08382bf0559 0x254c2c8803d0242 0x357472185430b96)) (q (w 0x17b4112823b0d3a 0x233c0078228807b 0x80c01a82bf03fe 0xf472183c31ca2) (w 0x48c11b869d078e 0x17b405b82250476 0xf447b89528247 0x23242f680b7044a))) (q (q (w 0x13b436141238246 0xf5c227867b0e4e 0xafc3ad8229003e 0x394410180cb025e) (w 0x1a3c2c8858f00ae 0x8ec01e8039020e 0x254c7218543127a 0x8942f6869d032e)) (q (w 0xeda00fc0b70246 0x48414b827f11ee 0x24f401c81070b22 0x254c72185430b96) (w 0x8942f6869d1aba 0x7e05b8d21003e 0x12bc2528d23007d 0x7542e98cb8807b)))) (q (q (q (w 0xbc41b7836d0c1a 0xc8444540b78de6 0x178c00f80b71146 0x222a065c93d063e) (w 0x178c06589211786 0x324421087268197 0xc5c3628c970d8e 0xe434e8e430652)) (q (w 0x1a3c1128953031a 0x17b449e85430b1e 0x4862f180cb123e 0x319418e81ff1755) (w 0x20dc53d888a8247 0xc7c11285ed0246 0x247c49e801f1146 0x32e09085e30196))) (q (q (w 0xf640798af10c1d 0x1b140f984e10c56 0x1af435f8a790d8e 0x7fc0538cb68243) (w 0x390c16382410d0a 0x1f7a0cbc0b705e2 0x1a7417881971a0e 0x8944a98039003e)) (q (w 0x32c2f6893d063e 0x16d41d38034832f 0x8dc3db82150b62 0x7c090819702a6) (w 0x32c2a1868f0bda 0xdac02388688243 0x1c744b74197826e 0x1a141db845b0eea)))))) (q (q (q (q (q (w 0xb1c2a841d5989a 0x4862f682250242 0x752114caa10acd 0x172c00f811f0586) (w 0x17b409082250d3a 0x1c2c655846083ab 0xb4413fc365048e 0xca40ea810d0926)) (q (w 0xe40c685910242 0x390c2a185cb127a 0x8942f6869d12a6 0x63616985928243) (w 0xf2c4b78e251415 0xb1c2e5818d0d0a 0x47c11285ed0d3a 0x17b41a28121003e))) (q (q (w 0xc7c2b6401f844a 0x63619089ae8243 0x7563fe810b1065 0x440f384b9118d) (w 0x20d445342ad8dea 0x229a156c2ad113a 0x24f218ec9790dea 0xad463141218242)) (q (w 0xbc446f8847097a 0x79c09089111b12 0x3fc156852f0bda 0x1bb42a5869d05d6) (w 0x8944618ba9063a 0xc7c00f8655146e 0x2af40b74121927a 0x90412388b1008e)))) (q (q (q (w 0x1e427e816c82df 0x9040b788b10352 0x1a5435d82fd058e 0x225c2de84bd061e) (w 0x119c6c4861f1cde 0x484449889f021a 0x1bb429782ad0a96 0x7c32a85ed063a)) (q (w 0xc7c50488c3146e 0x89417580ff127a 0x249a0b6cba90d3a 0x5b40c6816f8ada) (w 0x24f418f82251186 0xc74456416d9752 0xab60c68825114e 0x24f45d4816d0242))) (q (q (w 0x5bc51b82251186 0x230c51b816d055a 0x2ea4112893d063e 0x7844b380808243) (w 0x249c41e86f71ac2 0x147c6ca808082db 0x2f2440d408183c2 0x152c0ea808102df)) (q (w 0x2060b6831d0dda 0x42c18e88f3113d 0x5b618f8805031a 0x15bc1b882b50011) (w 0x357408588b90da2 0x28241758a07050a 0x152c0b7854b0d3a 0xbac461831d0dda))))) (q (q (q (q (w 0xe445f0416f8d3a 0x2ee45da848101a6 0x4469280df0c26 0x1fdc6a084e10a16) (w 0x207449386f70da2 0x4840b6808102de 0x19542f682371752 0x230c5038a37003e)) (q (w 0xc7c34e822505d6 0x134a040c93d066a 0x24cc135872708aa 0x6ec11286570476) (w 0x2334069c1bb1846 0x230c503801f103a 0xcd4504822505d6 0x1a742f68081127a))) (q (q (w 0x159427089248243 0x1bb4297807d0376 0xc7c00f86550de6 0x4860908081127a) (w 0x48440d88c901a5 0x8941758a07003e 0x29ec49e83351412 0x48634e85ed0102)) (q (w 0x484402889301a5 0x281c51b801f0bda 0x1a74504822505d6 0x34e040893d066a) (w 0x19e4090c36504d5 0x89411d856718de 0x496092834482db 0x17220b7c2250bda)))) (q (q (q (w 0x5b20eac37b06fe 0xbac503801f02de 0x8942f681d51412 0x195456780810d3a) (w 0x5b649e831f003e 0x205405680b3048d 0x17b41128344815b 0x1fa433c85688167)) (q (w 0x5be3448ac10c3e 0x1b541148c590acd 0x197c3cc86570cf2 0x20446ca881b0d62) (w 0x1d8439b880502de 0xbac461801f015e 0x2b43fe81d50102 0x24f419a80d302da))) (q (q (w 0x28dc34e8a071412 0x2be05985ed044a 0xd9c2978dbf02e9 0x361c37486ef09ba) (w 0x2ce3fe847301f2 0x13c43d286730ad1 0x195435880b31022 0x5be03e881a8167)) (q (w 0x2bc12081ff0166 0x7c0b68805015a 0xc7c5048a07146e 0x894040893d066a) (w 0x2be069869d0bda 0x75433c84550241 0x8a2059c2250476 0x197c3cc80b3024a))))))) (q (q (q (q (q (q (w 0x2824503801f0476 0x42c2f6893d066a 0x2bc40e869d05d6 0x2be04082251186) (w 0x2bc2f6831f0245 0x2ce112893d031a 0x7fc1208b19131d 0x35a40cb82e10352)) (q (w 0xc7c50480d50036 0x20417580ff127a 0x1a742f6822503aa 0x2d200dc0af05e2) (w 0x1cdc32f87970a8e 0x2d9c23d8ac10e72 0x13cc00d80d3947e 0x1a7450482eb140e))) (q (q (w 0x2bc08f8081066a 0x2cc41e893d031a 0xfda00dc2251186 0x2c6427082c501ce) (w 0x6a40ff84890482 0x3cc0cb82e10cca 0xc7c5048a0705e2 0x47c0ea82eb01fe)) (q (w 0x230c484893d031a 0x2cc41e801b044a 0x1a742f682251186 0x15fc46f401b815e) (w 0xf42ec89110976 0x3cc05f8209123e 0xbac07f8a09120e 0x17b453d822503aa)))) (q (q (q (w 0xb143b040b38d3a 0x81c100870b04fe 0xc7c05b40bf866a 0x39e00d80af127a) (w 0x227c0868acf04fd 0x90413981d1007a 0x17b411b80f3058e 0x3fc00f8655044a)) (q (w 0x281c51b80e7113a 0xcd418f8a0905d6 0x17b411281d5127a 0x2bc00d80b30d3a) (w 0x2b3c05f403d8102 0x281c32a82c70482 0x75449e831f1412 0x35a400d801f044a))) (q (q (w 0x47c01e84f301a6 0x24f419a8081015e 0x281c46182eb1412 0xf634e82250bda) (w 0xf40f980331049 0x2c02059ca370102 0x159c05984e30cae 0x2b40ea801f0156)) (q (w 0x24f419a80af023e 0x89434e8a071412 0xf40408a370bda 0xc7c00f8655159e) (w 0xfa055c01b127a 0x129409e848707b6 0x18c3d640ad895e 0x20cc2bf882b12ea))))) (q (q (q (q (w 0x20c417880f3015a 0x75417580ff1412 0x48c34e85ed044a 0x17b4112893d063e) (w 0x204057803d0156 0x48c14e883a80c7 0xf405580b700c6 0xc7c04080af0036)) (q (w 0x6e11285ed127a 0x1e3463a83ab0701 0x1acc3be403d85e2 0x20632e801e80c7) (w 0x740668b750e15 0x331405a84610ece 0x15d410f8b671366 0x1a5c36e86611732))) (q (q (w 0x11a429986b507e6 0x2b61c084868157 0x1ac0bb89e10bad 0x1ac02040af846a) (w 0x28fa059c24d049e 0xf7c37d40b581be 0x53a05bc6f30da2 0x342c48c40bf8562)) (q (w 0x34e06c8a7e819b 0xadc3858d5b08c1 0x2b941038d7d058a 0x15c10188f71ca2) (w 0xb1400440e7844a 0xa8417581070872 0x8041128d5d040e 0x172408583b68243)))) (q (q (q (w 0x1dbc0908d4f05ca 0x357410382010e0a 0x9ac1754121844a 0x9140a68c030096) (w 0x357400f80e70242 0x39e34e82250bda 0x22b2090c0511625 0x1a4c5a541238dee)) (q (w 0xc5c744412588f6 0x53e6a9890e829b 0x228a0b6c235113d 0x3cc6e8418d92b2) (w 0x8060b587d4832f 0x3861ca80e11435 0x18ec450858d11a5 0x2da42d28a1b0b46))) (q (q (w 0x87e1ca84348407 0x20020c6c18d1205 0x8ee42f886b017a 0x6660cc88b303d9) (w 0x7b62da862b0f49 0x93e23580db08f5 0x45a135c18f17bd 0x6ec0948e1d031e)) (q (w 0x1a645878a3f1426 0x34442858b0c822f 0x235213fc6d11a82 0x313a156c80b017a) (w 0x2f448342b78bde 0xc5c51c42c59036 0xc7606b812885fb 0x23a455d4105820a)))))) (q (q (q (q (q (w 0xac424843358b42 0x1e4c6ad8726868b 0xb4c11e862d0c76 0x26fc11189051376) (w 0x1a6432e8add014e 0x38f441b423d8bbe 0x207c1c78822874f 0xcdc41043a7874e)) (q (w 0x1bcc41e86b71652 0x19740cc43c79046 0x148c1b688dd016e 0xbbc61c82b50576) (w 0x9ac40f842312da 0x142c43188210036 0x2d4c31585e50992 0x34443678d4109c2))) (q (q (w 0x209c3de83c70da2 0x208c1d3869908e6 0x19045be8822816f 0x2dc1d3c83b0333) (w 0xf1e32085c0816f 0x208a09fc13f0145 0x2094410881f146e 0x6043f943cb816e)) (q (w 0x203c174835905aa 0x36dc0fc87bd0642 0x208405e86990796 0x7e216ac0b7104a) (w 0xf2e05b8825017a 0x25bc18f87e9028d 0x8941688d570cae 0x20f405e8827003e)))) (q (q (q (w 0x118438d868902c2 0x17946db87bd0892 0x209441082d51866 0x28f41e54147816e) (w 0x20944108147103e 0xcac3934147816e 0x209456b814685ab 0xbbc01140b7816e)) (q (w 0x2dc40f838f039e 0x8c2ff81528047 0x14a426c86e70caa 0x4fa011c6f308e6) (w 0x297c41587fd05e2 0x207c4198aab0b6e 0x1fec410831f0696 0x189422b8837071e))) (q (q (w 0x142c47d891b1a22 0x1bcc1f086bd0046 0x1b446a0862b016e 0x114a011c6f31372) (w 0x1adc40f838f039e 0xfa41c38710827f 0x26c41583b31392 0x2dc41387bd0666)) (q (w 0x8dc419883d0d2e 0x10ac41541478bfe 0x19540a388370326 0x18c10c80ff0a5e) (w 0x1b245b18deb0dfe 0x17fc58582e705d2 0xcdc1718833027e 0x1a5c05b88270f7a))))) (q (q (q (q (w 0x2de0118821107a 0x34446a0850b16a5 0xa1c41941478da2 0x2c14415882105c6) (w 0x20f435b86970412 0xe3c40f88370046 0x208c05b86f7028e 0x36a2011cdcd104a)) (q (w 0x24438140b788aa 0x2b8c4fd8814828f 0x304c3238c768327 0x5dc03585d6850f) (w 0x289c47a8d3085c7 0x7fc6a2438f8be2 0xf2e06a847705c2 0x53a1ebc0471621))) (q (q (w 0x199c34143d989e2 0x1d1c3d781cd010a 0x170438783fd0306 0x39a46428c7106be) (w 0x190418b82cb1c7e 0x8e01183a6839b 0x356416185ff0335 0x3ec0b58dd08337)) (q (w 0x3734412416b81e6 0xf6e1658866874f 0x1a243cf43df8bca 0x134c19589b687c3) (w 0x11540e387d918de 0x8341028c0487e7 0x792201c5a10b3e 0x12ec63a41e583fe)))) (q (q (q (w 0x19e04b80668843 0x24a04bc3a30841 0x108e10c822502ba 0x1b8a21ac6f70091) (w 0x2c845ee8c6f0306 0x1bcc41e8697137e 0x190c16682bb0d9e 0x17f422a867d0d0a)) (q (w 0xe9c21a88270f7a 0x2082229c0231062 0x16bc2e7881f003e 0x18a432a80231062) (w 0x115e0cc883b0c9a 0x195422b84531055 0x20ec32686130c52 0x166c4be44578332))) (q (q (w 0xfa429980d10e12 0x230c5f6821d058e 0x197409f86c91382 0x13841678b870d6e) (w 0x2d7c41e88211462 0x114c2fe88231372 0x10d430988270f7a 0xe9c0cc883b0c9a)) (q (w 0x115c12c80231062 0x904211882081a3 0x207c2f281ff058e 0xe8c2d785cf1b46) (w 0x115c31380d11056 0x20ec01188310c9a 0x4fc41040d18332 0x1b44379883d1046)))))))) (q (q (q (q (q (q (w 0x66441d882f074e 0x4fe011883101a2 0x179432e886311b9 0xb1c2ff865a84b3) (w 0x2dfc2648259027e 0x20f45a98697170e 0x1b4c379862b0c9e 0x209c3de875d0da2)) (q (w 0x20c4068882f074e 0x208c0cc883b0046 0xe1459585a681a3 0x20c417784d0827f) (w 0x20820ccc3a70046 0x20dc0cc881f0672 0x8e3de802301a2 0x34640d8a5f1221))) (q (q (w 0x9243d583931b19 0x300c33380770436 0x2c1433f8b15051e 0xb1c10485f5064e) (w 0x15dc09d4077983e 0xa140f382f1097a 0x66651f80b501aa 0x8c448830f00ed)) (q (w 0x1b442708613119a 0x2484046885b0c56 0x1f2a03bc6cf1a22 0x11d4489845b08a2) (w 0x884092890b0d0e 0x242444082410432 0x307c03b89670a3e 0x138430988cd0ff2)))) (q (q (q (w 0x8242fa862b0da2 0x1b3c046885b058e 0x8b203bcd111242 0x300c5e588bb0b3a) (w 0x96631e82090436 0x8242fc89d70cfe 0x1172167c2c70c7a 0xb3a121c243195e)) (q (w 0x216c3fc84730672 0xe5475a4393811a 0x392c2d28caf0cce 0x2f2c10480bd0c7a) (w 0x27c412482210bf2 0x21dc1e185f90482 0xb0c10483931212 0xe4e490808d10b6))) (q (q (w 0x3ad20f0c1e10045 0x116c33380170472 0x18fc1248bcb0b4a 0xb1c12082211196) (w 0xcc091863d183e 0x22a42fc88cd0ff2 0x23442d88770412 0x3ac1eb89928067)) (q (w 0x48e046885b05e2 0x343c0fb84390ee5 0x48c40e812107ea 0x23343fc83950f4a) (w 0x2f2c43b8a311152 0x1a3c10485a51176 0xcc49386471696 0x23442d85f90786))))) (q (q (q (q (w 0x48e046899e8067 0xe4c49088770066 0xc6c27f89fe8067 0x82411cc5f90c8e) (w 0x19421d3c08d10b6 0x1bdc3678d4100ee 0x8c43b83a7124e 0x24841c988a90066)) (q (w 0x2e341278db280ef 0x8841ca807709e6 0x86c1398bcb0b4a 0x21dc31e8c1f058e) (w 0x8242fc88cd0ff2 0x8c046885b1242 0x48c16740338066 0x1de490808d10b6))) (q (q (w 0x180442d40338066 0x238403b838b011a 0x1bda019c9210066 0x45c215407794ce) (w 0x238407f891303fa 0x37c51a8129147e 0x242428584d90376 0xf8c6cf8d250046)) (q (w 0x1b446a08d1109c2 0xcc2cb88cd0ff2 0x45e046885b0bfe 0x24244ad85990045) (w 0x2072091c8a9017a 0x48c0194117822e 0x84c3d14123903a 0xb3e01986d30c9e)))) (q (q (q (w 0x367c6d182150f45 0xb3e01983a3059e 0x139c3438615138d 0x28d422a8c4d14ce) (w 0x24cc16788e100ae 0xb1c01183050376 0xcc2cb890912b6 0x20742ff81230dee)) (q (w 0xb3e08b808d10b6 0xb746d183e30009 0x8c1c2881906ce 0x1af402b8a1314ce) (w 0x17fc09186f70066 0x45c046885b103a 0x244a002c2cf08e6 0x23343fc83331d42))) (q (q (w 0x23442d881d0066 0x21dc00288e1059e 0x1fe443b80e71462 0x2074046885b119a) (w 0xcc1788ddc800b 0x3a2c4484005800a 0x14454887710b6 0x12e44374005811a)) (q (w 0x2ea4448403381e6 0x8a002c005124e 0x12d4171408d8a32 0x11843338aac822f) (w 0x32bc09741238f56 0xfe409542cf838a 0x27e04f813a85c7 0x214209dc1dd0045)))))) (q (q (q (q (w 0x6b420341dd8006 0xc642a2835911fa 0x28fc2798022860b 0x23c21b3c0d501d6) (w 0x12b469143938c6a 0x325420488528747 0xc16182832b06be 0x21021d3c2050e15)) (q (w 0xf8e42c83d79752 0x21aa07cc0f90045 0x210a1f4c85f02c2 0x127464743f583e6) (w 0x184203c141026e 0x146c6ce442385ea 0x254444f44358a16 0xab6156889688a7))) (q (q (w 0x115e285851b1619 0x11d628b84b919c9 0x1daa23ec2b51951 0x12cc03244938a2e) (w 0x11bc1d340658922 0xe9e34a85a10042 0x1f42162c2c5114d 0x1ed224ec8651316)) (q (w 0xcdc3e944d181f6 0x193c326847489ab 0x144401140498092 0x13b6289802289bb) (w 0x1446488800310e9 0x8a289c2a90c51 0x67409c417b82f6 0x1cc0b886768273)))) (q (q (q (w 0x6761078a7682e3 0x2aa28cc6591ce9 0x66446d40ab89c6 0x242c0a5890d1be6) (w 0xcdc0c582190606 0x2c2c343888b1186 0x1fb446086d70102 0x240c2ff869d046e)) (q (w 0x1b4427082c70eba 0x1b3c6a086510c56 0x474439414b8dee 0xbc40f385d506ea) (w 0x28fc40b80d50ada 0x1fec21d890d016a 0x18940a580050317 0x1b3c6a084e10ca2))) (q (q (w 0x1d7448186f70da2 0x66637b86d08297 0x62a181ce8d1146 0x1adc36780050c4a) (w 0x8c4818db50296 0x147c28b851b0a16 0x228c37b830309c2 0x1a74438414b9d1a)) (q (w 0xc0e30c87a68317 0x12057c4bb015d 0x10642d2443b8a96 0x50c4424419882a) (w 0x1ebc1cb82de8287 0xb042be80910eca 0xa37 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(2,2080894),(3,14942159955973048942596),(4,141568431885727010705488292658911910182918),(5,128657491853445),(6,9445732883617782431840),(8,17181605972),(10,563005485268770889),(12,663568504858268763906239594512),(13,56628808704041),(15,60480052191273),(16,454903696485195781),(17,1277980),(19,468396903650959365),(25,139102516355168),(26,128106527785063),(30,1031443074876907604),(31,13423403111),(32,128108407095399),(33,130857454583910),(34,127556637737062),(36,77380587539281739945025632),(44,116559574630424),(45,9740205143287027277828),(46,9740205152083120300036),(47,7896107236805650858016),(49,69826908086334),(50,64986551989824697419333728),(51,7969952817077028069521),(52,70125113998062017867710609),(54,1031441426145919072),(55,900812295524974729),(57,314456719542176744760926117894),(59,77682818831993129094643720),(61,12349243429),(62,139101174169624),(64,69825901027369),(67,7119417956166879413181154668904514),(68,563003284097671193),(70,121510329843740),(71,57181517512751),(72,1823983139865886726),(73,130857454321766),(75,125908377215129),(76,2576158206762257105676513871200322),(77,130855172620390),(78,11879645343),(79,633890589229645853478307922057),(80,60480119504937),(81,11678236816),(83,314472437090631394267704401926),(84,64382716314351885700243604),(85,4685909893919564906502),(86,118761551200388),(87,7933059328927998353510),(89,564556274995850791849297125479),(90,414379000178384921),(91,53331213467716),(92,436871705521168396),(94,5704785945),(95,131407344558183),(98,114912388055181),(100,9445732885817342435424),(101,8412210750201925132329),(102,76171071437365351319928934),(103,118761551339668),(104,9298122867041077018679),(105,382836206574133256),(112,3837377677625611460613),(114,1026937271796539457),(115,3800326546998895517702),(116,959350842128826396),(118,139097080324161),(120,990909029500002437),(124,14295408668),(128,4611983291740613484550),(130,391830761713639443),(132,1405107578398976210923414680222523375261073433),(136,10256632915856673923090),(137,10256777031044749778962),(138,18444864046566870888793636277804122116),(139,7933005268139209949286),(140,8449577170191120539750),(141,10604445847),(142,14362591383),(144,468396903651024913),(145,65799341637438119982595130966818406406),(146,32644834507276464907690004),(152,1031432078150107238),(153,574464933872088024874136838246),(156,65289890186314685921525896),(157,88520954478620),(159,71637304308218845618372681),(161,116556756058177),(163,311994441502579271313374969862),(164,2150123604822501335320604474130436),(165,626466572339901646257361707049),(166,68726255263785),(167,55615199874737310563795029),(169,130299510718505),(171,50033483874333),(173,4686035991409321271351),(174,128108474212454),(176,8523522113),(177,3726634162791054057501),(178,4362338333),(181,14295408705),(182,7416487439517048553536),(183,106113073643544),(184,172878729856580822513878470129407330664452),(187,128106594902118),(189,990879888884989980),(191,65289890294413172076126353),(195,4686004472810744242207),(196,68726725288027),(197,15301795940),(198,1026937276159164516),(199,53332488216599),(201,1137470048974108833401286815145516759265705990),(202,55617081744409742328004710),(203,14295408664),(204,139102986444896),(205,4612064357084333154310),(206,106114214690949),(207,125907571646597),(211,4611983291739673952281),(213,247715023881969684),(216,8389140505),(225,2656623907530002735108),(228,14462684238689358585862),(230,311998672595297419729609916440),(231,128108473950310),(232,1026926279431553061),(234,531481937547124774),(235,88521357598816),(236,106113677910112),(238,7895963138110584709160),(240,106113677393948),(242,108312969142373),(243,106113677860960),(244,106113677795424),(246,69218235035273480949735509),(247,140203773485158),(248,626466878777741197398378332246),(249,9298023757608678400028),(250,119988322760644801400455172),(251,292173798835017371918731968516),(252,92912625090584),(253,140203772993638),(254,2028481146727829771642927361236998),(256,10201628737),(257,17282012708759934970547346048739753988),(265,9335083946572275875973),(269,6778331174),(271,2109625644956379778025767290814470),(275,2109625643747527700349786674896902),(276,105785658232683075817701406),(277,10847144907794660253730),(278,10847144912193109418018),(279,96218610196582),(280,11678318759),(281,2147688455),(282,118210990497894),(284,4612140928721748262941),(285,116561118691382),(286,314467903545020854865445986310),(287,53330676506649),(289,457357447829292699009928267467913867608100),(293,55531780341801),(295,50583239368723),(296,8560081976655388672039),(297,128106460668006),(298,4612140921576600600605),(300,38085258963475625641689129),(301,15906668763),(303,563005484463325204),(306,486445940870815785),(308,1564843),(309,4353868501140803870751),(311,3210116310532077518877),(312,8523849757),(313,468404601037856803),(314,237708971094869592689223008262),(316,7099157834924654560267689219768375),(319,9445872502351982231616),(320,21103604058730496304861333066420248582),(321,262468981027640645361804222489),(322,139098422247448),(323,563007134804705321),(332,59380607877167),(333,572022027889106991),(334,68725986992187),(337,1071974372481482854),(339,3837377668281440542756),(340,11476992167),(341,3579060210200169652249),(342,954873085051469896),(345,1031441426146426982),(347,35667370426252420283179049),(350,46734680629268),(352,35737819275296),(354,1135023667216056444),(359,3984965147610501513233),(362,17614096549201299612075528565802795014),(367,906210193905181371857572855854),(369,1460447394036899638902293786656772),(374,571989591960371222),(379,864783498438967444),(380,7895891080516546781208),(381,35738154672145),(382,68723839148064),(384,1153027620230996064),(385,1026926829255204964),(386,2535538904893675966623367026679814),(389,292766415063482397),(390,4611983291740882132998),(398,144131132672360467),(403,567509084023480361),(407,1153060608466002085),(409,1031442525658087526),(410,7379454293601625587748),(412,454909745544110086),(413,999917329072070758),(416,158475367750253137817556353030),(417,311980235037580650697946431494),(418,1076465325107781728),(419,34636696854548),(422,105565935485089),(426,141304291393633),(429,138549807849596),(432,2150158272886626212480041504374800),(433,71939646024751076688076836),(434,468400752277372933),(435,689132663114227797),(436,8560320691077555617956),(443,1081411),(448,1613956),(449,1630340),(455,828721711842762825),(457,30528771529025054149156870),(459,97926090784102505085403161),(460,11953940561512800755716),(461,11953940565911115702276),(463,1139536613565079654),(464,9335106463470297022591),(465,1031442526463664276),(467,36264869882361362900187306999186433810715698733062),(470,954875284611965060),(471,1026932878649892996),(472,348491185187331928361271512289538183700616),(475,179226167279687),(476,179227241021511),(477,179227241136199),(478,68725986893865),(479,14362935495),(480,1071967225521750118),(482,4685959440663499808841),(483,68725986992188),(485,55615199856721262249943061),(486,130848729391143),(488,1071984269093052518),(491,11275313192),(492,55615199874737310563835989),(493,4612154438972552519686),(494,125357748953229),(495,4612149935372925149190),(496,1580788759987879942),(497,16912810024),(498,40134926172185),(499,115706971999730732094931335204995917201412),(500,116561118486582),(501,16913170516),(502,140754468692064),(503,109962437926952),(504,887299843549888613),(505,11510474014402433855003947615386362689428102627332),(506,9298023796643555967004),(507,15287460736651202085764930530000896006),(508,21762362033678585266511876),(510,1824016129241743426),(511,160630226750391141527820944769468277506052),(512,1679492),(513,2190757759251544650335470863138822),(515,8228076607177095282824),(516,68724644610077),(517,1794180),(518,1925252),(520,4612154448320481796144),(521,1947269792179342745701316231856134),(524,468429892020183076),(525,207996898847158481117142654980),(526,60755311598650549368684640),(528,117111478845593),(529,67404735647924336601497733),(530,972895730502140006),(532,9445732883617581105248),(533,999917328266346598),(536,69827377504311),(538,9335106465120234766422),(539,7933005282983690838118),(540,163424709612943488351884935172),(541,122609975935072),(542,314456719431473752424658894852),(543,1071974922304405606),(544,1338775221149491351533018375421956),(545,105564458917952),(546,53332488200209),(547,120960574890080),(548,53330676514833),(553,963886881375977558),(555,9335106465118758371392),(558,12396644407632368042000),(559,114912724066400),(560,1783450743219552262),(561,114912656949392),(562,1071982616738316390),(566,1472735358306844738),(568,2576128485924116466610877944086532),(570,76473192148753621816909920),(574,9445602264933326004257),(575,31435797966661145585754117),(577,120960776315013),(583,127556637753446),(584,95668317397088),(585,1139539363417030740),(590,118761550577718),(595,69827176546398),(597,119311441764448),(600,119311441666144),(601,119311441272928),(603,119311307448416),(604,119311307055200),(606,119310501748832),(607,977398781112287329),(608,109958075785283),(609,1031441426146713702),(610,977398780306587745),(611,977397680794959969),(614,67626475413584),(615,563007134804508737),(616,117662039580758),(617,53332421509152),(618,972895725535322167),(619,3006729),(622,121510733455388),(626,572025880072429659),(630,139103053766684),(640,68725986926652),(641,262472305979671137239836409884),(642,743134073912107033),(643,490949539156009030),(644,121510733455456),(645,139103053766752),(646,1062975417483559014),(648,1135024762365378657),(649,1071986469458215079),(650,121510330736736),(651,139103053717600),(652,572025879334289456),(653,772458577291832778851271069322585391573183270041503793158),(654,131407344443495),(655,139103053258848),(660,8154442781860312612961),(661,9298154428527721807969),(662,21103604053775410826862534901933146118),(669,2576158204646452444899677258981382),(671,68726255288356),(675,12913288357382577635358),(676,140202699612256),(678,1783483732595408962),(681,1004422578033639521),(682,1144036915529629793),(683,141304291885153),(684,120960709206169),(685,163424709428498565612926271492),(686,92367500091446),(693,122610379333728),(694,1139516821348753504),(695,122610378874976),(696,141302211223648),(697,122609573568608),(698,4686022498754461663263),(700,141302076547168),(701,141301808111712),(704,9445732885817342558304),(705,9445732885816805687392),(706,141304157175905),(707,9445723876418527690848),(714,990908476992716841),(716,4362313753),(725,571990141984759850),(726,2109551357974814739763668157890564),(731,486444290798067753),(733,563009333559263261),(735,1765436344710070278),(736,563009333559468092),(737,127558718095492),(738,139104060350560),(739,69825901084710),(742,106113879187604),(744,20771236202649517957442891528949252100),(745,131403519107230),(748,125908578640020),(749,738625527153491992),(752,486445391383535689),(757,463924643527991334),(765,3726656680789190975524),(770,1153060608667132000),(771,106114751733918),(772,125908511531161),(774,106114550341785),(779,1004424227301081185),(780,106114214731909),(781,68727664812117),(782,60755311598650549368701024),(791,14765719765),(793,68726658211932),(795,4353868498393568370719),(799,60480119676969),(802,563005484933226573),(805,105561505398844),(813,21103685190843581805949672556085886982),(815,1805968741356404742),(817,35738288988189),(818,1613989),(819,13503584176538450182190),(820,572004985391734809),(822,60480119349285),(823,172880391391568124506847047286924408569860),(824,139654017663150),(826,445890451997155354),(836,1841997538375368710),(838,141574580437442747645184675799298725691396),(848,2555846082366163909011790016790548),(851,4686004476659773022243),(863,563017030140862524),(864,38388006895668355383353372),(868,69825297080375),(874,68727664812109),(876,139102986543301),(882,531476438915391510),(888,141304359002208),(890,141304358510688),(891,141304224292960),(892,130307430383748),(894,9445872431976057217044),(895,69826370822199),(898,14499438098204019703812),(899,328780366661976081),(901,14647012050793696116740),(903,1806001730732261442),(904,1837526928123854914),(905,15089733908562725355524),(906,1769972933713297474),(907,101709120864280),(909,3252489),(911,963886877013450836),(912,3219725),(913,1751958535203815490),(914,118780799154817694094082084),(915,262470491963644309505084358662),(916,43827361287581155708837892),(917,14462819345579271913478),(918,14499618279578013556770),(919,83571407069208),(920,1328587180855132166),(921,55531847360577),(923,3252503),(925,68916778564338535971889254),(926,2150187987981889525463080228667396),(928,68916704777362242811404384),(929,572016533485404219),(930,968391031363125350),(932,3350817),(934,3252519),(936,120960709206112),(937,360328107062009881),(938,16617074130405028361817667588107321348),(940,139102516748384),(941,237703832053155936910962720774),(942,139102516682848),(943,1044953324540182630),(945,1081351),(948,3252549),(952,3252551),(953,51428144517437366810889410567940925198222751033840499267389800454),(955,147019596748406151595960239036282521747460),(956,17282053276049279475056317852958195716),(957,17614238565688349123615164721960976390),(959,57177356312581),(960,17614238560733868625210678562731196422),(967,163424709428498568361369796612),(969,2576121064631110260203554825437190),(973,53332488224785),(974,13422854216),(976,11275370536),(978,563017030879158357),(979,15301902436),(984,436900846605951005),(985,309518561497795515098377715758),(986,14362378326),(987,12885983296),(989,531481385576554537),(991,64987621689283748714471479),(993,463922444504809545),(995,64874877296671),(997,1182078346846480990967247469579196805022875654),(999,14227767361),(1000,1081398),(1005,436900847075696665),(1006,869287647016812568),(1007,16912515196),(1009,423386199433338905),(1011,970583378695953333385852747782),(1012,15053020599040051159106),(1013,262473817026188621641226010630),(1015,980477829963493810476291440646),(1016,2576158204948683863770139487084550),(1017,237698391407338813264566026246),(1019,140754468642912),(1028,64382089016960940734840968),(1030,14610114065644726231046),(1044,30529029805961730265759748),(1046,314473947251642101741538902022),(1052,68726456713257),(1061,59380138057776),(1062,25993897577256564964868112),(1067,486445940870553617),(1073,7181492283),(1086,1081402),(1089,2875719),(1092,1204381815134998452523554919791654952472264744),(1094,262470491963644302907209203716),(1098,130306423758996),(1100,37782510828580774588129286),(1101,68916741670850390230565017),(1106,15952378985548133978257422431836897286),(1111,1783494180170465346),(1112,262470491963644306756775067654),(1115,21103888029793991583204930840321720326),(1117,486445941138989091),(1119,1783485382601162818),(1121,69822948237350),(1122,2109608302914574911325188519067672),(1123,7969952812676766965910),(1125,57181383295017),(1128,311994441502579295505718198318),(1129,2150163224646783453100124716187652),(1132,163421989087109479419942584324),(1137,17946687563786235960802434001617985542),(1138,1463728159052103746),(1139,262470492258837264976979705860),(1140,486444291670220836),(1141,761138026524147736),(1142,1031445275377049801),(1143,69827377815614),(1144,32644723754743981976821766),(1148,563005484932866084),(1150,562985691710201881),(1152,8154447287659701805158),(1157,71637525808820345906708582),(1163,436884902009856031),(1166,436879402505281556),(1169,3984965150914137309189),(1172,4362584124),(1173,125908309712980),(1174,7423673908471319598763024400646190),(1175,125907571351654),(1176,436899197472735261),(1177,53331481591837),(1178,47833118335007),(1179,468430992672481327),(1180,4353823461296977666073),(1181,463910896545349657),(1182,56629010030633),(1183,8389099579),(1184,106115220553756),(1185,12886466705),(1186,1580821749363736642),(1187,436899746289000473),(1188,14295867541),(1189,436884902144081945),(1190,8560320664682497744916),(1191,1004359347591594057),(1194,9297717495241562841136),(1195,436899747496976409),(1199,292766963879616537),(1200,572010485164728352),(1202,959377232891216025),(1204,1134975280180854832),(1205,572010482681241625),(1207,653663775470538107444107870224),(1208,468430990457888815),(1209,101715093749800),(1211,990910679573102745),(1212,1157564200911634496),(1213,160630559239939200016427400420168933883908),(1215,436884901674221599),(1216,531485783287586863),(1217,16911933469),(1218,77378373727303969975492752),(1219,990910129816895584),(1220,68726255288380),(1221,118761551634565),(1222,1031441426146468004),(1224,68727664844860),(1225,60755643707594021924831328),(1226,2393487757940325568057342328700932),(1227,57177826205703),(1228,486445939259998225),(1229,53330676416541),(1230,1044904939383906359),(1232,60480119504973),(1233,860276043876368432),(1235,68726255484988),(1236,16911966233),(1237,572024229395619902),(1238,1135008272509730940),(1240,59380608016401),(1241,436899197338927172),(1242,56631627325489),(1247,572022031244861531),(1248,69822948237334),(1249,999917329072046176),(1250,128657491853511),(1252,67959357408044335892045904457857572870),(1253,959372833702871064),(1254,138548733976700),(1255,69827377856572),(1256,105563317854232),(1257,486445940870750225),(1259,59380540940324),(1260,9297987768399715377213),(1265,117111478493317),(1267,1044961021926908037),(1273,4612172464368527048740),(1274,7919296519),(1276,1139531659386617904),(1277,436889300727308313),(1278,554002134774620196),(1281,328785314464317460),(1282,14631002263),(1283,531457195314110505),(1284,966663),(1286,6174711875),(1288,328785314934104084),(1289,3579051196402905620505),(1290,4362567712),(1292,454911396825079828),(1293,3837377677627759034388),(1295,6913040420),(1296,3726679198787327729689),(1298,752158315597078564),(1299,486444290798067748),(1301,1031430428882346045),(1302,454903698901245960),(1306,53332488560672),(1309,35738087776304),(1310,4362559543),(1311,50583374045204),(1313,436884902009765917),(1314,91817140273207),(1315,531460494117494822),(1317,237708971094752496350132379657),(1318,53330676359197),(1321,6510092317),(1322,3579060193705750372372),(1325,463926292795432998),(1327,47832917008409),(1331,468427692459982856),(1333,67626139820052),(1335,68726255263803),(1336,3837359656632314044433),(1337,990910129817329812),(1338,16980344941),(1339,106114214822036),(1341,68725986779165),(1345,391843405828882440),(1346,572025880072405054),(1349,122060287959063),(1351,486445940870815792),(1352,531472590490353686),(1353,67626139820100),(1354,563000536661000252),(1359,995415928669397190),(1361,531481937547378695),(1362,50583374045252),(1363,9298154428528259072029),(1364,1153027619291398207),(1365,1753207),(1377,572010484829167686),(1378,1044961018973954181),(1379,21103644603738431148913084906686513158),(1380,69827377856604),(1386,531472588476825625),(1391,8389140539),(1392,59380607877185),(1393,3763523139640452431888),(1400,129757741752453),(1401,486445937112391697),(1402,382846103252606981),(1405,35738289135657),(1406,130299107868720),(1407,21103969149527676949783973099494047750),(1408,262472608100405034160608231430),(1409,727940178934492593807220350984),(1410,55531042054180),(1412,1139531658983768112),(1413,69822679736361),(1414,1053962173263904832),(1415,50583239335955),(1419,382836206641291283),(1422,328789163828871193),(1423,436871705521192977),(1424,2576128492272046993798200480104454),(1425,128657491853370),(1426,4353895527687310065702),(1427,3763460089245669244944),(1428,69827176489022),(1432,831924723608161131886698168329),(1439,69825901084731),(1440,127558718398597),(1441,572010484828979259),(1442,436895898602283033),(1443,128657491853366),(1444,468429893160902705),(1445,486445941139456041),(1448,1677885447),(1450,436896998315237401),(1451,101166076862597),(1454,1053962173800874068),(1455,139103993372892),(1457,572022027821768727),(1458,572015983528288304),(1459,53332421550100),(1460,58830852235300),(1461,69827176489054),(1462,1053962173263708200),(1468,257510570782376071020819980296),(1470,8389492795),(1471,69826907693103),(1472,68727664713805),(1474,468400752277348360),(1475,572022030372134943),(1476,8523792451),(1478,60480388137001),(1479,1926992330709070757955680631570436),(1481,572024230804463647),(1483,25692736069540179337207812),(1485,52232909922324),(1486,495233748711197223085636001940),(1487,26391030841352),(1488,53332622876749),(1491,292766965087723561),(1492,1024059),(1494,5704802324),(1495,105784551419031454325391380),(1496,3837251568591855493145),(1497,11342749750),(1498,409874299294556180),(1499,138554371817693),(1500,184663529318678545),(1501,436879402505281544),(1509,58830852235305),(1511,2190757757739575665019350268755984),(1512,35738288988192),(1515,382823562593116179),(1516,549504032302604307),(1521,16912449601),(1524,11274821639),(1525,16912449655),(1528,48851238468250528386815992754096848904),(1529,3837377677625947004933),(1532,101166411595804),(1533,531457195313979417),(1534,486447590608248900),(1535,1153027618216861745),(1536,148635831811342344),(1537,499956736397221924),(1541,109961162588188),(1544,3984965149814021595204),(1549,463926291318890537),(1551,56631627276329),(1553,184665178854596613),(1555,117655663714311),(1557,8523358237),(1562,16912441398),(1564,125907034775700),(1565,1139541013222342714),(1566,454903698901245977),(1567,92919000678428),(1569,9445602261633785397393),(1572,436884902143926297),(1573,140754468692181),(1574,495449290224042025),(1587,531476438915391558),(1589,2576158201925594456900828844392454),(1590,118761685827736),(1591,53332622778400),(1592,68723839320112),(1593,887268507200036962),(1594,118761551593625),(1597,463918595744276488),(1598,463918595274252305),(1599,572016533216960585),(1600,8560118005452541960325),(1601,314470320990737138909272211462),(1602,8389484604),(1604,4612172464368527310916),(1606,454903697760395289),(1608,436884902009708561),(1610,68725584134173),(1613,118780098020886115820675078),(1615,3800421139085892444185),(1621,53332622319625),(1623,59380607361033),(1626,35666890761363059643064389),(1631,59380540940329),(1637,3984965149813551693844),(1638,68726658211900),(1649,68726389776420),(1651,69825901060151),(1657,68916741670833345115881609),(1661,125354325606428),(1665,1026890540740255807),(1670,9335106465120168443968),(1672,140754468823269),(1674,60480119676975),(1676,495452589698654230),(1678,65289890294408774029615249),(1679,130300517253180),(1689,486444290798067732),(1690,1031445275242299525),(1691,55531042054185),(1693,77681601432501592968593449),(1695,1139539363417989174),(1696,17181941965),(1702,14462679743887837822992),(1703,54429986775078),(1708,68723839320105),(1710,531454995149824019),(1713,68726255222843),(1716,531454995149791251),(1718,3984965149813551734820),(1720,8389304349),(1721,999917329072046233),(1725,106114214690853),(1727,76170775933593878190686236),(1729,436884901942714397),(1730,69827377766429),(1732,463922444504834121),(1737,8523849820),(1740,1053968221517553861),(1742,1053962173935091798),(1746,138549539078184),(1751,495449290224181289),(1754,1053967671761666148),(1755,35738154885167),(1760,1053962173263577112),(1761,53330676531229),(1763,11274821672),(1769,64877494984711),(1773,963840147165290563),(1775,468429892825489444),(1776,117659086921814),(1781,572022030372397118),(1783,35736879628317),(1785,21103887980272460892195515005181083654),(1787,8412688192242479046804),(1788,8523358271),(1789,101166412365957),(1790,2576175538224595779991507235373062),(1791,15369281590),(1792,15369281576),(1793,17282033001073361610727133560252383248),(1795,116559575195732),(1800,549504032302620757),(1811,138548465336348),(1813,4161200135),(1814,4362584096),(1815,53330676531225),(1818,57179973951495),(1819,571991241563529251),(1821,8389435451),(1822,6913040425),(1823,68725584339004),(1824,531483586881970246),(1825,531485236149411907),(1827,454910297112158237),(1829,60480119676993),(1831,15052975561944064507934),(1832,3800358068347996520473),(1834,59380608049219),(1837,1053962173263970376),(1838,237708971094869580593655521284),(1840,1134976933407760447),(1841,68725584339012),(1842,4362584093),(1843,125357211492416),(1845,8389361724),(1848,138553767493696),(1850,68726859563056),(1853,138546787131455),(1856,16913006653),(1857,56628808589347),(1858,14631051419),(1859,50583642480660),(1860,68726255222825),(1861,35738087776297),(1862,1026875694984388649),(1864,17946687568739808141420639915704778758),(1866,116558232453148),(1868,8389361693),(1872,2393539760490063061418906965188614),(1873,4353868498392762802198),(1874,563014831184691259),(1878,71637488915333850774798436),(1883,8389402653),(1884,4612172464368527310884),(1888,69825968513071),(1890,117110337732741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482593 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c39082630031 0x6d46488ba70392 0x1cc4115401986be 0x7261a9867e836b) (w 0x13bc3f486310031 0xc8c344899b09c6 0x245c22482cb06ae 0x98e37880048033)) (q (w 0x237a191c5490009 0x1a1433f84550c82 0x138e24683be86a7 0x18a2291c4b912ed) (w 0x1b415145338c9a 0x14f64a488948547 0x1f04422830d1081 0x1f3c44e454390b2))) (q (q (w 0x15260b087ce8a8b 0x1f3a060c0c10189 0x142c0cc40c581ca 0x6661d181f081cb) (w 0x1b7a0f8c6310e85 0x5c20d43a38d56 0x152e475883e8837 0x1a9a2a8c4691365)) (q (w 0x17d431f45778d3e 0x15fe2fa88ca8afb 0x239a208c5f30821 0x17f4533458f86f2) (w 0xade35282b68b27 0x5fa2cdc6a30f8d 0x13ec32240c7818e 0x168e2ff8b8c8b3b)))) (q (q (q (w 0x1cf22d3c64d1215 0x1aa456a45af86fe 0x16f648b87ee8b73 0x9e22e4c5891245) (w 0x1a8c3df42798d46 0x1ce18780728b97 0x29a29dc69f0a75 0x1aa475040a78d3e)) (q (w 0x104e5a884128b9f 0x1a822eaca0d11a5 0x17fc4b745d7975a 0x61e35181868bc7) (w 0xffa2f3c6930d19 0x1a9408443ff9ba6 0x64e0c9875a8213 0x122f7c6f30009))) (q (q (w 0x153c00241fb83f6 0xd261a480048a9f 0x121a5c34b0009 0x7bc00245f38cd6) (w 0x180637a800483df 0x12307c6ed0009 0x1bac00246158dd2 0x189e37380048c3f)) (q (w 0x19c2002c6ef0009 0x1b5c2aa46298dae 0xd3e36b834e8aab 0xd522abc6d70aad) (w 0x149c01143558dae 0x3ae07580228a4f 0x8a292c5250045 0x77c01141db83b6))))) (q (q (q (q (w 0x3d607a802283bf 0x8a07bc0f70045 0x147c01141d383a6 0x5d60ba80228a3f) (w 0x8a0bcc1790045 0x5640aa402382e6 0x3f60ac80fc82ab 0x14aa0b9c15903d5)) (q (w 0x56429441eb82b2 0x14a672a888882b3 0x4261da8e410211 0xecc11a8939113d) (w 0x18d62768b0c8a57 0x2fe31380bf0c3d 0x126231dc0f50f6d 0xefa31fc467164e))) (q (q (w 0x7bc313809b0876 0x15c6008a108c8b 0x18d629386348cd7 0x189a0d2c1a50aa9) (w 0x12122aac6550a5e 0x4c2c944dd89ba 0x2342424013803a 0x14bc07f842a803b)) (q (w 0x19c6055865a8857 0x17e431e82c716fe 0x1c2a339c697170e 0x2f3c3c38b9317ae) (w 0x27f445d841908ba 0x2c14163821b0afe 0x1a5c0908bf30c7a 0xeba33bc2090bf2)))) (q (q (q (w 0xf740bc802f0db2 0x12ac21d84a282f3 0xc1c5c786e08d07 0xc244a543078d6e) (w 0x252c5a4835c8d1b 0xe2439346a1838e 0x24604887ae8d47 0x13dc03c8389084d)) (q (w 0x69419d40798c92 0x12b421241a58e8a 0xa1e2fc82868d4b 0x472251c4a3077d) (w 0x1a9e0a081370966 0x28e1a583490145 0x21d2354c1e106e9 0x2db2359c859003e))) (q (q (w 0x2c05646b5803e 0x2b628484b901e6 0x216448f85b711bd 0x1aee4e2809a8b6f) (w 0x189a363c43b1385 0x68c08d46d78876 0x127c25484b30c1e 0x228a24fc9c50876)) (q (w 0x1b2a36cc8711d1a 0x259440d46dd862e 0x247a36fc1a90372 0x12dc00e46e38be2) (w 0x3e440d81c7003b 0xd640d486df12ca 0x5ac4ec46e79cc2 0x71c07c801c8dd3)))))) (q (q (q (q (q (w 0xcb4716881b0dbe 0x1b9c37482f310ea 0xf740bd401d818a 0x6e407c808d0912) (w 0x6a4179881b038e 0xcb41ab835d0dd2 0x31400e82cb10ea 0x12bc26a888e803b)) (q (w 0x31443a80031222 0x8842cd87f289ab 0x824120835d00aa 0xcb41618663145a) (w 0x1fd408f84d510ea 0x1b8c00e8859123e 0x15461e881a80ab 0x15600e8859123e))) (q (q (w 0x92a26ace611891 0x79424346df88e6 0x135436f41e585ee 0x216448f80c51036) (w 0x69448844d5803a 0x137443a80031836 0x3cc25d82c31336 0x15446f84d50dbe)) (q (w 0x31448f801d10b2 0x21443f28338803b 0x1560628473121a 0x1542ac8dc30a49) (w 0x15619680c50006 0x5d403f80bb0271 0xd5c0d4831502f6 0x1564078839d06ba)))) (q (q (q (w 0x15428b82cb0a46 0x31425d80f3065a 0x1d6406240558aba 0x71c6818bd080ff) (w 0x215402a872f00fe 0x213400081c28177 0xb2415c8331065a 0x4bc094899b1b86)) (q (w 0x12b40f280d501f2 0x1cbc0e383c306a2 0x376c11e885081e3 0x1cbc0e382330d2e) (w 0x2ec02a80c501e2 0x18bc48081a481e3 0x37bc2924139895a 0x70e1aa86d0834b))) (q (q (w 0x3c409c8851034a 0x1cbc0e380c506a2 0x13840e140f180aa 0x71c07881a592c2) (w 0x7402a872f06a2 0x122c2f883f081e3 0x16641a880f905ee 0x12dc05d80550e5e)) (q (w 0x3142e2862b0a2e 0x3b202ac01d01e2 0x21b205dc16b1bf6 0x38bc1968139034a) (w 0x2ea076c351038e 0x3b44e880f185e6 0x2bc21240ed86a2 0x3b406240af895a))))) (q (q (q (q (w 0x3e453940ed80fe 0xc544a541398a4a 0x3c4438832d0e5e 0x21c4001890d0272) (w 0x1a82078c07f018a 0x2ec179872f1bf2 0x31407885890bbe 0x7402a80ed00fe)) (q (w 0x2174001888680ab 0x9ec153407f8ab2 0x71c1ae8489070a 0x17dc03f872f1296) (w 0x31407c85251116 0xc409a82e080ff 0x22541ee83af02f6 0x149407c8489090a))) (q (q (w 0x1a344e886d3018a 0x314292835100fe 0xf742bd817a8063 0x14943fb8489090a) (w 0x15644e8407f81f2 0x21fc5a1868d11ae 0x14941a8807f0062 0x1546fc8c2b018a)) (q (w 0x10542c7401d803a 0x156099860c8063 0x1f7a03fc2ab03f9 0x247c2f280bb925e) (w 0x3b62fe88df0be2 0x18541b981fb05b5 0x10c36b83be81e3 0x4ce2d8865303de)))) (q (q (q (w 0x4d60f785130135 0x229a09cc0570b25 0x696068888f0642 0x70e07b83a50911) (w 0x24a20f2c6250ca1 0x2624445423d8642 0xe1469a8be3127e 0x47c100816b0912)) (q (w 0xd4474080bd0a8a 0x18e40e442a78da2 0x1444786551312 0x297c18f832d04c6) (w 0xe142b884ab110e 0x21fc2fb885d054e 0x34d44458489074a 0x47c100848302d6))) (q (q (w 0x7261a880bd0a8a 0x2b8c254817d0235 0xf3c29783f30766 0x164c22a8c6f00a6) (w 0xe1400783550582 0x217443d87c9054e 0x34d4445887f0bee 0x724262848d038e)) (q (w 0x5ac24483a50906 0xd4405e85450402 0x8fc1314053823e 0x5ac69a86bd003a) (w 0x2f42a2811f0402 0x72602982a706a2 0x247c460830d10e1 0x29bc0d28874847f))))))) (q (q (q (q (q (q (w 0x12ac5558a09047e 0x14c0e483510b0a 0x8040b584831a6a 0xd4405e8545023e) (w 0x294c2924053854e 0x2f42a289a90a2e 0x187a029c05306a2 0x113403c416b8876)) (q (w 0x21d4188885c80f3 0x72607582e0834b 0x18f4699423f862a 0xaae31e838e854f) (w 0x185215ccb410fbd 0x3e40c642c1863e 0xb443c0418d81d6 0x170454a86ad083e))) (q (q (w 0xb2671f84f10d7e 0x205c1798dfb0f4d 0x6361a8818d00a6 0xd440c686d910a9) (w 0x83e10787a6831b 0x3992196c3151cd5 0x222c0c688710642 0xc8612d8158831b)) (q (w 0x1e9a198c1e91885 0x222a1b9c2e101f6 0x197473a439d9752 0x1e7c13c43a58bca) (w 0x9e635586891bfa 0xebe2098b930251 0x24321eec0511329 0x12ec03343f18676)))) (q (q (q (w 0x12f404f899280cf 0x30c037409f83ce 0x1994016848880df 0x13841b9820f042e) (w 0x1d12016c4f31206 0x40c48681150196 0x295448e88db01fe 0x1fb45088b1f0252)) (q (w 0x32e0dd8c231182 0x223412d86131d59 0x32c06a80d70da6 0x17fc1638c2304e6) (w 0x205c43888550376 0x240c01682f105de 0x138427984f709ce 0xe7448f88c10fda))) (q (q (w 0xfc2016c18d1146 0x168c08a86570a72 0x23043f6888d0c62 0x1eec19d40cb8a5e) (w 0x24c4230890d076e 0x1c143b780cb12ae 0x111446087ed0e16 0x159429788db1266)) (q (w 0x40c18e40cb8376 0xb1c61182730196 0x6ec4a3869d0bfe 0xbbc40b887110aa) (w 0xb40c688a305e2 0x32c06b8440863b 0x230434e82730442 0x21c40dd8c23058e))))) (q (q (q (q (w 0xb1c0ff8b1d0482 0x32e1b9820f10aa 0x278c243801b0e75 0x21c410b86651116) (w 0x17fc065881701e6 0xc741b9820f10aa 0x3c3c740cb805a 0x7fc10b826b0482)) (q (w 0x215446082e11116 0x83c07787a6841f 0x21c442a85ff058e 0x228c0c582f10606) (w 0x240c222824f031a 0x21c20c5c02d0196 0x205c06f8a3f03fa 0xb406589030316))) (q (q (w 0x1a12016c8c10fda 0x6743d340cb814e 0x62e0c688a319f6 0x2c743c780d90ea9) (w 0x1a745038bfb0242 0x83e163824104e6 0x4dc01184ed1409 0x70a135c1db02f6)) (q (w 0x83c46d89030a4a 0xb1c1358817163a 0x1e9c00780250052 0x1fb417081ff1116) (w 0x228c1ce891f1182 0x62c42a85ff031a 0x70c308420f805a 0x1b442f78d3b133a)))) (q (q (q (w 0x7bc160426b8036 0xc7621e81f70bde 0x36d418e81c50f35 0x9ac27084ed0a4e) (w 0x247c460888b0036 0x62c42a869d073a 0x228c1788817005a 0x83c3d3800f031a)) (q (w 0x1d5421c8a02841f 0xb467d820e84d7 0x147c368402d90e2 0x222c0a5830f041f) (w 0x634451802d0dee 0x52e438839d123e 0x13840b8800f0f4d 0x1d7448186d101be))) (q (q (w 0x205c18f88c10fda 0xc3c19880a30606 0x1bdc17783011116 0x228c1ce891f005a) (w 0x52c42a818b031a 0x52e31283d0805b 0x23120b8c0a30c29 0x62e18b82090586)) (q (w 0x28541958e910399 0x191c165883f1252 0x62c3e08845062e 0xb408f8e670be2) (w 0x6361c584ce8317 0x151404684b90909 0x39720c5c0eb0316 0xe541248687195e)))))) (q (q (q (q (q (w 0xb442fc85a50722 0xb431e85b68607 0xc741e18302863b 0xb431e8209023e) (w 0xb40c588a70496 0xc76131820e8607 0xc7442c43038606 0xffa0c5c18b0606)) (q (w 0x1a6c2fc89d71176 0x80607a82008607 0x1dca195c2851035 0x300c5e581f70ab6) (w 0x1a7409082730482 0x23e44fe825917e6 0x82473a864713ae 0xb1c125833b8bf2))) (q (q (w 0x201401688930f9a 0xc7445343738316 0x98c3fb437386e6 0xcac05e824a873b) (w 0xdcc0c5802d029a 0x210c02987fe829b 0x187a0a6c18b029a 0x10ec36b8581068a)) (q (w 0x74447c418b84c6 0x15140a684ff005a 0xc4e189887883a3 0x74601686df03a1) (w 0x5ca1a2ca8b0251 0x24b2064c5810192 0x1ea402d80850162 0x36c74341738e32)))) (q (q (q (w 0x5cc392870509d6 0x2f2c2d288bb002e 0x17e45138cbf0492 0x47c0b9c63d0412) (w 0xdce16388930f9a 0x2ee43928d4d0d01 0x28fc27585cf04b2 0xe4431e8cbf144e)) (q (w 0x8242fc80df1436 0x115c0d180c887e3 0x12c430f81ef0942 0x227c21d86d7046a) (w 0x289c65f889707e2 0x224c3e68373050a 0x98c31e82c70412 0x3243fb85448193))) (q (q (w 0x5340e888a704c6 0x13fc4d340c9805a 0x117c32841a38632 0x1954160866283a3) (w 0x8d601685f91c96 0xe2c50c81671549 0x32411a814c82cf 0xb4405e8172846b)) (q (w 0x98c0d188c90fea 0x1514064814d046a 0x145405640c9805a 0x32436f802c815b) (w 0x8d62858b6c8193 0x5342a284ff0db9 0xb432380c91086 0x1f0442283da86e7))))) (q (q (q (q (w 0x32442185f108e6 0xa3a1b9c373005a 0x1174145878703ea 0x38c0af8391037a) (w 0x28541c98ae101b6 0x1b5c4288a3f154a 0x1b4432884e10c4a 0x15142f886cf1a82)) (q (w 0x53418a87c1108a 0x18f442182cb04c6 0xb4064837310b2 0xdcc42c82630fee) (w 0x25cc17040c98192 0xc6c12a414d81d6 0x4f42b983b083eb 0x125c1d980ff0c3a))) (q (q (w 0x1ac25e852f18ce 0x7bc313413d88ce 0xa2e22180c884ab 0x30442cf820d0ba1) (w 0x191c7318a271a66 0x83a1b9c38b0bee 0x229c13186fd01be 0x39c21b9c7cd06e6)) (q (w 0x1abc44643b1841e 0x18cc3618395040a 0x191c5878c111d72 0x98c73843f18b3a) (w 0x224c0fa43b18762 0x24dc1b041f586e6 0x184c0f78829036e 0x115c5878e87068a)))) (q (q (q (w 0x17c40d587cd09c2 0x16021a2c43b01be 0x187c1588345069a 0x217c21d84b10dae) (w 0x1b340e885828563 0x175c27081a90c26 0x1f8c51f81290a5e 0xac444f810b08ce)) (q (w 0xe440d58373112e 0x217c31e8ccb072a 0xa2c40280df0be2 0x7d44538263005a) (w 0xa2c402802d0762 0x2ea443c41d18a8a 0x742145c8a703eb 0xa2a0e8c28b0fee))) (q (q (w 0xd620e8c1d104c6 0x58c0ab862d05aa 0x119c723838b11e2 0x632158cdb705f6) (w 0xca4452418d8be2 0x24a41af82d595c2 0x10740c688650fae 0xbcc0d1813b01d6)) (q (w 0x191c05e82cb0be2 0x744064802d062e 0x6a40b2813a831b 0x273415588df083a) (w 0x744064818d05e6 0x3ac20e4165805a 0x7fc0e4418d8276 0x1f5c45589f30202)))))))) (q (q (q (q (q (q (q (w 0x15120d1c5f110ca 0xb5450a416582ca 0x2f42f889290202 0x201c40083170c8e) (w 0x59405e832b0f72 0x4060e88545005a 0xf3a0b2c1670561 0xd7c1bd8e550cf6)) (q (w 0xe2c0b1816702ca 0x391c47141638be2 0xe2c2338a1902ae 0xc7c3f9835c82af) (w 0x116430a89351302 0x1a1c34e80bd02c6 0x392c32a82cb0c7a 0x221c613887f0be2))) (q (q (w 0x58e51e869d04c6 0x195416582c104dd 0x161a0b2c5f11c96 0x221c0b2813b0a3e) (w 0x1a1c2258163097a 0x2f41428263147a 0x58e2f882cb0c7a 0x8dc2a5815710c9)) (q (w 0x183c18a89a282af 0x4f40c684bd001a 0x112c32a82f302ae 0x1a6c61386871c96) (w 0xa14131816310da 0xb2c31e8545017a 0x40401685f103a2 0x399428f400d8192)))) (q (q (q (w 0x12cc30f818b063e 0x98c142800d0876 0x7442a280bd0202 0x15bc2f98626801b) (w 0x50405684910af2 0xbcc0798cf3090a 0x2b600684b90192 0x11cc0e885f107b5)) (q (w 0x201c40d802d001a 0x74402980ad0f72 0x1a9a006c00d073a 0x27c1b78b9d00de) (w 0x3ac17882e10d52 0x28c078406f83c2 0x19c3a0811c813f 0x79c25c88c7012a))) (q (q (w 0x2b60f78614812b 0x326006860100dd 0x324078cb7d1005 0x42080c02d0c8e) (w 0x1b7c10486010472 0x406080802d001a 0x1bc18d8d631081 0x180401681010ffe)) (q (w 0x5cc483406f801a 0xcac06488c90fea 0x1bc42c802d058e 0xbc404a809e8193) (w 0x21643008c1f0192 0xcac00681e7005a 0x30d44c8406f80de 0x21d4016806f034a))))) (q (q (q (q (w 0xcec19c406f80de 0xd4443d87c910ba 0x343238b7d058e 0x210204ac02d00de) (w 0x326323809f96fa 0x241a04ac095005a 0x82c07080ff0d06 0x297c48881f705d2)) (q (w 0x232418f80a3014a 0xc0a080c69d0bf2 0x1dfc64688e90d26 0x17e410482c70c7a) (w 0x2324297843b1222 0x1bc04a8859005a 0x21d4080861e827b 0x4f401688590c02))) (q (q (w 0x1be006806f012a 0x174a04ac2f51a39 0x4061b7836d03b2 0x4f6284815509bd) (w 0xcc400682ef00dd 0x34051806f0c02 0x55619880a28283 0x1bc30081410601)) (q (w 0x17c4016406f801a 0x55e178800c8283 0x1b5c0b1c12510a1 0x37c51f86510c4a) (w 0x350431e84e10a3e 0xa1436786d10022 0xb43fb814102ae 0x55e037800d0c02)))) (q (q (q (w 0x21220b2c0b50869 0x59e42287c10726 0x5ce3678d4103c9 0x55e00682ef02ad) (w 0x404307856f0da1 0x492080c60106de 0x12f409b816701aa 0x30e061817f023a)) (q (w 0xa1406f8a3f02c5 0x5cc36b81410186 0xdd431584e10a3e 0x7a436786d10022) (w 0x1fdc080834b0146 0x1bc0068601005a 0x28c08040c382ae 0x30c080c6010662))) (q (q (w 0x36006806f02ae 0xe5a037c6550af9 0x168427a858b11ca 0x30e0c48eb90b4a) (w 0x15a431980311911 0x14c45340318312 0x1f2c0b6809a823b 0x864110845b0caa)) (q (w 0x1f3410d857f0afa 0x225c2fc8bcb1126 0x2c145a584190d26 0x18f42fc857f1c7a) (w 0x14d43d841578672 0x91415f822d0f1e 0x1d3c38c805b0492 0x22ec0038705111a)))))) (q (q (q (q (q (w 0x2da42fd844513ae 0x11fc12782030722 0x51a003c5f909e6 0x27d44bf898116d2) (w 0x392c16182590d3a 0x18f44e9820913ae 0xc84368405b8bf2 0x9620a3cd410d9e)) (q (w 0x18f43e6867f02ae 0x17e4163805b1c7a 0x16e006802d0412 0x16e02d8dc71085) (w 0x18cc0e281b30d45 0x6242f885691912 0x53a0abc4550c72 0x53e2a284f105e6))) (q (q (w 0x201c401830d1001 0x155433e41638f72 0x30420b3c45518de 0x14e4372416d8722) (w 0x18f40a7417f831e 0x3ac4d6414f8be2 0x68a0a7c14f05e6 0x262442583850842)) (q (w 0x1ba44b4802d05e6 0x110c16582f3029e 0x34016863d00b6 0x62e27883f0829f) (w 0xc5c50a81c702c5 0x58c029881a82c7 0x53e006814f1ce2 0x30fc184823d17f1)))) (q (q (q (w 0x16c221805b05e6 0xb7c26b805c82c7 0x200451d8802831b 0x63e1658545017a) (w 0x146a0d1c1c310f9 0x68c40587d7038e 0x1ccc4e9868708a2 0xb2c31e897f1476)) (q (w 0x14c2a541a388e6 0x5040c785250346 0x53c02d8237001a 0xb8a0d1c163005a) (w 0x1745dd41a5923a 0x69464d87190b7e 0x72649b8779038f 0x81410689b110be))) (q (q (w 0x8dc2c485a10bc2 0x18f440288930f9a 0x345421c41d18be2 0x10c10c865505d6) (w 0x16340bb852b008a 0x2c142d080e1112e 0x1a742f8863d1126 0x7661fc83e6808b)) (q (w 0xa4468a86550781 0x79421c81c683cb 0x1f3411b88970a56 0x17c44d8869d1126) (w 0x13bc44641c78c7a 0x15446088bfd01b2 0x8340e3838b054e 0x1f344d88045040a))))) (q (q (q (q (w 0x217c2f8863d1126 0x16c006802d03a2 0x1160d18163100a 0xac0bc8e8502f5) (w 0x96c24487b70386 0x151429280f90da6 0xae0a781a3008a 0x1160158a530019)) (q (w 0xa3407f82930c7d 0x6fc0af8137051e 0x2c42b140d98352 0x1c643ca805d0a8e) (w 0x191c18d85ba8163 0x57e10f8b44829f 0x100c20d80d7025d 0x167c49989b102be))) (q (q (w 0x18f40dd89d7040a 0x20120afc5890be2 0x1f3411b815f0886 0x20a20b1c3c31126) (w 0x5fc2d080d91262 0x227a06cc0d509e6 0x2d543ed81290856 0x58c06f84f30376)) (q (w 0x20a20bcc443100a 0x41452a840301ba 0x227c499893110be 0x6ec0bc85450d4a) (w 0xf0c3e68443100a 0xb40b185f10c7a 0x114015805b001a 0x95c03087b6820b)))) (q (q (q (w 0x5140b4416385e6 0x134c3f5872701ae 0x9f40b188050376 0xa6432b82b5136a) (w 0x167c4d8867d0d0e 0x275c0ff820500f2 0x224c3e685890082 0x1154016863d0bee)) (q (w 0x3ec3db4145912e 0xc7c29483850912 0xa642978655000a 0x139c27b85670cfa) (w 0x8dc42f894709c2 0x6ec22a863d0bee 0x110c4028a210a8a 0x1140828897028a))) (q (q (w 0x34016805b0056 0x5340ff89d68057 0x8dc1a8863d008b 0x2560f1809480b7) (w 0x1b4421986190df1 0x41601585ef0d9e 0x5fc29a83b712f5 0x1c143b785bf0f62)) (q (w 0x24dc1278391088a 0x1fd446488751822 0x275c0a78205041a 0x177431e858909e6) (w 0x31cc21041458d32 0x4140a2814f120e 0x3402d863d0bba 0xf0c01685890056))))))) (q (q (q (q (q (q (w 0x51629286d080b7 0xbc417080ef0815 0x51c033817081df 0xd442f78173008a) (w 0x34016863d0056 0xac1a8804480cf 0x21640a7802d0c7a 0x34016805b00ce)) (q (w 0x16e016863d197e 0x51c4eb80f300f5 0xd44006802d008a 0xbc42f786cf0c56) (w 0x12bc30b40678056 0x18543138b9d1bee 0xbc400680f305c2 0x1ee01585ef0da2))) (q (q (w 0x1ec0a38c1f1281 0x17bc0b9810500ce 0xbc402d800d005a 0x10b40f540678056) (w 0x15646b9854f18ea 0xb203dc00d095e 0x53c0158351008a 0x18f4033805b11be)) (q (w 0x532082c00d005a 0x1ec488416386a2 0x296c0b1814f120e 0x1a1c15a80b30432) (w 0x11544eb81ff0bc2 0xfc006863d020a 0x19c01582f100b6 0x11202dc02d0bbe)))) (q (q (q (w 0x16c42c8647029e 0xac1a8800d005a 0x1160168e3d00ce 0x13842928b0f0021) (w 0x2fec2df87050da2 0x177c2e48589126e 0x1c14058405b8d32 0x162400a81c880cf)) (q (w 0x13d420d40158bbe 0xba2018c031025a 0x944592407b8686 0x11c1e183c90082) (w 0x6cc5dd86070062 0x1de400a807b02fa 0x1a640158351126e 0x177c2c4859f001a))) (q (q (w 0x3d42064015805a 0xc40ce840c8063 0x1060ef80a28063 0x275c10289b100b5) (w 0x1f043ff883f1082 0x177c3158031108a 0x57a023c5ef0d9e 0x6ec5518e55146a)) (q (w 0x162402381471396 0x177c36884e10c56 0x3402286510d32 0x17bc6a086cf005a) (w 0x1b3c3158cbf0056 0x11e015802d0bde 0x1061b6804106e9 0x181c05181d306dd))))) (q (q (q (q (w 0x106177804105b2 0x16e0ff8e2714ed 0x2c631e885913ae 0xf6440880f90fb9) (w 0x2ce1a887ff0e2e 0x162455180151081 0xac34c80b31caa 0x5601685df001a)) (q (w 0x5442082ef1281 0x7fc102820d1362 0x177c0588ce31c76 0xac02280470c7a) (w 0xbfa00ac00d005a 0x9b40a487270322 0xa644c1888f0cae 0x134c4d8867d0d0e))) (q (q (w 0x84102807918de 0x6ec0af89d708aa 0x177c3fa881b1192 0x3400a814f0c7a) (w 0x38f40168047008a 0x6442b24015805a 0x694174818308ee 0x353a010c43903b2)) (q (w 0x8468a829f0542 0x16942d080e10b1a 0x8631e89b1144e 0x11675c855f0185) (w 0x19b44c48ccd0b1d 0x19f42288045041a 0x16fa023c6470312 0x1b5438a81b30532)))) (q (q (q (w 0x27f45b480c3008a 0x62c32389b10312 0x3334280858e808b 0x106c0c640799312) (w 0x114421c807b1776 0x357408a40b18d0e 0x1144058808b053e 0x83403c827b0d0e)) (q (w 0x2ea40238045040a 0x62c32389b10312 0x168c1938258808b 0x82432388f909e2) (w 0x163438240478bf2 0x35c02e84030e32 0x176094812d01ba 0x20fc2d3869d1489))) (q (q (w 0x8c42d340318062 0x51c20680fb033a 0xd2c1a486170062 0x194430a8627063e) (w 0x1b3c368843302e6 0x54015800d0bde 0xd440a6835b0063 0xc4443e40798056)) (q (w 0x18640ff807913e6 0x18f40a08351029a 0x8203cc02d0056 0x23243fa869d00b6) (w 0x3e41ad8a7680b7 0x16e40d805b120e 0x13d413d8b6911a1 0xa6433e81570f66)))))) (q (q (q (q (q (w 0x1f2402284550822 0x2cc5be8e550312 0x1e44a0869d00b6 0xd4400681410c7a) (w 0x54177802d0062 0x35ec06c40458056 0x1ac3fa82ef1306 0x24441b38a3f11be)) (q (w 0xe141ca8391086e 0xe4c608824f11be 0x23243fa863d09e6 0xb5c02a405b97d6) (w 0x1560bb80a90c1a 0x2024211834b0009 0x1f7c03081950c1a 0x1a1c32a82b506b6))) (q (q (w 0x15446f84550cfa 0xbbc02d8e0701e6 0x340a08eb70c7a 0xac00a802d0062) (w 0x8340334055808a 0x2d9c48e812f040a 0x37c05a824f0042 0x8634e81bb09e6)) (q (w 0x3fc08587451221 0xf0c010890700ba 0x6ec49988c90fea 0x151a010c63d1362) (w 0x1e642c586b9074e 0x2fec32f84610e4e 0x31bc2698299111e 0x26c401088df08aa)))) (q (q (q (w 0x21d40dd869d1266 0x18f43fa88c91036 0x5400680551d6e 0xb40188141008a) (w 0x8406488588043 0x2812010c02d0062 0x4dc0bd802309b6 0xb8410b80250052)) (q (w 0x8e17881db01d6 0xd2c2a98a250b4d 0x96c32886150c4e 0x343678d4102e6) (w 0x17d41048237002a 0xac01082c7005a 0xa60a3800c804b 0x8411b80230055))) (q (q (w 0x1bc21f89108063 0x21d412085cf0432 0x1fd446489071036 0xf0c16385f50412) (w 0xac2f78024808b 0x540188045004b 0x237a018c02d0042 0x5cc1b140459a6e)) (q (w 0x82400a802b0bde 0x184401682c70bea 0x241a02ac021046e 0xb40188055008a) (w 0x17bc0a240318042 0xc4239832710ea 0xc6010802b005a 0xa601585ef0051))))) (q (q (q (q (w 0x18f4104811f000d 0x492003c8c90fea 0x13cc003881b01be 0x17d431e8029120e) (w 0xc40068021005a 0xc9c0128874800f 0x84016800708e6 0xb400a8021008e)) (q (w 0x1ca40514007801a 0x136405f400d863e 0x860f78092802b 0xb3c22d84d3117d) (w 0x4a408184390e16 0x71421c81a4804b 0x28244144025804a 0xf8a014c5a10d16))) (q (q (w 0x1c54395402b85de 0x13bc324816c8063 0x11e3108470808b 0x223439f8151162d) (w 0x10ac4e040558e1e 0x11c37f405b8d92 0x3782023c3370b56 0x29dc0018487095e)) (q (w 0x18640cb87d10702 0xb8202ec2371396 0x214407984af019e 0x1a52033c2f1109e) (w 0xc3c023406b8d6e 0x3142f08896808f 0x1be016800708e6 0x52c3af82af0c51)))) (q (q (q (w 0x12c4212407987a2 0x2a659f80068127 0xdd404e82a5069d 0x1bdc0f382f10ada) (w 0x1c19b80a8813b 0x13f422784268153 0x1e7407d819c8163 0x97413088d88167)) (q (w 0x2bfc04587e6816b 0x1144fe8b690e4a 0x1c72a80ab1362 0x22e016863d0282) (w 0x2c9a061ca1f0059 0x26c434984950c6e 0xb42c581f0818b 0x22c19c40c9800e))) (q (q (w 0x1dda067c02d0412 0x320c59082670f62 0x15fc1ca87570cc2 0x16941fe85a31362) (w 0x11433988bb1796 0x1c0a0863d0156 0x366163802d0412 0x19844d580c511d1)) (q (w 0x18f429b89fd094e 0x38f410481410d2e 0x3972062c02d000e 0xba206eccaf002e) (w 0xb343bc81d9067e 0x172449b867f040a 0x18f432e858913ae 0x1c01681410d2e))))))))) (q (q (q (q (q (q (q (q (w 0x169420c80dc81c3 0xce433b857f0492 0x82400381410c7a 0xdaa06ec2c7005a) (w 0x31ac2b3831f0352 0x181c55440ff9642 0x160c29781a10dc2 0x1a3c0bd81750182)) (q (w 0x23c42cf80d503c2 0xe2c60884e11996 0x50434b802d0c7a 0x30637b83c3000e) (w 0x22c102820d038d 0x274414080af0a8a 0x225c421889f0886 0x50401688930f9a))) (q (q (w 0x4160038003003a 0x30c0ff80a90bb5 0x18643ce87b5022e 0x47c0038003003a) (w 0x11402340a9820a 0x22c0ff820d0bb6 0x21143e0802300ce 0x504016811f0152)) (q (w 0x4140038003003a 0x25ac29680248153 0x834170807d01aa 0x22c05581ff040a) (w 0x395402280a9020a 0x18f40a080071362 0xbb43e4408b805a 0x1c04580390076)))) (q (q (q (w 0x6d201cc10505de 0x2212045c8c316fe 0x1634045887f015e 0x1f44b585a11362) (w 0x50434b802d0c7a 0x92045c0c3000e 0x35403e8b891d82 0x7fc102820d05c2)) (q (w 0x50434b802d0116 0x1d8a012c2ef000e 0x1f843eb84ad1316 0x6743da4025804a) (w 0xe401288ff09a2 0x2a408280070006 0xa0402d8840804b 0x212442287c110a2))) (q (q (w 0xc0a0802d004a 0x16c4474025800e 0x237c48882810073 0xc01287f51192) (w 0x960038141005a 0x94003801d10bd 0x2a630c87d08117 0x81444680b50c45)) (q (w 0x15d42d083951906 0x1a44349846b1996 0x1145a280df09e6 0x1a5c72a80ab1362) (w 0x504016863d000e 0x2a4177807d17f2 0x3b143e840458f8a 0x2be177886b1766))))) (q (q (q (q (w 0x94045883f008a 0x2e7a012c02510ea 0xb1c06780370076 0x12d424e886a806f) (w 0x1f14430886d01b2 0x11601b80c510ca 0x21b406c86a510d5 0x38f443287c510c2)) (q (w 0x11401b80c5005a 0x110c4214025804a 0x31b2022c007003a 0xb34593408b8962) (w 0x1b6c548833d0cfe 0x1f8c0858a5f0a82 0x14ac045889f016b 0x1f34449863d01c2))) (q (q (w 0x94195801d112e 0x1c34b8141008a 0x19a443c408b805a 0x151428b8751113e) (w 0x94022832b0116 0x217c003801d114e 0x1e72022c007003a 0x79c30c89850c3a)) (q (w 0x22e17786f70662 0x230c0ce82191901 0x24c52f88870f6a 0xc7c00382ef02ee) (w 0x38da061c6f70602 0x67433780f5061e 0x86404d8383001e 0x30c43f88c316fe)))) (q (q (q (w 0xcac5c48e2b01c2 0xc0418f81730116 0x9437b80070d2e 0x27404940c3808a) (w 0x19a44204093800e 0xcac070809310a2 0x212442287c1013a 0x11401280070186)) (q (w 0x24c3ae80108127 0x24e02280250dee 0xbbc0f389cd0839 0xe601c80068187) (w 0x38401c80b51221 0xb431e80c30656 0x9400381410d2e 0x216446487f5008a))) (q (q (w 0x259201cc09311be 0x16c48840b583ce 0x2d41958a5f1652 0x241c44786b7066e) (w 0x24c42c88df0072 0xe60228025000e 0x524446867517b1 0x2ed466583950722)) (q (w 0x1adc18780c91c6e 0x2bc18f80df10ba 0xcac3e2886117f2 0x18f437b808b0602) (w 0x5040038697005a 0x1141778039004a 0xe441f803910ea 0x224c06e885e8073)))))) (q (q (q (q (q (w 0xe400e80250f9a 0x2740034045800e 0x232406e887480b7 0x8dc012805b0fea) (w 0x19da022c0450072 0x90472a80938076 0xb1c022832b0496 0x18f401280390412)) (q (w 0x960038141005a 0xe2443c8b210d91 0xc4b58ae3079e 0x26c43e6889310be) (w 0x115433e86590532 0x18f40128c7f0282 0x1c4e8801d005a 0xe6003801d0886))) (q (q (w 0x8ec43c8b7f0cdd 0x35b40378205041a 0x1f3444983c308e6 0xe431e84430656) (w 0x504012801d1086 0x1160038697005a 0x504016863d0789 0x172c44f406f800e)) (q (w 0x8ac6ae40b58cd2 0x16fc23087050e9a 0x504760802c8187 0x2d443c40c5800e) (w 0x1142a280b590be 0x210c01c84430656 0x381a00ec007003a 0x19a01cc11f00ba)))) (q (q (q (w 0xe43e080230fe2 0x395400e82f1071e 0x5040038697004a 0x381a01cc02d0c7a) (w 0xddc3b184750182 0x9430c8401081a 0x7401c805b01ca 0x23c40ff8162808b)) (q (w 0x12e444d405b9ada 0x1fd4464805b120e 0x18f401c81e7008a 0x941e18141005a) (w 0x380c07f4039803a 0x3954037800312d6 0x19f432c80c51362 0x1c34b8687056a))) (q (q (w 0xb431e84550282 0xe3c02c8045815e 0xb431e802505de 0x164022805c80b3) (w 0x9400382ef071e 0xcd2022c02d0c7a 0x16631e858d040a 0x2b8c061804d07a9)) (q (w 0x38d434b800312d6 0x11402c883f0ffe 0x39544d880c51c6a 0xb431e845500de) (w 0x941e180070282 0x42022c039003a 0x18f4177838f0fee 0x13637b8025005a))))) (q (q (q (q (w 0x16672a88f1041d 0x1f0402c87f7109d 0x18f402286f7009a 0x740128141005a) (w 0xcdc2e580d0809b 0x241c02cc875111e 0x21641778045071e 0x18f400e8039009a)) (q (w 0x760128007005a 0x92c01cc4550afd 0x9400e8209160a 0x3a044c8401d805a) (w 0x7435586bd005a 0x155c0084025800e 0x1af4026c7a5008b 0x2644016405b8d56))) (q (q (w 0x176003801d0d56 0x174188861910f9 0x8a033c025003a 0x74033805d0636) (w 0x2d9402a4067804a 0x174188880280ab 0x81402a406f803a 0x40c13c8029059a)) (q (w 0xebc5a8810b020e 0x31412f839500de 0x13a427d8e550796 0xc6c18889411592) (w 0x1a5c016863d00ba 0x1c00e86ab0282 0x7402d82ef06a2 0xa6003802d0c7a)))) (q (q (q (w 0xa436283111109 0xb431e801d0d56 0xc444204029800e 0xb401480559322) (w 0x94003801d0d56 0x67443e402980ce 0x264418d831101f2 0x1c00e86ab005a)) (q (w 0xb402a8029004a 0x96003801d0d56 0xff427480230a89 0x1c414482670eae) (w 0x8dc075813b02f6 0xc4418d84e1058e 0x2f2c45d8e551d12 0x31414382091bbe))) (q (q (w 0x50400e805b004a 0x8e003802d0c7a 0x1d2c3c2822d0485 0x1ee427480dd0e4a) (w 0x395471e82c71022 0xa1c1048ddf1176 0x16c01280c51072 0xb431e8141003a)) (q (w 0x902014c023000e 0xb1c104824b0126 0x50400380251caa 0xa202ac02d0c7a) (w 0x8c02a88111ada 0x1c0a0863d00b6 0xb40128209003a 0x5c3a58bf08047))))))) (q (q (q (q (q (q (w 0xe4272858f0e2a 0x395471e82c7006e 0x14fc5e5863d1176 0xa1c10481411bbe) (w 0xb401280c5003a 0x8c23980070d2e 0x9401184730496 0x37e447e4007805a)) (q (w 0xc641894017816a 0x8e1698998803b 0x270419b8b63060d 0xa62318582804b) (w 0x2004016c2f11281 0xb4c581403790be 0xe63a585bf00a2 0x1464a082ef107d))) (q (q (w 0x1a027c04f07a5 0x3e461c40558b2e 0x19045be8841000e 0x16cc1d4813280b7) (w 0x1c03681cf0422 0x1b14358884080bb 0x1804320831b00ba 0x16e02d82711d6e)) (q (w 0x17611082bf173d 0x1dc40e287970451 0xd8a033c3bb15c6 0x1c159815d03fe) (w 0xef42d1865510fe 0x17fc32082c71752 0xec579875a80df 0xcfc525824716f2)))) (q (q (q (w 0x221c10c85b88077 0x39d432a82a310ba 0x261c2ff82c71752 0x1c07c806f011a) (w 0xf74237849880df 0x280c09583b90096 0x35c2d6404b8216 0x32543e4887f111a)) (q (w 0x1dfc64282730812 0x17fc163831b1752 0x2172038c00700da 0x3adc03880939752) (w 0x2eda02dc05b00de 0x1eda037c56b04aa 0x1c0e789e700a6 0x210c218883e80e3))) (q (q (w 0x2240f940af80e2 0x2d46fc8d588113 0x361400b40898112 0x5e02d80af0112) (w 0x2df443c87c91131 0x20fc3e088988113 0x194a057c0711086 0x16cc02183a903de)) (q (w 0x1c0e782110a1a 0x210c56f88408183 0x1b44c383bf0182 0x1c07c80af011a) (w 0x2340d381f4811b 0x7600e864a811b 0x210c1088d1f0a19 0x2be00381b109f2))))) (q (q (q (q (w 0x20fc3e081b90609 0xc6c05780711086 0x1c44af801c80e3 0x16c00b808d0636) (w 0x1c69a87de802f 0x19541e6824680b7 0x237c1a9805713f6 0x17fc05d8071858e)) (q (w 0x279c3ef408d800e 0x1a057c007039e 0x180c03840bb8666 0xc48880bb11be) (w 0x162060c85910ea 0x16605780c1023e 0x16d4244806f090d 0x18043ef83ab01f6))) (q (q (w 0x1b446f8505000e 0x216402c82c7011a 0x5c08e8007015e 0x279c10885c2802f) (w 0x1ed202cc007039e 0xf417084af042a 0x1c17880f308e6 0x1be2708e9880db)) (q (w 0x3c2046c4b90079 0x2df443e40af8c82 0xb8410a80c18c82 0x30e00380f305e2) (w 0x2ba062c3bd10c9 0x20fa057c0170186 0x30e42f87c50336 0x1a064c5431085)))) (q (q (q (w 0x2fa40cd4097812e 0x30c23980c903ea 0x2be057805908e6 0x1a1c3158af10fbd) (w 0x1c163860308aa 0x16442c8473011a 0x236003809711be 0x229c1688a3b111d)) (q (w 0x206c02c8859011a 0x5e00b80af10ea 0x1a046ce01000d 0x84400340af8c16) (w 0x3262da80068187 0x1a067c5b1000d 0x193c00340d18756 0x36602a839a81af))) (q (q (w 0x1a06ec0550731 0x16a400340e1842a 0x3fe2d9800681e3 0x1cb2082c64d000d) (w 0x1543aa410780aa 0x45e5af8006822b 0x1a08ecc39000d 0x28ac00341259876)) (q (w 0x4ae56280068253 0x1a096c94d000d 0x23b4003412f8c12 0x5060cc8006826f) (w 0x1a0a3cd99000d 0x35fc00341499bfe 0x53626180068297 0x1a0a7caf1000d)))))) (q (q (q (q (q (w 0xacc00341318262 0x55e0ae800682a3 0x1a0aec05503f9 0x1434003415f86d2) (w 0x5b6232800682d3 0x1a0b8c1cf000d 0x67c0034173873e 0x5de4c6800682eb)) (q (w 0x1a0bcc92b000d 0x3444003417b8426 0x5fe497800682fb 0x1a01ec03d000d) (w 0xcbc003418b8bb2 0x65602a85ae831b 0x1a0cbc1ed000d 0x4fc003419984fe))) (q (q (w 0x66e69a8006827f 0x1a0cec533000d 0x4cc00340498092 0x67e02a826a8267) (w 0x1a02ac05500fd 0xae4003407f8232 0x4662ff83ee800f 0x5c40b4813f01fd)) (q (w 0x115403888590343 0x4fa0d1c8df01da 0x1af400b413f88aa 0xdf4752887a834b) (w 0x69e430869d06fe 0x180c5d841a5834a 0x6ce17c88008363 0x22c20dacafd0191)))) (q (q (q (w 0x40c09080b900ea 0x270421e8deb00c6 0x21243bf887f066e 0x3c33740758fae) (w 0x1e8419b829b1c6e 0xe140da40b99082 0x40e22a8139058e 0xc3c07d85250335)) (q (w 0x40c05c88410f42 0x1a5c03a84551c6a 0x219203ac1510232 0x46403a883f0206) (w 0x1d602c8151002e 0x1d405cc07d13a1 0x13440a04075802e 0x486001814881f7))) (q (q (w 0x23207dc6a501f6 0x1e740a0c1ff07ca 0x1d405c80fb01c2 0x14c05a4075802e) (w 0x5c03a875d050a 0x30c0a6848e80eb 0x4c205cc15702a2 0x59c72d40fb8702)) (q (w 0x3504625862b0376 0x17bc367814502fa 0x210c0818896828b 0x53608c8053028a) (w 0xb1c58e8053112d 0x5140a681ff011a 0x51605c80590232 0x53622a85fd0341))))) (q (q (q (q (w 0x2934570852514e9 0x202c40287ff08aa 0x2e403e80590232 0x5c05cc39d028a) (w 0x2dc455407580ea 0xdec00188b90d4a 0x2de03a886106f2 0x2dc3ae80531125)) (q (w 0x1d440381a51192 0x69403a88c90172 0x34407b848880eb 0xdec0d888aa816f) (w 0x14242c040b986f2 0x69c46440d18646 0x55c0104017802e 0x8bc0b640f78c8a))) (q (q (w 0x5460ee883e828b 0x59e03a848d00d9 0xbc4036812105c1 0x5c3ae807501e6) (w 0xb840c6848e80db 0x25c07982f1077e 0x17bc03a816700b2 0xe82036c01700da)) (q (w 0x1b3c090c0d7020a 0x1b400b83551896 0xce00b80750066 0x4d20b3c12f00e9) (w 0x66c205416d820a 0x1d4079850f031b 0x51c0798488834b 0x1d402c816d034a)))) (q (q (q (w 0x14945298d0c828f 0x1641df816d028e 0x5c03a8167012e 0x4ea02cc03300da) (w 0x34419181d7027a 0x16425c82630092 0x5e00b80750066 0x112019c15700f1)) (q (w 0x116355861b002e 0x3692024c157000d 0x12407681a300e2 0x1b603f80ba80b3) (w 0x31ba03ac0c302d1 0x29c44e485bf0b36 0x1c4438a87710776 0x1a1c32c86430a9a))) (q (q (w 0xb1c58580ab0d0a 0x1d442c860308aa 0x16440d806d11be 0x241c3fa88c910ea) (w 0x1162468017008a 0x18ac00b86ab0099 0x30c0d0404d808a 0x115434382c710b2)) (q (w 0x13401980ed11be 0x364a022c0450c56 0x1c7c288804d89e2 0x2d5a022c045002e) (w 0x229a02cc7a1011a 0x7140c9406d8a92 0xee432c846c80f3 0x4ac07d40978132)))))))) (q (q (q (q (q (q (w 0x2660b8811d0186 0x235451a894700f1 0x1f8436980bb09c2 0x196a03cc017109e) (w 0x4145ae82c70992 0x25ac03c862b01ae 0x204442785ff1616 0x5c45a87e10e3e)) (q (w 0x190c32d40798006 0x2ac3098273111a 0x396c58582c70efe 0x3464b588490fae) (w 0x1de240812700ed 0x1dc1c281410191 0x1b4c27086cf146a 0x13b429380d080ef))) (q (q (w 0x2c3c03b87d700aa 0x2ec2708119141a 0x19c203bc0990da6 0x1f5c4558b0b058e) (w 0x49c3bd40d19092 0x21143f483d5146a 0xb1c32c868915c6 0x38d4343867d0532)) (q (w 0x4644d880d108aa 0x25ac03b862b0066 0x26403c800300fa 0x1e3c004407786a2) (w 0x15a40e282c70efe 0x2c3c6ce86131602 0x57427084ed0a4e 0x196a004c5ff184e)))) (q (q (q (w 0x2ac0048a75058e 0x5444b585ff1616 0x1dc0d98c271bb6 0xd4434b800300f2) (w 0x2ec43240098132 0x20fc2ff81490206 0x25c16e810280ef 0x14dc56189411742)) (q (w 0x2ac03b886d16aa 0x1f1443088010bfe 0x1a5c004883f10d6 0x260228099002e) (w 0x1de17880e116ad 0x230c32a82190d75 0x2ec3ce887d189a 0x1ed420684010816))) (q (q (w 0xb1c03b87d10006 0x26400482f100b2 0x1e60be86348013 0xcc44b85fd027d) (w 0xfa40018161113e 0x5c4061807501fe 0x196a019c0170a8a 0x17fc58584c9030e)) (q (w 0x18ac09084e1058e 0x1b4444987cd1086 0x15141aa81610d9e 0x5c00480450066) (w 0x2600b800907d2 0xb9a019c1fb0289 0x88415f8c4d0542 0x72a022ca710326))))) (q (q (q (q (w 0x1dc43a48123010a 0x21602283bb0eea 0x27ec5dd805d00cd 0x151a033c45500ae) (w 0x1141fd83bb1106 0x1163018067010a 0x123a042c65502a5 0x5f436884ed138a)) (q (w 0xe0204bc17302ae 0xfaa055c11d0256 0x2a4c3d240d1802e 0xa7443e40fb89e2) (w 0x5fc06880490207 0x1da436a80d881a3 0x4c03d84610d62 0x1904541810b10ae))) (q (q (w 0x4e45dd805d00ce 0x5e42ff881100ae 0x1f84483884f11aa 0x4e34e8351002e) (w 0x33c1c2862b01f5 0xef443f405d81fe 0x38407a82e10056 0x1f7a033c1031752)) (q (w 0x3ac03dc2e101c2 0x1c440d80cf85e2 0x4c08c806710b2 0x5fc3e8406781a2) (w 0x19c43a8051018a 0x241a033c0990012 0x123a038c0171d6e 0x3a6402440c58706)))) (q (q (q (w 0xf1a038c07109e6 0x44c17240d18636 0x1c442ea82a1196a 0x190c31884610e6a) (w 0x1c2c38287130f1e 0x9cc12783530d0e 0x28d40d781bf15ea 0x284c163860308aa)) (q (w 0x1fd4464885911be 0x1c400984f301a2 0x29ec42e40138d3a 0x264033801310ea) (w 0x99472d40138012 0x25c276811916da 0x6ec5aa805e80cf 0x1f426384a3094a))) (q (q (w 0xd2c0bf80770236 0x56426c861f0816 0x350431584e100ce 0x4436786d102fa) (w 0x5c00985ef0132 0x138c02240138012 0x151402e82c4808b 0x5fc0af405d802e)) (q (w 0x3fc00b82f30702 0x30c02e81710186 0xb2202ec01302e2 0x3a04420888f10f6) (w 0x5c2a28a3d0f92 0x17e02e801307ea 0x17c43a8317078d 0x5c009854507ea)))))) (q (q (q (q (w 0x2934453405f80ba 0x4c2a280d110b2 0x17602f805d002e 0x17e44b817f0f6d) (w 0x17c05e8a3d03f1 0x5c0618545029a 0x8ec08f854a80bf 0x17e00b823700be)) (q (w 0x19e0ab817f0189 0x158409a81850089 0x29d42708635146a 0x225c22a86870c56) (w 0x210c2ff82c700ce 0x4c02e805f0f9a 0x21f2022c69d0012 0x9a4002407182fe))) (q (q (w 0x1584591852f033a 0x29d4270852709da 0x36bc22a8a8f0caa 0x1c408c884110fe) (w 0x17c02282cb147a 0x116009800900ba 0x2e9c33384490121 0x18c41848afb064a)) (q (w 0x21946d78a8f10ba 0x20fc16585ff00ce 0x17c02287c510be 0x21fa004c0130012) (w 0xe040bf88971b06 0x1160618131029a 0x70403f8a3510c9 0x11411d885f10da)))) (w 0x30c0988385154a 0x11600b854509e6 0x5d80ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,69825498636343),(2,130856783429758),(3,138554036002940),(4,6845898780),(5,128657491853445),(6,477902586021086798278155247620),(8,17181605972),(9,12952846433),(10,9445786929562827866215),(11,1744998),(12,1967624014093628041649579322843142),(13,56628808704041),(14,105561505398813),(15,60480052191273),(16,1058473466921992294),(17,486445939259940881),(18,21103887920844689250298492910590541828),(19,468396903650959365),(20,633892403614589549385635463264),(21,138551418626088),(22,106113140178972),(24,2576128490155725788160153524240390),(25,96218609860710),(26,128106527785063),(27,35187996196888),(28,7950962086989227021005630969421830),(29,95042548761626047160439400092510087656376887232659481),(30,118760209064020),(31,13423403111),(32,1153027618821357596),(33,130857454583910),(34,864784044033581085),(35,314459742004295228124888612868),(36,138551954997350),(37,54168434405134617303952295997215023124),(38,69827377766485),(39,3837251568591855493125),(40,106106496286748),(41,532505),(42,29319587369415102032977926),(44,101166345297960),(45,1135028066671820924),(46,905329085063634973),(49,69826908086334),(50,64986551989824697419333728),(52,70125113998062017867710609),(53,572022030439432251),(54,1135023667215851644),(55,14832082973),(57,38385830022237820393988102),(58,15839076454),(59,12953264261),(60,9445872497953935458332),(61,138550814343292),(62,139101174169624),(64,69825901027369),(66,131407545172009),(67,7119417956166879413181154668904514),(68,58033051513962718273396761),(69,9334921788944116613192),(70,1351720),(71,57181517512751),(73,1024054),(74,7969957316276998316177),(76,12953395302),(77,130855172620390),(78,9334921788394361053280),(79,92367366225960),(80,60480119504937),(81,106115691053182),(83,38387195238937358969937926),(84,106114214731830),(85,127556570849449),(86,1153050709974827110),(87,15638012073),(88,32644133422904826386423820),(89,959376684746088520),(90,7859177736354155462681),(91,120960574332956),(92,109955659407385),(93,118210990243942),(95,1153050162366496871),(96,1081469),(97,1384613),(99,7969957311329732862097),(100,15839297700),(101,2576138397908276703646772390862854),(102,76171071437365351319928934),(103,1135013219238117404),(105,382836206574133256),(107,16980484301),(110,1459208065542299652),(112,1351813),(114,139102919336032),(115,3800326546998895517702),(116,959350842128826396),(117,10268876828),(118,16912449641),(119,120409476595865),(120,15906709669),(122,10000310300),(123,9445791402919644151904),(124,14295408668),(126,954846693886558237),(127,15570862244),(128,9334921797191527809120),(130,16980484331),(131,1769972934518792226),(132,1405107578066669211977185711996571610190987289),(136,10256632915856673923090),(138,1724183093579950520079334603014148),(139,16980467932),(140,13423149161),(142,12953395348),(144,1139541012483932287),(146,139104127500346),(148,106114214502461),(149,127554691440773),(150,1044925280147906580),(151,14430150809),(152,107763482263654),(153,5192920850439852170229705001975904),(155,120960709206217),(161,116556756058177),(164,1351734),(165,9297848099630823571484),(167,15839436933),(168,963862687757639720),(169,130299510718505),(170,77378373758837414308069472),(171,15638012006),(172,8154442781860312129565),(173,4686035991409321271351),(174,240186362662729248202232635398),(175,1044951675205779620),(176,8523522113),(177,869284898303967260),(178,5132029052463305347795264423043097),(181,1153039714858549344),(182,9335110956072391655526),(183,106113073643544),(184,15637749862),(186,13490266245),(187,117111478624420),(188,14228332628),(189,1139531666299650181),(190,17181941995),(191,13489971302),(196,68726725288027),(197,14497259668),(198,120960977641620),(199,116561118691393),(202,32040297801453765893603332),(203,7231862335960697806933),(204,1153060605713449024),(205,120960574455941),(206,139104194748586),(207,947871514621794174654047158322244762959134724),(213,247715023881969684),(217,963853891664617496),(230,311998672595297419729609916440),(234,531481937547124774),(240,106113677393948),(243,106113677860960),(245,9298154428527721324573),(247,131407411134566),(249,9298023757608678400028),(250,12885925952),(253,131403384602726),(256,83572883464220),(263,140754467684380),(275,2109625643747527700349786674896902),(276,105785658232683075817701406),(281,2147688455),(282,76473192162259470480310312),(285,116561118691382),(287,828752501657837629),(295,50583239368723),(297,128106460668006),(305,141304223744096),(312,8523849757),(313,468404601037856803),(314,237708971094869592689223008262),(321,262468981027640645361804222489),(322,139098422247448),(325,16913006656),(340,11476992167),(342,954873085051469896),(347,4058747620859629346857),(350,46734680629268),(354,1135023667216056444),(379,864783498438967444),(382,68723839148064),(384,1153027620230996064),(389,292766415063482397),(398,139096677416988),(401,122610244370528),(405,83571205996568),(406,68725651283997),(416,158475367750253137817556353030),(419,34636696854548),(422,105565935485089),(434,468400752277372933),(443,1081411),(448,1613956),(465,572025880072536126),(466,69827377815600),(470,954875284611965060),(477,179227241136199),(478,68725986893865),(479,14362935495),(483,68725986992188),(491,11275313192),(495,4612149935372925149190),(496,1580788759987879942),(498,40134926172185),(500,116561118486582),(502,140754468692064),(507,15287460736651202085764930530000896006),(510,1824016129241743426),(515,8228076607177095282824),(516,68724644610077),(517,1794180),(518,1925252),(526,60755311598650549368684640),(532,9445732883617581105248),(538,9335106465120234766422),(540,163424709612943488351884935172),(541,122609975935072),(542,314456719431473752424658894852),(545,105564458917952),(546,53332488200209),(547,120960574890080),(553,963886881375977558),(558,12396644407632368042000),(560,1783450743219552262),(574,9445602264933326004257),(583,127556637753446),(585,1139539363417030740),(591,633897239834439900610274771040),(595,69827176546398),(601,119311441272928),(604,119311307055200),(606,119310501748832),(607,977398781112287329),(608,109958075785283),(611,977397680794959969),(614,67626475413584),(617,53332421509152),(630,139103053766684),(641,262472305979671137239836409884),(643,490949539156009030),(645,139103053766752),(652,572025879334289456),(654,131407344443495),(655,139103052759068),(658,139103053717532),(669,314467903397437903324529893382),(670,15906545869),(674,14228652116),(675,12913288357382577635358),(676,14228119617),(677,29689498533912),(694,1139516821348753504),(699,572014334193246243),(704,9445732885817342558304),(706,141304157175905),(714,990908476992716841),(716,4362313753),(726,2109551357974814739763668157890564),(734,119687235102965553036656646),(735,1765436344710070278),(738,139104060350560),(739,69825901084710),(742,106113879187604),(747,311992929976338367799290478612),(749,738625527153491992),(753,79791760641907464358526992),(755,17282053243867977163304203301941198852),(757,463924643527991334),(759,141304224292990),(768,141300197212256),(770,1153060608667132000),(775,1153052361390276734),(778,140753461821566),(783,140752388079742),(787,140753462083710),(797,105563116011548),(817,35738288988189),(821,328785314866995220),(836,1841997538375368710),(857,1134999473396498535),(858,70730204146698634427949111),(864,38388006895668355383353372),(867,968391031161602144),(875,1153052360919990368),(891,141304224292960),(898,14499438098204019703812),(899,328780366661976081),(901,14647012050793696116740),(906,1769972933713297474),(909,3252489),(913,1751958535203815490),(915,262470491963644309505084358662),(923,3252503),(937,360328107062009881),(942,139102516682848),(945,1081351),(948,3252549),(957,17614238565688349123615164721960976390),(959,57177356312581),(967,163424709428498568361369796612),(969,2576121064631110260203554825437190),(974,13422854216),(987,12885983296),(989,531481385576554537),(993,463922444504809545),(1000,1081398),(1005,436900847075696665),(1007,16912515196),(1030,14610114065644726231046),(1046,314473947251642101741538902022),(1052,68726456713257),(1073,7181492283),(1086,1081402),(1111,1783494180170465346),(1112,262470491963644306756775067654),(1115,21103888029793991583204930840321720326),(1143,69827377815614),(1177,53331481591837),(1179,468430992672481327),(1181,463910896545349657),(1182,56629010030633),(1185,12886466705),(1186,1580821749363736642),(1187,436899746289000473),(1191,1004359347591594057),(1194,9297717495241562841136),(1208,468430990457888815),(1212,1157564200911634496),(1215,436884901674221599),(1221,118761551634565),(1227,57177826205703),(1229,53330676416541),(1230,1044904939383906359),(1232,60480119504973),(1247,572022031244861531),(1248,69822948237334),(1250,128657491853511),(1254,138548733976700),(1255,69827377856572),(1256,105563317854232),(1274,7919296519),(1276,1139531659386617904),(1281,328785314464317460),(1283,531457195314110505),(1284,966663),(1286,6174711875),(1306,53332488560672),(1310,4362559543),(1311,50583374045204),(1313,436884902009765917),(1315,531460494117494822),(1321,6510092317),(1327,47832917008409),(1333,67626139820052),(1341,68725986779165),(1346,572025880072405054),(1359,995415928669397190),(1363,9298154428528259072029),(1379,21103644603738431148913084906686513158),(1380,69827377856604),(1392,59380607877185),(1402,382846103252606981),(1409,727940178934492593807220350984),(1412,1139531658983768112),(1413,69822679736361),(1414,1053962173263904832),(1424,2576128492272046993798200480104454),(1425,128657491853370),(1428,69827176489022),(1432,831924723608161131886698168329),(1443,128657491853366),(1450,436896998315237401),(1457,572022027821768727),(1459,53332421550100),(1461,69827176489054),(1462,1053962173263708200),(1470,8389492795),(1472,68727664713805),(1474,468400752277348360),(1483,25692736069540179337207812),(1485,52232909922324),(1487,26391030841352),(1488,53332622876749),(1491,292766965087723561),(1492,1024059),(1495,105784551419031454325391380),(1500,184663529318678545),(1521,16912449601),(1533,531457195313979417),(1535,1153027618216861745),(1541,109961162588188),(1567,92919000678428),(1573,140754468692181),(1590,118761685827736),(1591,53332622778400),(1592,68723839320112),(1597,463918595744276488),(1598,463918595274252305),(1599,572016533216960585),(1615,3800421139085892444185),(1621,53332622319625),(1651,69825901060151),(1676,495452589698654230),(1695,1139539363417989174),(1696,17181941965),(1710,531454995149824019),(1716,531454995149791251),(1720,8389304349),(1732,463922444504834121),(1737,8523849820),(1742,1053962173935091798),(1755,35738154885167),(1760,1053962173263577112),(1785,21103887980272460892195515005181083654),(1795,116559575195732),(1800,549504032302620757),(1811,138548465336348),(1818,57179973951495),(1824,531483586881970246),(1825,531485236149411907),(1831,15052975561944064507934),(1832,3800358068347996520473),(1837,1053962173263970376),(1850,68726859563056),(1853,138546787131455),(1856,16913006653),(1857,56628808589347),(1861,35738087776297),(1864,17946687568739808141420639915704778758),(1866,116558232453148),(1868,8389361693),(1873,4353868498392762802198),(1883,8389402653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2482593 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c2c2308a0710f1 0x6fc57a8273049e 0x225c1638a35035e 0x1f34421805d0232) (w 0x5c2a284f31126 0x116529869d008a 0x240228a5310bd 0xe3402740098026)) (q (w 0x9cc5ff82e68027 0x28c0564045843a 0x18ac74089ce809f 0x5c407f80ab00ea) (w 0x2ac036405d8186 0x5c061817101fe 0xec542405d80ba 0x146420b85030996))) (q (q (w 0xb1c3208d931072 0x5e44088143116a 0x1a5c00b8b0b0bfe 0x17e07a887c8077) (w 0xee00b803b109d 0x5c2ca80eb0b99 0x21f2033cd9309c2 0x2ea4033807181c2)) (q (w 0x21e2033c1e107ae 0x5c2a4889302b6 0x2402e803b00ce 0x2c0c0418b308077) (w 0x1c543c1874f0072 0x13a4330872307fa 0x364c41c85191cea 0xdc2ff8b81058e)))) (q (q (q (w 0x5c43586ab06a2 0xfa441f88610f8a 0x17400480170076 0x9dc011403784e2) (w 0xf94447843d004a 0x1fd434b804911be 0x3b4139877f1192 0xcac43a8859058e)) (q (w 0x2e1433c88b68047 0x1d4c0098439089e 0x2ec46f80571406 0x12c48883bb175e) (w 0x6ac34487750f3e 0x37c0768b0b1772 0x1fd434b832b0046 0x216400b89071192))) (q (q (w 0x190c058401390ea 0xcdc0238073070e 0x237c57a888f0047 0x1fd400980cf0092) (w 0x216400b89071192 0x17401b806d10ea 0x194a009c009002e 0xbbc0998069009e)) (q (w 0x30c07f842f0c02 0xe02012c07502e2 0x5c406180ff02fe 0x1418f82e6806f) (w 0x86401b83bf0876 0x194c0f780210086 0x5c406180ff085e 0x9411d869d00ea))))) (q (q (q (q (w 0xde00b80090026 0x5fc01780650199 0x10bc01b82f30702 0x30c03a803301fe) (w 0xbe009800902e2 0x1b0a01bc17f0181 0x113c069870b115e 0x11402b877f09c2)) (q (w 0x200c34e85951072 0x2174420887b0f92 0x4643208ba910fe 0x180400881e1006e) (w 0x18040088d71002e 0x80431d4037802e 0xe403882f68073 0x4c01780371752))) (q (q (w 0xdc2a28d710012 0xbc00b80090026 0xb845be8070805f 0xde32082f101d6) (w 0x5c30080111ae2 0x21e443d81cc8073 0x19042a2811f16fa 0x24009802f0072)) (q (w 0xe42a28d71002e 0x5c0048013005e 0xbcc11f8954805f 0x9445382c50596) (w 0x9643a80170186 0xecc16d81fb0135 0x1164051875306e2 0x223c5fd878f014a)))) (q (q (q (w 0x15c0698b9f0432 0x23240f0804911be 0x1a743bf8601058e 0x9442c8875120e) (w 0x237a01cc01701da 0xe406f85ad0092 0x241c07688c90efe 0x21d40128859002e)) (q (w 0xbc44e6807a804b 0x96012881b0073 0x944538a3d111d 0x24009802f10ea) (w 0x9637b820e8027 0x1812011caf50045 0x1dfc0cf402f81ae 0x2c2c0d58bb904e6))) (q (q (w 0x9404e828501be 0x17fc00583770ec6 0x5f45b682c7168e 0xee07286f7005e) (w 0xfda021c0df0b59 0x29406a878f0302 0x28c17082e905ce 0xcac2b682f1063e)) (q (w 0x281c139824f0086 0x55c0788e5b15ea 0x1a7401d848f1646 0x1d8c1bb85ff058e) (w 0x2c2708b6d168e 0x1b44017817d138a 0x9407280110d9e 0x5c35e86f70132)))))) (q (q (q (q (q (w 0x5c44ce88788077 0x5c1f4854502c2 0x10e00480130076 0x187c4a1834d0051) (w 0x5fc005850b0646 0x10c13180330702 0x1d409880d7020a 0x24009803b0186)) (q (w 0x16fc10380268053 0x4345b18195020e 0xcdc4e0806b00c6 0x9cc44f846710f2) (w 0x1f3434b80bb058e 0x210c1f48b0b0bfe 0x9e00b854502c2 0x13242858df31611))) (q (q (w 0x1b4a019c2c7066e 0xcc09080230a3e 0x225c43c89c116c6 0x210c2ff8b0b004e) (w 0x5841f488930f9a 0xa400b85450d2e 0x5e00480130076 0xc8c36680850c4d)) (q (w 0x8e2ff82630a16 0x7bc01082a90339 0x210c0118b0c8043 0x82011c263005e) (w 0x98c0b680f704a6 0x9e13183ec8043 0x2db45a38e8b1645 0xbc0108023004e)))) (q (q (q (w 0xec014801704c6 0x1b42004c0090026 0x1d8c073401380f2 0x30c05580fe802f) (w 0x2bc0034021815e 0x8e0738874800f 0x9e070801b10f9 0xcf419f82cd04e9)) (q (w 0x19741d28b810cfa 0x22014c6ab11de 0x1794014403399ce 0x27a014c0090c82) (w 0x8442c86410042 0x1f24073885c8077 0x2ea4401800910f6 0x1fd401140438076))) (q (q (w 0x206c00480239192 0x33a01dc03b0086 0x5da021c03b006e 0x3adc02140458186) (w 0x240118858808f 0x1e023881b000e 0x1e00380470071 0x111a011c2710085)) (q (w 0x11e003804300de 0x12643580331109 0x18040088d710085 0x1e0238023000e) (w 0xd1c5cd8087175d 0x179434c8b2916d6 0x1c01c40238012 0x1ad469f40078076))))) (q (q (q (q (w 0xee00485210a1e 0x1f6c2b482330a75 0x3702021c0090376 0x11e369811701ae) (w 0x2102025c0a70141 0x12c028404f8066 0x176004865d0f8a 0x390c02e8081009d)) (q (w 0x179432e86990042 0x103401d404f8012 0xee09b84ad1316 0x6ec72182330195) (w 0x242f2865d0d32 0x54416381b300bb 0x114004865d0076 0x20fa01dc04f000e))) (q (q (w 0x2d54021823302ba 0x19742f28e430376 0x1f42021c0090d32 0x10c057811d0256) (w 0x12411984f300aa 0x179432e86991c86 0x1f402780090376 0x2c8a01dc03b000e)) (q (w 0x312c69f8b6d0036 0x5f46a086d1008a 0x10e00480070bde 0x2db46e0800b002d) (w 0x1b4402084ed168e 0x242f7817d1a82 0x5c00a8158802f 0x13840218011141a)))) (q (q (q (w 0x17bc3688d4102fa 0xee00480070076 0x2682021c75d000d 0x39c5b64049857a) (w 0x1d8c07e811d168e 0x3940be800b06ee 0x9437b802f0086 0x24003803b050a)) (q (w 0x2432e804a8017 0x2420780148077 0xcc04685da802b 0x8402c403b8076) (w 0x17bc36781250036 0x47c1a887d10076 0x102c3b183770bca 0x24003807705e2))) (q (q (w 0x31c05140218016 0xdd404e851d093e 0xbc42b6808b02fa 0x12f40f3802f01ca) (w 0xf0c00580210dee 0x1e4a003c009000e 0x190c31882cd0062 0x115463f8685011e)) (q (w 0x2434f865d137e 0x1f0c34982b68017 0xa5c2e340218012 0x31ba018c009052a) (w 0x1e4c3938b210306 0x23c3218631059a 0x115463f8e350d0a 0x2434f865d137e))))))) (q (q (q (q (q (q (w 0x24cc23e86868077 0x2422a85e50a0e 0x12e0878ea28087 0x64426586891c9d) (w 0x2dac56482bb059a 0x190435583a51652 0x6dc383404f8012 0x2ebc19e83e080c7)) (q (w 0x2432e84a71652 0x19e05c880680cb 0x31f472087bb158d 0x390c1da8c7b0042) (w 0x8600480570cba 0x183a02bc6c7110d 0x17ac18f8693129e 0x1a6004869905ce))) (q (q (w 0x2446f8d191221 0x1954112806880d7 0x237c35988591222 0x2a7c553406d8012) (w 0x10ec25985810852 0x1c60be823480df 0x1ce0038c0b0239 0x2194003803310fd)) (q (w 0xe040cb4075800e 0xb8407c80f51d2a 0xac75b8079811a 0x1d41de86ab0d7a) (w 0x1c039884880eb 0x13c0858d1880e7 0x2432e87c10ffe 0x1ec02f811c80f7)))) (q (q (q (w 0x1d402880731752 0x3ac08e805880a3 0x146138805105e2 0x1f144008021009d) (w 0x1a7c003808110ca 0x2402885e900ea 0x204138802c8043 0x86004802100a2)) (q (w 0x235c05984c718d9 0x24003803f1092 0x146019888e805b 0x1a7c4fa8e430015) (w 0xb400485e50cba 0xe00480810006 0x1b3a005c00710fd 0x14437b80e5024a))) (q (q (w 0xe01080030066 0xec18f86f70601 0x20fc42e86b71652 0x218400388650bca) (w 0xb6004802110ea 0x54c367803b0ded 0x21944308875005a 0x8400385e50006)) (q (w 0x176a001c0090cba 0x30c08f835119ce 0xb400482f100b2 0x1dc3e840218006) (w 0x1974010801f005b 0xb82001c0090006 0xac75b808d00be 0x29ec03c40218d7a))))) (q (q (q (q (w 0x1af401580210d62 0xae5d4800a8043 0x1a44008810900ad 0x1904362840909fe) (w 0x21ec02081291d32 0x1a64003803f1082 0x24300802b0bca 0x465d480211006)) (q (w 0x62412084511161 0x179432082c71072 0x1f5c4058d5d0012 0x19c00f8657044a) (w 0x2400386990022 0xae0018011077a 0x180432a86d7110d 0xac300800b00d2))) (q (q (w 0x7c112801b0caa 0x24c00480030022 0x2cc02a88d48017 0x1f5c424880b00e6) (w 0x472008c0071156 0x2514114402b9c4e 0xac0dd84d31266 0x21644478bfb10c6)) (q (w 0x130411386990006 0x2c00884551c6a 0xae00480070bca 0x1b442708947002d) (w 0xc260802b0bde 0x5bc0048011000e 0x24ec40d40118016 0x5e004800711be)))) (q (q (q (w 0x18ac343845510fd 0x5c2f786cf058e 0x442f682250036 0x240058003000e) (w 0x212417781008023 0xc0200bc00711be 0xae177860102aa 0x1804307852f0935)) (q (w 0x10432a806a8083 0xed40858a5f063e 0x2434c80071222 0xc30086d68083) (w 0x3c1d680c880a3 0x2fc00684050c4a 0x1b1c21d805102d6 0x232442c80c30082))) (q (q (w 0xcac0038601007e 0xc0058011002e 0xac5b6400d8012 0x340be8d4101ca) (w 0x3600180110c02 0xcac3fa88c901cd 0x24006800b0022 0x13840b28492802f)) (q (w 0x1b440be80250dae 0x3400f8655002e 0xc008832b0c02 0x2d1a006c0090016) (w 0x1b440be8d41002a 0x2c00688750bde 0x133434a400b8006 0x1c2c2a3859108d2)))))) (q (q (q (q (q (w 0x1a2423080e30f3e 0x15a404781850ef6 0x218c12784450ac2 0x12340978e0709e6) (w 0x2422a85e50d32 0xc2f78038801b 0x7aa008c0210016 0x16c0a780150a7a)) (q (w 0x30c0b180f30fbe 0x1c9a00ac2f100b2 0x14c40218445011e 0x13cc04a85610146) (w 0x12c00a8e07097e 0x3448883b510c6 0x1fd4464888f08aa 0x179434c800711be))) (q (q (w 0xbc402c80c302c6 0x3cc0ac400d8012 0x1b446a082e101de 0xc0108011001a) (w 0xbc402c80c302c6 0x164001802b0016 0x164054800b05e2 0xda006c00b05e2)) (q (w 0x2a008c00b1d6e 0x492008c0110072 0x1dc367840b0036 0x2c00180110bde) (w 0x2c0168009001a 0x11cc25c803c8023 0xd4013815e802b 0x8dc00a82f1000e)))) (q (q (q (w 0x2c00680930012 0x1bc03640178022 0x79c003803f019e 0x2c11b8015002e) (w 0x3400180110c02 0x1a46ce40158012 0x350407286d70f3a 0x195400a807702fa)) (q (w 0x34003801f044a 0xc00886010016 0xe005802d0012 0x224c42f86c110f1) (w 0xc05a40078006 0x66c3db4007800e 0x3e400388a70a4a 0x327c01440078006))) (q (q (w 0xc416685410682 0x13c1d18ba9094e 0x1974355804d074a 0xc004869f0f9a) (w 0xfa401988788017 0x14c00189d1000e 0x2d2003c00313a2 0x274402288970076)) (q (w 0xc00488930bca 0x224c02a885e801b 0x342a280070f9a 0x8a008c00313a2) (w 0x56004869f1c22 0x20b427082cd13f1 0x4b449b801514d6 0x179402483c3015e))))) (q (q (q (q (w 0x20b200ac0090cba 0x18c032868f126e 0x6ac00a82ad193e 0xb1406187cd1126) (w 0x1c06f80490016 0x1794006854513a2 0xc00480110cba 0x1712005c00310be)) (q (w 0x242f2865d02a6 0x11ec2758714801b 0x2422e85e70f0a 0x2e5c11182828023) (w 0x44501866b1ca2 0x1a1433f80490c62 0x37c2bb8bb90efe 0x229c02e800d0a8a))) (q (q (w 0x210c13882c70102 0x1f3432e85e50016 0x2400389d11126 0x274400385990006) (w 0x2dc3db40078006 0x2e00185850a4a 0x4c45386410111 0x2014449885f0016)) (q (w 0x5ec3db400b8006 0x138400186d301ae 0x229c0228897146a 0x3600181bb1d6e) (w 0x217c008c01b10f1 0x3400480031086 0x2e00188050016 0x1eda006c00303e9)))) (q (q (q (w 0x114a009c00302ea 0xfc263822718da 0x224c42f8013055a 0x2c40285e50f9a) (w 0x217a005c0090006 0x224c005884301ce 0x2400188050f9a 0xa2c4bc820e8017)) (q (w 0x4e001800b000e 0xc00389790331 0x1c00e88a6800f 0x1e00180130016) (w 0x11cc1ef400b80a6 0x1ee440380070027 0x11a00ac0090016 0x5440d8525031a))) (q (q (w 0x1a00ac0f90016 0x4a00ac01514a6 0x5419587b9100e 0x2e00480070016) (w 0xc005818f000d 0x2b82005c11f000f 0x1794365835f0abe 0x4e00482cb0c82)) (q (w 0x1c35e800d0296 0xc5c009400d9d6e 0x3adc00186bd03e6 0x66c074400d801a) (w 0x1c079800d0a4a 0xc5f188a68027 0x360068013002b 0x4e00380030885)))))))) (q (q (q (q (q (w 0xc00980111085 0x46001885f0012 0x44165899b0019 0x3425c818a801b) (w 0xa2a006c00701e6 0xc2a240178006 0x861e3801d801a 0x210a011c00310bd)) (q (w 0xd400440258006 0xe0018878804f 0x22014c4ff0039 0x894004402b8bca) (w 0xc623c801c805b 0x72019c0db0039 0x341d6403581c6 0xde0058110801b))) (q (q (w 0x1a01cc2f3000d 0x1a64004403b80c2 0xfe32b8008807b 0x72020c4670039) (w 0x28fc00e404388d6 0x11e5b3801c808b 0x72024cba10039 0x218c004404b822a)) (q (w 0x246c4801c809b 0x1460b0801c809f 0x1a029c14b000d 0x3a440044055987e) (w 0x107400340578016 0x16e005854a80b3 0x7202ec9710011 0x2c2f1405f8bae)))) (q (q (q (w 0x1860ea80088017 0x2200fc01f0011 0x24f4004401b8036 0x1e203800680c7) (w 0x72004ce830011 0xa419640198032 0x93401d87de803b 0xc2c52382b50432)) (q (w 0x74447803910ea 0xa474c401d807a 0x19601080148053 0x39ec3208a0900ad) (w 0x5c165802b007a 0xd7c1ab80650306 0x14e00b82cb00a6 0x216400b80c30039))) (q (q (w 0x15a00ec0530052 0x31c401082fd0306 0x744cb8641062e 0x5400b82cb0056) (w 0xa473d8662802b 0x5600b801d002a 0x2102009c0130049 0x16c0098a3d00aa)) (q (w 0x8c00d80028027 0x35a438240038026 0x32ac39385bf008e 0xc7c002852f0092) (w 0x1845cf836500c6 0x25fc1398655007e 0x14400f802d00ba 0xac01e8003132e))))) (q (q (q (q (w 0x372002c013058e 0x18ac1e1868708a2 0xe1407f80c9004e 0x3c38580430062) (w 0x643b487d10292 0x217418480090b7a 0x265c11b800510c2 0x4c163802b0006)) (q (w 0x540018051063a 0x18ac00680c88007 0x1954003867f0076 0xe402c86150c3e) (w 0xbc03886d0800b 0x13840228434800f 0xc7c0b586d102fa 0x290c00a826306ae))) (q (q (w 0x14400183150596 0x6a400280d50022 0xd5c18f802f06be 0x14413180070186) (w 0xc5401582cb1486 0x1600a80110006 0x2034034871b0015 0x3a2c6db8655110e)) (q (w 0xd7c0de801f005a 0x98c1ab831f02d6 0xc18a8a43002a 0xac002899700a2) (w 0x13a003c0110596 0x1c2c019804b00be 0x17c24b400b8082 0x2c0008035006e)))) (q (q (w 0x1345d3880d0e6e 0x21b442e80410012 0x6f40d6800710c2 0xc7c0b5803d06be) (w 0x290c00a826306ae 0x265c0288003062a 0x44165802b000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h89 h90 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2482593 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3943 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u22 Z865 22),(R u101 Z1890 101),(R u56 Z2666 56)⟩,⟨⟨(R u7 Z303 7),(R Z4054 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u22 Z1093 22),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z494,Z4133,Z494,Z494⟩,(R (R Z1469 u25 25) u157 157),Z2349,Z3317⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2484,Z3670⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3963 u91 91),(R Z61 u130 130),(R Z61 u130 130)⟩,Z922,(R u37 Z1913 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z332 71),Z4072,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R Z2218 u105 105),(R u57 Z3011 57)⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,Z1554,Z2372,Z3373⟩,⟨(R u71 Z746 71),Z1751,(R (R Z2563 u58 58) u178 178),Z3767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3983 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u56 (R u22 Z2768 22) 56)⟩,⟨⟨(R u71 Z364 71),Z4091,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1191 56),(R Z2272 u124 124),Z3168⟩,⟨Z598,Z1574,Z2401,Z3449⟩,⟨Z774,Z1814,Z2610,Z3899⟩⟩,⟨⟨⟨Z181,(R Z4036 u91 91),Z181,Z181⟩,(R u22 Z1030 22),Z2055,(R u56 Z2815 56)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2329,(R (R Z3234 u64 64) u191 191)⟩,⟨Z664,Z1639,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3611⟩,⟨Z800,Z1861,Z2650,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z877 22),(R u101 Z1896 101),Z2683⟩,⟨⟨(R u7 Z311 7),(R Z4058 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R u22 Z1099 22) u150 150),(R (R Z2168 u105 105) u122 122),(R u57 Z2919 57)⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,(R u22 Z1502 22),Z2356,Z3321⟩,⟨(R u7 Z719 7),Z1724,(R u57 Z2490 57),Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,(R u101 Z1933 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z336 7),Z4078,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1558,Z2377,Z3385⟩,⟨Z758,Z1755,Z2580,Z3820⟩⟩,⟨⟨⟨Z153,Z3987,Z153,Z153⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u22 Z2772 22)⟩,⟨⟨(R u71 Z369 71),Z4099,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u22 Z1196 22),Z2276,(R (R Z3183 u58 58) u190 190)⟩,⟨Z605,Z1588,Z2411,Z3475⟩,⟨Z778,Z1822,(R Z2618 u179 179),(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z186,(R Z4040 u91 91),Z186,Z186⟩,(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),(R u57 Z2070 57),Z2843⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2335,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z673 u142 142),Z1652,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨Z804,Z1868,(R u56 Z2654 56),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z905 90),(R u101 (R Z1904 u69 69) 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4064 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,Z2185,(R u57 Z2924 57)⟩,⟨⟨Z514,Z4145,Z514,Z514⟩,(R u22 Z1509 22),Z2362,Z3325⟩,⟨(R u7 Z725 7),Z1729,(R u57 Z2503 57),Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z964 u81 81) u91 91),(R u101 Z1938 101),(R u56 (R u22 Z2757 22) 56)⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2254,(R u57 Z3112 57)⟩,⟨Z577,Z1563,Z2383,Z3412⟩,⟨Z764,Z1763,(R (R Z2589 u113 113) u122 122),Z3825⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z1019,(R u56 Z2025 56),(R (R Z2802 u86 86) u120 120)⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1200 56),(R u37 Z2287 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R Z623 u5 5),Z1606,Z2427,Z3506⟩,⟨Z785,(R (R Z1840 u44 44) u164 164),(R (R Z2642 u113 113) u123 123),Z3912⟩⟩,⟨⟨⟨Z247,(R Z4044 u91 91),Z247,Z247⟩,(R u22 Z1080 22),Z2086,(R Z2856 u120 120)⟩,⟨⟨Z481,Z4121,Z481,Z481⟩,(R u90 Z1432 90),Z2341,Z3293⟩,⟨(R Z678 u142 142),(R Z1656 u94 94),Z2467,Z3645⟩,⟨Z809,(R u37 Z1874 37),(R u60 (R u56 Z2658 56) 60),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3955,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R u37 Z1908 37),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z526,Z4151,Z526,Z526⟩,Z1516,Z2368,Z3352⟩,⟨(R u71 Z739 71),Z1735,Z2547,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,Z1958,(R u56 Z2764 56)⟩,⟨⟨(R Z360 u136 136),Z4087,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u22 Z1184 22),Z2262,(R u57 Z3123 57)⟩,⟨Z594,Z1568,Z2389,Z3427⟩,⟨Z770,Z1788,Z2600,Z3895⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,Z1023,(R u56 Z2030 56),(R u56 Z2808 56)⟩,⟨⟨Z444,Z4107,Z444,Z444⟩,Z1225,(R u101 Z2304 101),Z3226⟩,⟨Z652,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,Z3599⟩,⟨Z794,Z1846,(R (R Z2646 u113 113) u123 123),Z3916⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4050 u93 93),(R u22 Z267 22),(R u22 Z267 22)⟩,(R u22 Z1085 22),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2869 56)⟩,⟨⟨(R u90 Z485 90),Z4129,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1450,Z2345,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1666 1) 37),Z2477,Z3663⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),(R u60 Z2662 60),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3944 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,Z868,(R u101 Z1891 101),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),(R Z4055 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u22 Z1094 22),(R (R Z2164 u105 105) u122 122),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,(R (R Z1470 u25 25) u157 157),Z2351,Z3318⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2485,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3964 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R u37 Z1914 37),(R Z2722 u181 181)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4073,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,Z1555,Z2373,Z3375⟩,⟨(R u71 Z748 71),Z1752,(R (R Z2565 u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z993 u148 148),(R u101 (R u71 Z1988 71) 101),(R u56 (R u22 Z2769 22) 56)⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u22 Z1193 22),(R Z2273 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z599,Z1577,Z2404,Z3469⟩,⟨Z775,Z1818,Z2613,Z3900⟩⟩,⟨⟨⟨Z182,(R Z4037 u91 91),Z182,Z182⟩,(R u22 Z1032 22),(R Z2060 u120 120),Z2817⟩,⟨⟨Z458,Z4114,Z458,Z458⟩,Z1358,Z2330,(R (R Z3235 u64 64) u191 191)⟩,⟨Z665,Z1640,(R (R Z2457 u44 44) u176 176),Z3613⟩,⟨Z801,Z1865,Z2651,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,(R u101 Z1898 101),Z2689⟩,⟨⟨(R u7 Z314 7),(R Z4059 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u22 Z1100 22) u150 150),(R Z2169 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1503,Z2358,Z3322⟩,⟨(R u7 Z720 7),Z1726,(R u57 Z2493 57),Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R u101 Z1935 101),Z2753⟩,⟨⟨(R u7 Z338 7),Z4079,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2250,(R u57 Z3106 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1559,Z2379,Z3386⟩,⟨Z759,Z1758,Z2583,Z3821⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z1008,Z2011,(R u22 Z2773 22)⟩,⟨⟨(R u1 Z389 1),Z4100,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 (R u22 Z1197 22) 56),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z609,Z1589,Z2414,Z3500⟩,⟨Z779,Z1825,(R Z2619 u179 179),(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z187,(R Z4041 u91 91),Z187,Z187⟩,(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),(R u57 Z2074 57),Z2847⟩,⟨⟨(R u90 Z478 90),Z4118,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2336,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z675 u142 142),(R Z1653 u94 94),Z2462,Z3639⟩,⟨Z805,Z1869,(R u60 Z2655 60),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1905,Z2700⟩,⟨⟨(R u71 Z319 71),Z4065,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1132 7),Z2188,(R u57 Z2926 57)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1510,Z2365,Z3327⟩,⟨(R Z728 u143 143),Z1730,(R u57 Z2506 57),Z3750⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R (R Z967 u81 81) u91 91),(R u101 Z1939 101),Z2758⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1177,Z2256,(R u57 Z3116 57)⟩,⟨Z582,Z1564,Z2385,Z3413⟩,⟨Z765,Z1765,(R (R Z2591 u113 113) u122 122),Z3854⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z1020,(R u56 Z2027 56),(R (R Z2803 u86 86) u120 120)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4104,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,(R u56 Z1201 56),(R u37 Z2290 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z629,Z1608,Z2430,Z3519⟩,⟨Z787,(R (R Z1842 u44 44) u164 164),(R Z2643 u113 113),Z3913⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4045 u91 91),(R u22 Z261 22),(R u22 Z261 22)⟩,(R u22 Z1081 22),Z2117,(R u56 Z2862 56)⟩,⟨⟨(R u90 Z482 90),Z4122,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1434 90),Z2342,Z3294⟩,⟨(R Z699 u94 94),Z1657,Z2470,Z3647⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R u56 Z2659 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,(R u37 Z1909 37),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z328 71),Z4069,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4152,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u22 Z1520 22),Z2369,Z3353⟩,⟨(R u71 Z740 71),Z1737,Z2551,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R u37 (R u7 Z1962 7) 37),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z361 71),Z4088,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 (R u22 Z1186 22) 56),Z2264,(R u57 Z3124 57)⟩,⟨Z595,Z1569,Z2392,Z3443⟩,⟨Z771,Z1791,Z2604,Z3896⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,(R u22 Z1025 22),(R u56 Z2031 56),(R u56 Z2810 56)⟩,⟨⟨Z447,Z4108,Z447,Z447⟩,(R (R Z1231 u86 86) u120 120),(R u101 Z2311 101),Z3231⟩,⟨Z653,(R (R Z1630 u64 64) u160 160),Z2439,Z3601⟩,⟨Z796,Z1848,Z2647,Z3918⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4051 u93 93),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u22 Z1087 22),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u56 Z2875 56)⟩,⟨⟨(R u90 Z486 90),Z4130,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1451,Z2346,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1672 1) 37),Z2480,Z3665⟩,⟨(R u1 Z827 1),(R u37 Z1885 37),Z2663,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u22 Z871 22),(R u101 Z1892 101),Z2676⟩,⟨⟨(R u7 Z305 7),(R Z4056 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u22 Z1097 22) u150 150),(R (R Z2166 u105 105) u122 122),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z497,Z4135,Z497,Z497⟩,(R (R Z1472 u25 25) u157 157),Z2353,Z3319⟩,⟨(R u7 Z714 7),Z1712,Z2486,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u37 Z1915 37),(R u101 Z2729 101)⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,Z1556,Z2374,Z3382⟩,⟨(R u71 Z749 71),Z1753,(R (R Z2567 u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2770⟩,⟨⟨(R u71 Z367 71),Z4093,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u22 Z1194 22),(R Z2274 u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z600,Z1578,Z2406,Z3471⟩,⟨Z776,Z1819,(R Z2615 u179 179),(R Z3905 u91 91)⟩⟩,⟨⟨⟨Z184,(R Z4038 u91 91),Z184,Z184⟩,Z1041,(R Z2061 u120 120),Z2821⟩,⟨⟨(R Z461 u26 26),Z4115,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨Z668,Z1650,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨Z802,Z1866,(R u60 (R u56 Z2652 56) 60),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3949,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u22 Z883 22),(R u101 Z1899 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z315 7),(R Z4060 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u22 Z1101 22) u150 150),Z2170,(R u57 Z2921 57)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1504,Z2359,Z3323⟩,⟨(R u7 Z722 7),Z1727,(R u57 Z2497 57),Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R u101 Z1936 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z339 7),Z4080,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2251,(R u57 Z3110 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1560,Z2380,Z3388⟩,⟨Z761,Z1760,Z2586,Z3823⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,Z1017,Z2022,Z2784⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 (R u22 Z1198 22) 56),(R u37 Z2284 37),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z620 u5 5),(R (R Z1600 u91 91) u93 93),Z2418,Z3501⟩,⟨Z780,Z1831,Z2630,Z3909⟩⟩,⟨⟨⟨Z188,(R Z4042 u91 91),Z188,Z188⟩,(R u22 Z1077 22),(R u57 Z2076 57),Z2850⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,(R (R Z1367 u25 25) u155 155),Z2339,(R Z3262 u123 123)⟩,⟨(R Z676 u142 142),(R Z1654 u94 94),Z2463,Z3641⟩,⟨Z806,Z1870,(R u60 Z2656 60),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z910 90),(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z320 71),Z4066,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R (R Z2191 u44 44) u171 171),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,(R u22 Z1514 22),Z2366,Z3328⟩,⟨(R u71 Z733 71),Z1732,Z2511,Z3752⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R (R Z969 u81 81) u91 91),(R u101 Z1940 101),(R u22 Z2760 22)⟩,⟨⟨(R u7 Z343 7),Z4085,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,Z2258,(R u57 Z3117 57)⟩,⟨Z591,Z1565,Z2386,Z3424⟩,⟨Z768,Z1773,(R (R Z2592 u113 113) u122 122),Z3866⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z1021,(R u56 Z2028 56),Z2806⟩,⟨⟨Z440,Z4105,Z440,Z440⟩,(R u56 Z1202 56),(R u37 Z2291 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z646 u69 69) u73 73) u93 93),Z1609,Z2432,Z3521⟩,⟨Z790,(R (R Z1843 u44 44) u164 164),(R (R Z2644 u113 113) u123 123),Z3914⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z4048 u91 91),(R u22 Z263 22),(R u22 Z263 22)⟩,(R u22 Z1082 22),Z2126,(R u56 Z2863 56)⟩,⟨⟨(R u90 Z483 90),Z4123,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1437,Z2343,Z3300⟩,⟨(R Z701 u94 94),(R Z1658 u94 94),Z2472,Z3651⟩,⟨(R u1 Z817 1),(R u37 Z1876 37),(R u56 Z2660 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z4070,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2203,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4153,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R Z1523 u26 26),Z2370,Z3359⟩,⟨(R u71 Z742 71),Z1749,Z2560,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z976,(R u37 (R u7 Z1971 7) 37),(R u56 (R u22 Z2766 22) 56)⟩,⟨⟨(R u71 Z362 71),Z4089,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,Z2267,Z3158⟩,⟨Z596,Z1571,Z2394,Z3445⟩,⟨Z772,Z1799,Z2606,Z3897⟩⟩,⟨⟨⟨Z164,(R (R Z4034 u91 91) u93 93),Z164,Z164⟩,(R u22 Z1027 22),Z2033,(R u56 Z2811 56)⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,(R u90 (R u89 Z1316 89) 90),(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z656,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3604⟩,⟨Z797,Z1852,(R u56 Z2648 56),Z3919⟩⟩,⟨⟨⟨Z284,(R Z4052 u93 93),Z284,Z284⟩,(R u22 Z1088 22),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z488 u73 73),Z4131,(R Z488 u73 73),(R Z488 u73 73)⟩,Z1463,Z2347,(R (R Z3315 u120 120) u124 124)⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2482,Z3666⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 (R Z1888 u5 5) 37),(R u60 (R u56 Z2664 56) 60),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z876 22),(R u101 Z1895 101),Z2677⟩,⟨⟨(R u7 Z306 7),(R Z4057 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u22 Z1098 22) u150 150),(R (R Z2167 u105 105) u122 122),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R (R Z1473 u25 25) u157 157),Z2354,Z3320⟩,⟨(R u7 Z716 7),Z1723,Z2487,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R Z1931 u166 166),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z335 7),Z4077,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),(R Z2221 u123 123),(R u57 Z3014 57)⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,Z1557,Z2375,Z3384⟩,⟨(R u71 Z751 71),Z1754,Z2579,Z3818⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u22 Z2771 22)⟩,⟨⟨(R u71 Z368 71),Z4094,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 (R u22 Z1195 22) 56),(R Z2275 u124 124),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z602,Z1579,Z2408,Z3472⟩,⟨Z777,Z1821,(R Z2616 u179 179),(R Z3906 u91 91)⟩⟩,⟨⟨⟨Z185,(R Z4039 u91 91),Z185,Z185⟩,(R Z1049 u5 5),(R u57 Z2067 57),Z2832⟩,⟨⟨(R Z464 u26 26),Z4116,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2333,(R (R Z3258 u123 123) u125 125)⟩,⟨Z671,Z1651,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨Z803,Z1867,(R u56 Z2653 56),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z3950,Z35,Z35⟩,(R u90 Z904 90),(R u101 Z1901 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z316 7),(R Z4063 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u22 Z1102 22) u150 150),Z2181,(R u57 Z2923 57)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R u22 Z1508 22),Z2361,Z3324⟩,⟨(R u7 Z723 7),Z1728,(R u57 Z2499 57),Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3970,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u101 Z1937 101),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),Z2253,(R u57 Z3111 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1562,Z2382,Z3390⟩,⟨Z762,Z1761,(R (R Z2588 u113 113) u122 122),Z3824⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,Z1018,(R u56 Z2023 56),Z2796⟩,⟨⟨(R u1 Z396 1),Z4102,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1199,(R u37 Z2285 37),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R Z621 u5 5),(R (R Z1605 u91 91) u93 93),Z2420,Z3505⟩,⟨Z782,(R (R Z1839 u44 44) u164 164),(R (R Z2641 u113 113) u123 123),Z3910⟩⟩,⟨⟨⟨Z190,(R Z4043 u91 91),Z190,Z190⟩,(R u22 Z1078 22),(R u57 Z2080 57),(R Z2855 u120 120)⟩,⟨⟨(R u90 Z480 90),Z4120,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u90 Z1431 90),Z2340,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z677 u142 142),(R Z1655 u94 94),Z2465,Z3644⟩,⟨Z808,(R u37 Z1873 37),Z2657,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z913 u81 81) u86 86),(R u37 Z1907 37),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z321 71),Z4067,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R u22 Z1515 22),Z2367,Z3351⟩,⟨(R u71 Z736 71),Z1734,Z2541,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,(R u101 Z1941 101),(R u22 Z2762 22)⟩,⟨⟨(R u7 Z344 7),Z4086,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u22 Z1183 22),Z2260,(R u57 Z3118 57)⟩,⟨Z593,Z1566,Z2388,Z3425⟩,⟨Z769,Z1787,Z2594,Z3868⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z1022,Z2029,(R u56 Z2807 56)⟩,⟨⟨Z441,Z4106,Z441,Z441⟩,Z1213,(R Z2299 u173 173),Z3211⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3524⟩,⟨Z791,(R (R Z1844 u44 44) u164 164),(R Z2645 u123 123),Z3915⟩⟩,⟨⟨⟨(R u22 Z264 22),(R Z4049 u91 91),(R u22 Z264 22),(R u22 Z264 22)⟩,(R u22 Z1083 22),Z2135,(R u56 Z2866 56)⟩,⟨⟨Z484,Z4128,Z484,Z484⟩,(R (R Z1445 u91 91) u124 124),Z2344,Z3306⟩,⟨(R Z702 u94 94),Z1659,Z2474,Z3661⟩,⟨(R u1 Z821 1),(R u37 Z1879 37),(R u60 Z2661 60),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R u37 Z1911 37),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z331 71),Z4071,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R (R Z2217 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1553,Z2371,Z3372⟩,⟨(R u71 Z745 71),Z1750,(R (R Z2562 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3982 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z363 71),Z4090,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1189 56),(R Z2270 u124 124),Z3167⟩,⟨Z597,Z1572,Z2398,Z3446⟩,⟨Z773,Z1813,Z2607,Z3898⟩⟩,⟨⟨⟨Z179,(R Z4035 u91 91),Z179,Z179⟩,(R u22 Z1028 22),Z2048,(R u56 Z2813 56)⟩,⟨⟨Z453,Z4112,Z453,Z453⟩,(R u90 (R u89 Z1322 89) 90),(R (R Z2325 u105 105) u125 125),(R (R Z3233 u64 64) u191 191)⟩,⟨Z663,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2450,Z3610⟩,⟨Z798,Z1858,(R u60 Z2649 60),Z3920⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R Z4053 u93 93),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u22 Z1091 22),(R (R Z2142 u58 58) u170 170),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,(R (R Z1468 u25 25) u157 157),Z2348,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1678 1) 37),Z2483,Z3668⟩,⟨Z864,(R u101 Z1889 101),(R u60 (R u56 Z2665 56) 60),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
