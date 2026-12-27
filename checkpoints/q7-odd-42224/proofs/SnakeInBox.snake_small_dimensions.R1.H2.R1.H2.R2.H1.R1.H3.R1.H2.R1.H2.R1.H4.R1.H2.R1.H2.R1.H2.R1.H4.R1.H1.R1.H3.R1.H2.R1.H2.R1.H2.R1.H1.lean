import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12617949332) (lf 12986944728738600517712) (lf 3441023)) (node (lf 98966516727957) (lf 69823350956091) (lf 68727060930667) (lf 10469998620)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 17114800321) (lf 116561118134336)) (node (lf 89462576903014139050622984) (lf 53332287332425) (lf 3506497) (lf 16107143280))) (node (node (lf 22541666164741) (lf 104465886920854) (lf 13134568226422339960868) (lf 13422878792)) (node (lf 963857191877664902) (lf 140200551866551) (lf 62129856929895) (lf 98967589650476)) (node (lf 123705863905425) (lf 15906480325) (lf 3547567) (lf 1015875)) (node (lf 58827831894059) (lf 119311307448473) (lf 3408215) (lf 58827831894059))) (node (node (lf 9887797112474236461060) (lf 1414164371881812010) (lf 62129454243913) (lf 1106044)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 13577312605488510992432) (lf 109963242962996)) (node (lf 55528088969221) (lf 62127843385361) (lf 3522841) (lf 16643981391)) (node (lf 11745452199) (lf 68725987057755) (lf 3539297) (lf 11745452199))) (node (node (lf 11879456905) (lf 68723839311901) (lf 132506789388457) (lf 10201563160)) (node (lf 2214846487) (lf 127008023060679) (lf 696373) (lf 116560447045686)) (node (lf 30239724216359) (lf 1540282755513507862) (lf 3391797) (lf 136353804124246)) (node (lf 91882494582086001678942224) (lf 53332690001951) (lf 3375481) (lf 91882494582086001678942224)))) (node (node (node (lf 4630618117) (lf 34638307581975) (lf 12986944727638820388896) (lf 10201653272)) (node (lf 30238247673875) (lf 69823350956079) (lf 62129722662957) (lf 102265856147496)) (node (lf 53328528777241) (lf 1794253) (lf 139654084690112) (lf 126456722931776)) (node (lf 89464347826477860678582280) (lf 66526963769369) (lf 3227973) (lf 17046683772))) (node (node (lf 40134926016521) (lf 35737953558569) (lf 1062977070777794724) (lf 14362001415)) (node (lf 84628054252200188107210772) (lf 9371810785588751483038) (lf 69826572574767) (lf 116559775957036)) (node (lf 2886000675) (lf 647239) (lf 3244301) (lf 125357748158536)) (node (lf 102815948431523) (lf 136903761928345) (lf 3539287) (lf 102815948431523))) (node (node (lf 1187975) (lf 104466155389082) (lf 62129454227529) (lf 94568200896536)) (node (lf 50031738724379) (lf 97926090784102505085681668) (lf 16175194289) (lf 117659824472116)) (node (lf 125905424130211) (lf 8855446076609906966672) (lf 3522845) (lf 117661971955796)) (node (lf 1450033) (lf 68725987057693) (lf 3457383) (lf 1450033))) (node (node (lf 1812111379) (lf 103916399665325) (lf 136905372803273) (lf 100066027552796)) (node (lf 6375596055) (lf 1646665) (lf 16712007896) (lf 126456051843126)) (node (lf 56628540203047) (lf 122060287959238) (lf 3424567) (lf 131956428636256)) (node (lf 106114751766697) (lf 105785658223678075989245982) (lf 3539321) (lf 106114751766697)))) (node (node (node (lf 188423) (lf 11437260579666835849238) (lf 1892581) (lf 11543830572)) (node (lf 47832447000599) (lf 69823216705591) (lf 68726792429613) (lf 117659019165736)) (node (lf 53328528744465) (lf 1679437) (lf 3195139) (lf 139650862661696)) (node (lf 1044931881915957412) (lf 119311441764505) (lf 3457353) (lf 1044931881915957412))) (node (node (lf 110511187435657) (lf 66524279136297) (lf 1612345848116068390) (lf 15301640199)) (node (lf 84122774184073) (lf 11806208975238779568160) (lf 8855513644349823500462) (lf 126455380754476)) (node (lf 11476983971) (lf 1695943) (lf 3260687) (lf 13422788680)) (node (lf 90673421238059478307651620) (lf 6241869851) (lf 3318163) (lf 90673421238059478307651620))) (node (node (lf 1433735) (lf 35738222026781) (lf 62129453998121) (lf 109961363914776)) (node (lf 119859250970779) (lf 125908377247941) (lf 991333) (lf 131953475846196)) (node (lf 99517413531813) (lf 120960776315076) (lf 3457321) (lf 131955623329876)) (node (lf 35737416605737) (lf 123709890928845) (lf 3375473) (lf 35737416605737))) (node (node (lf 15944596496389) (lf 106115557138589) (lf 8855486620552901755048) (lf 10469629980)) (node (lf 14966595743) (lf 99135754527523827993837576) (lf 210015244632126) (lf 139650191573046)) (node (lf 127005875298467) (lf 122060220711062) (lf 3359035) (lf 131956697071716)) (node (lf 132504104607913) (lf 140202699612375) (lf 3391869) (lf 132504104607913)))) (node (node (node (lf 1237127) (lf 12752183462) (lf 1892515) (lf 12214919222)) (node (lf 118208171548823) (lf 106115691405495) (lf 132507057823949) (lf 131952670539816)) (node (lf 106113677910169) (lf 5167947789) (lf 3293443) (lf 15301640259)) (node (lf 1044931881915941000) (lf 136903762043033) (lf 3244363) (lf 1044931881915941000))) (node (node (lf 900803498022609030) (lf 35737953443865) (lf 1908841) (lf 16107233392)) (node (lf 7969714099905612644488) (lf 12953575613) (lf 62129856946225) (lf 100067638165556)) (node (lf 29139809902627) (lf 53331750395977) (lf 3375385) (lf 15301640271)) (node (lf 3154468903) (lf 14832853147) (lf 3440993) (lf 3154468903))) (node (node (lf 3288473613) (lf 35738221977629) (lf 136904835915977) (lf 125354526933016)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 1024085) (lf 102266795671606)) (node (lf 1026915284316102818) (lf 120960574849172) (lf 3309867) (lf 123159664394326)) (node (lf 35737416572945) (lf 1826911) (lf 3482023) (lf 35737416572945))) (node (node (lf 99516339658901) (lf 1564735) (lf 1958123) (lf 125354795368476)) (node (lf 12819095703) (lf 110514274869385) (lf 17114587327) (lf 126456320278586)) (node (lf 1384489) (lf 53332287348809) (lf 3375425) (lf 131956831289446)) (node (lf 33538661720085) (lf 53332690051161) (lf 3539325) (lf 33538661720085))))) (node (node (node (node (lf 1335431) (lf 12148048020) (lf 12986944728738600517664) (lf 3473791)) (node (lf 116558702772373) (lf 35738356211759) (lf 62129722712109) (lf 94569274638376)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 16712081633) (lf 117660629778496)) (node (lf 89464347826477860678582308) (lf 53332287332377) (lf 3522881) (lf 139654083887216))) (node (node (lf 40133852209157) (lf 35737953558581) (lf 15638241477) (lf 1695879)) (node (lf 963870386419851398) (lf 140200551866527) (lf 69826572574827) (lf 100067101294636)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 3383707) (lf 116561655005256)) (node (lf 10994736874783114616866) (lf 136903762026649) (lf 3424599) (lf 10994736874783114616866))) (node (node (lf 112711552966797) (lf 1414164371881811994) (lf 62129454243881) (lf 17046757502)) (node (lf 1269787) (lf 565315) (lf 13577312605488510795824) (lf 12080242740)) (node (lf 55528894341157) (lf 62128917192721) (lf 3195163) (lf 16644694136)) (node (lf 12819226791) (lf 53332555816989) (lf 3391845) (lf 12819226791))) (node (node (lf 14026940553) (lf 68723570810909) (lf 136904835899593) (lf 92369446043676)) (node (lf 4228128799) (lf 963883583378350214) (lf 2039929) (lf 117659958689846)) (node (lf 56628003282983) (lf 1540279456911376406) (lf 3522869) (lf 14362312790)) (node (lf 97318524526761) (lf 69825498701855) (lf 3424633) (lf 97318524526761)))) (node (node (node (lf 4630683653) (lf 1396149973103861798) (lf 15101321437) (lf 10469212167)) (node (lf 47830433718291) (lf 69823350956063) (lf 68727060930637) (lf 105564391079976)) (node (lf 53328528777233) (lf 1925325) (lf 136355549806784) (lf 131954281152576)) (node (lf 89464347826477860678565896) (lf 123709622509781) (lf 3227975) (lf 89464347826477860678565896))) (node (node (lf 40134926082057) (lf 35737953558553) (lf 1892455) (lf 14362402902)) (node (lf 84628054252196339615170568) (lf 1581121) (lf 69826438324327) (lf 117659287601196)) (node (lf 11208532131) (lf 778319) (lf 3162383) (lf 126457259802696)) (node (lf 1053937981860438178) (lf 9150593986187843240136) (lf 3391835) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 1548349) (lf 62129454227497) (lf 98966247473176)) (node (lf 10404368998033204142098) (lf 117111747322053) (lf 16175177905) (lf 123157382692916)) (node (lf 99517413499043) (lf 1744981) (lf 3178785) (lf 123159530176596)) (node (lf 35737416622121) (lf 105181121517887267174711324) (lf 3506535) (lf 35737416622121))) (node (node (lf 1220629) (lf 103916399665309) (lf 136905372803241) (lf 105563585773596)) (node (lf 6375858207) (lf 44535120453701) (lf 1711436585126035516) (lf 131953610063926)) (node (lf 100616656707747) (lf 122060287959190) (lf 3473719) (lf 136354475212896)) (node (lf 97318390276241) (lf 123710025195735) (lf 3187075) (lf 97318390276241)))) (node (node (node (lf 319495) (lf 1396149973036613654) (lf 1925349) (lf 12080021511)) (node (lf 47832446984211) (lf 69823216705583) (lf 59930162339885) (lf 123156577386536)) (node (lf 53330676293657) (lf 6241787981) (lf 3227907) (lf 14227767363)) (node (lf 8560081976655523119240) (lf 136904298930391) (lf 3490121) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 35737953542185) (lf 13208364209916567142438) (lf 15301927012)) (node (lf 119307280507029) (lf 11806208975238779502624) (lf 9372026984762365821102) (lf 131952938975276)) (node (lf 1368227) (lf 1827023) (lf 3293455) (lf 14227767375)) (node (lf 90673421238059478307602444) (lf 6376087579) (lf 3342687) (lf 90673421238059478307602444))) (node (node (lf 1433759) (lf 68723839311931) (lf 66527500509225) (lf 116558433779736)) (node (lf 1286173) (lf 125358017413317) (lf 991317) (lf 136351522422836)) (node (lf 125905692598437) (lf 990910679573102740) (lf 3522857) (lf 136353669906516)) (node (lf 26941055115281) (lf 123709890928797) (lf 3408241) (lf 26941055115281))) (node (node (lf 29139004497941) (lf 106115557073053) (lf 7449976939) (lf 116558702215196)) (node (lf 10671579287) (lf 99135754527527676485877768) (lf 210015244501054) (lf 105565599039546)) (node (lf 127005875364007) (lf 1777753) (lf 3391803) (lf 136354743648356)) (node (lf 132503030800529) (lf 8265145767599913156766) (lf 3416479) (lf 132503030800529)))) (node (node (node (lf 1368199) (lf 12752183446) (lf 1925283) (lf 12483354682)) (node (lf 118209782161559) (lf 106115691372719) (lf 130307497500845) (lf 136350717116456)) (node (lf 88521223381137) (lf 14027432133) (lf 3350935) (lf 15435874371)) (node (lf 1400875) (lf 136904298930389) (lf 3260747) (lf 1400875))) (node (node (lf 900812294115631238) (lf 66524816023593) (lf 62129454243941) (lf 16643981319)) (node (lf 972865490711134356) (lf 12953575601) (lf 62129722695761) (lf 102266661453876)) (node (lf 24741763391493) (lf 62128917192781) (lf 3408153) (lf 15302516836)) (node (lf 7449468967) (lf 14967070875) (lf 3473761) (lf 7449468967))) (node (node (lf 82209907429036952849055752) (lf 68723839311925) (lf 136904835915945) (lf 126454038577176)) (node (lf 121508719763613) (lf 98530627489893313900199942) (lf 1024053) (lf 105565330604086)) (node (lf 1368103) (lf 990910679573102740) (lf 3391789) (lf 125358687682646)) (node (lf 62126769446953) (lf 53332690034775) (lf 3506545) (lf 62126769446953))) (node (node (lf 117108525703317) (lf 35738356244535) (lf 16040943787) (lf 126454307012636)) (node (lf 14966579351) (lf 128106595131529) (lf 140203706269886) (lf 131953878499386)) (node (lf 26940786663461) (lf 66526963769431) (lf 3408193) (lf 136354877866086)) (node (lf 11363464596172608667668) (lf 53332690051153) (lf 3359103) (lf 11363464596172608667668))))) (node (node (node (node (lf 1327238) (lf 103366241058964) (lf 12986944728738600452128) (lf 3506559)) (node (lf 116560313417877) (lf 35738356211743) (lf 68727060930661) (lf 98967321215016)) (node (lf 53330676293663) (lf 876635) (lf 16712081601) (lf 123158187999296)) (node (lf 89464347790445215167578120) (lf 66526963769417) (lf 3547567) (lf 16644014200))) (node (node (lf 22541666230281) (lf 31339772813353) (lf 15369543845) (lf 14227767303)) (node (lf 1253401) (lf 140200551833775) (lf 69826572574823) (lf 102266124582956)) (node (lf 1335331) (lf 15906611405) (lf 3178761) (lf 117661166649416)) (node (lf 10994736881380318601250) (lf 136904298930377) (lf 3473751) (lf 10994736881380318601250))) (node (node (lf 112161729937549) (lf 104466222637226) (lf 66527500754985) (lf 85772107743256)) (node (lf 32437673631771) (lf 581699) (lf 13577312605488242360368) (lf 13893009460)) (node (lf 95119098552483) (lf 101553310987325458780586000) (lf 3277083) (lf 1015887)) (node (lf 16040452263) (lf 53332555767837) (lf 3359079) (lf 16040452263))) (node (node (lf 14027071633) (lf 68723570745373) (lf 136904835899561) (lf 94568469331996)) (node (lf 6375612447) (lf 1035941177416278150) (lf 1693419987324829752) (lf 123157516910646)) (node (lf 56628540153895) (lf 12617996333166656798742) (lf 3359031) (lf 125359358771296)) (node (lf 106114751783081) (lf 69825364451415) (lf 3449251) (lf 106114751783081)))) (node (node (node (lf 1105927) (lf 1396149973103861782) (lf 15101304993) (lf 10470088732)) (node (lf 30238650343447) (lf 34638576148527) (lf 68727060930605) (lf 109962437656616)) (node (lf 53330676293661) (lf 1925339) (lf 3162371) (lf 136352327729216)) (node (lf 92919941079177) (lf 119311441764553) (lf 3342663) (lf 92919941079177))) (node (node (lf 79791760605864921497911300) (lf 66524816023607) (lf 1612349146718330950) (lf 15033171975)) (node (lf 84628054252200188107210760) (lf 96716463925156082222497824) (lf 69826438291503) (lf 123156845821996)) (node (lf 11476967587) (lf 909391) (lf 3211535) (lf 131954818023496)) (node (lf 1417261) (lf 1794139) (lf 3277149) (lf 1417261))) (node (node (lf 1433745) (lf 35738222026805) (lf 66527500738601) (lf 100065759117336)) (node (lf 120409073885339) (lf 125907840344261) (lf 8892402629997261095088) (lf 125356405981236)) (node (lf 125905692565667) (lf 121510599237781) (lf 3375401) (lf 125358553464916)) (node (lf 62125695688745) (lf 123709890978005) (lf 3539303) (lf 62125695688745))) (node (node (lf 15944596496403) (lf 103916399599773) (lf 136904835670185) (lf 10469531676)) (node (lf 10805829783) (lf 44535120437257) (lf 2089087) (lf 136351656640566)) (node (lf 100617059377319) (lf 118761685827734) (lf 3506487) (lf 15033401440)) (node (lf 132503030833321) (lf 140202833862875) (lf 3219847) (lf 132503030833321)))) (node (node (node (lf 581639) (lf 105015642742935) (lf 1876131) (lf 12080701492)) (node (lf 47832447049751) (lf 69823216705567) (lf 132507057873125) (lf 125355600674856)) (node (lf 53330676293649) (lf 7315529805) (lf 3252619) (lf 14362001475)) (node (lf 1044928033423917192) (lf 136903762043081) (lf 3162443) (lf 1044928033423917192))) (node (node (lf 110512261243017) (lf 35737953542169) (lf 16040911047) (lf 15436144742)) (node (lf 119307280507017) (lf 11806208975238511067168) (lf 1974385) (lf 136350985551916)) (node (lf 1400995) (lf 1958095) (lf 3326223) (lf 14228774996)) (node (lf 8707655931444491223180) (lf 1558297154291458074) (lf 3375457) (lf 8707655931444491223180))) (node (node (lf 927837191354318982) (lf 68723570860085) (lf 136904835916005) (lf 117657945423896)) (node (lf 51129237020685) (lf 125358554316997) (lf 991285) (lf 12080611380)) (node (lf 125906229469349) (lf 120960776315028) (lf 3162411) (lf 14228095060)) (node (lf 62125695672361) (lf 121510330736797) (lf 3441009) (lf 62125695672361))) (node (node (lf 46731190542357) (lf 103915996946589) (lf 7315742763) (lf 117658213859356)) (node (lf 12819095707) (lf 99135754527527676485861384) (lf 1720444884026638398) (lf 123157785346106)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3522875) (lf 15301836900)) (node (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3473789) (lf 8855301943827497320592)))) (node (node (node (lf 1630343) (lf 12282282134) (lf 128658297356450) (lf 12886007872)) (node (lf 118209782210711) (lf 106115691372703) (lf 1080994218401956012) (lf 11275305000)) (node (lf 106113677893785) (lf 15906513101) (lf 3449251) (lf 16107044931)) (node (lf 32438747504683) (lf 123709622493337) (lf 3178833) (lf 32438747504683))) (node (node (lf 1155085) (lf 66524816023577) (lf 57731273498697) (lf 16644104312)) (node (lf 972861642219094152) (lf 12953559217) (lf 62129722695729) (lf 105565196386356)) (node (lf 55528357437477) (lf 62128917192777) (lf 3424537) (lf 15435874383)) (node (lf 12819243183) (lf 122060556427418) (lf 3490145) (lf 12819243183))) (node (node (lf 9731940489) (lf 35738221912093) (lf 136905372803301) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 827477) (lf 12214362166)) (node (lf 30239321546787) (lf 1761367) (lf 3522861) (lf 126458199326806)) (node (lf 62125695639569) (lf 69825498701915) (lf 3539313) (lf 62125695639569))) (node (node (lf 117110136316053) (lf 35738356244527) (lf 1941613) (lf 131951865233436)) (node (lf 14966841503) (lf 8560262142083443769540) (lf 17114800369) (lf 12483264570)) (node (lf 26940786663433) (lf 53332287348761) (lf 3440961) (lf 15436054630)) (node (lf 103366241058964) (lf 53332690018337) (lf 3383707) (lf 103366241058964))))) (node (node (node (node (lf 2483134469) (lf 1499191) (lf 12986944728738332016672) (lf 3539327)) (node (lf 1237015) (lf 69823350956087) (lf 62129722662989) (lf 100066832859176)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 16711950529) (lf 125357211287616)) (node (lf 89464347826474012186542088) (lf 53332287234073) (lf 3178821) (lf 139654620758136))) (node (node (lf 40133852274697) (lf 31339772813337) (lf 128108474179749) (lf 14228185172)) (node (lf 84626873552489231146975240) (lf 140200551833759) (lf 62129856897071) (lf 109962706092076)) (node (lf 2617548835) (lf 663631) (lf 3178765) (lf 123158724870216)) (node (lf 102816082665643) (lf 136904298930329) (lf 3490135) (lf 102816082665643))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 57731273269289) (lf 92369177608216)) (node (lf 32437539397651) (lf 1613893) (lf 13577312604388730732592) (lf 116560312827956)) (node (lf 99517145063587) (lf 132505178546321) (lf 3391773) (lf 1695868)) (node (lf 16040583343) (lf 68725987057741) (lf 3424615) (lf 16040583343))) (node (node (lf 1543675923) (lf 106115557187765) (lf 128108474212521) (lf 98966515908636)) (node (lf 6375596059) (lf 1035945575865442438) (lf 16712016089) (lf 125356540198966)) (node (lf 56628540137507) (lf 119311441649815) (lf 3408183) (lf 126458870415456)) (node (lf 132503030849705) (lf 69825364418591) (lf 3506553) (lf 132503030849705)))) (node (node (node (lf 73735) (lf 1396146674501730326) (lf 15101206689) (lf 11275395112)) (node (lf 47830836387863) (lf 34638576148511) (lf 62129722466349) (lf 116559507521576)) (node (lf 35736342700049) (lf 128657491869900) (lf 3187075) (lf 12885917760)) (node (lf 792726454291169416) (lf 136903762043093) (lf 3424585) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 31339772715033) (lf 1612349146718330918) (lf 15033491552)) (node (lf 84628054252200188107194376) (lf 11806208975238779568176) (lf 140203773452463) (lf 125355869110316)) (node (lf 1351843) (lf 1712335) (lf 3244303) (lf 136352864600136)) (node (lf 59926672416811) (lf 6376104027) (lf 3211615) (lf 59926672416811))) (node (node (lf 1302663) (lf 35738222026797) (lf 57731139051561) (lf 105563317338136)) (node (lf 119857371906203) (lf 125908377215173) (lf 1024121) (lf 126455917625396)) (node (lf 125906229436579) (lf 119311307415701) (lf 3424553) (lf 126458065109076)) (node (lf 62126769446959) (lf 121510733455517) (lf 3285391) (lf 62126769446959))) (node (node (lf 29138736029715) (lf 106115557138605) (lf 9150666052579048063176) (lf 109961632350236)) (node (lf 12819112095) (lf 99135754527527676485877828) (lf 210015244632158) (lf 12214829110)) (node (lf 127005875314855) (lf 999917878962077846) (lf 3522871) (lf 126459138850916)) (node (lf 106114751733905) (lf 140202833862871) (lf 3375485) (lf 106114751733905)))) (node (node (node (lf 1122439) (lf 104465886920854) (lf 1925351) (lf 12214255623)) (node (lf 100615985504407) (lf 96111964126363120197550110) (lf 130307900350637) (lf 126455112319016)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 3285391) (lf 15033172035)) (node (lf 1044931881915957384) (lf 119311441666201) (lf 3195211) (lf 1044931881915957384))) (node (node (lf 756688309946753158) (lf 66524816023605) (lf 1071984270166769830) (lf 16107044871)) (node (lf 720660063086346376) (lf 11806208974138999439392) (lf 62129856946257) (lf 11543740460)) (node (lf 1351717) (lf 1712209) (lf 3490065) (lf 15033172047)) (node (lf 8707709974640019669132) (lf 14967087323) (lf 3408225) (lf 8707709974640019669132))) (node (node (lf 1187857) (lf 35738221977645) (lf 136905372803303) (lf 123155503644696)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1024101) (lf 139650057355316)) (node (lf 125906229502117) (lf 118761551593620) (lf 3195179) (lf 139652204838996)) (node (lf 62126769446957) (lf 1008927827197264028) (lf 3457393) (lf 62126769446957))) (node (node (lf 29138736029701) (lf 864795044787617948) (lf 7449960491) (lf 123155772080156)) (node (lf 14966579355) (lf 128106595147973) (lf 17114718399) (lf 125356808634426)) (node (lf 8486322024707295297670) (lf 48934106603545) (lf 3277119) (lf 139653278580836)) (node (lf 1482805) (lf 1843297) (lf 3506557) (lf 1482805)))) (node (node (node (lf 1122313) (lf 104465886920854) (lf 1876069) (lf 1105987)) (node (lf 819742003801809030) (lf 105015911309487) (lf 1957999) (lf 139649252048936)) (node (lf 106113677861009) (lf 14832738501) (lf 3482023) (lf 16643981379)) (node (lf 58827831877675) (lf 136903762026697) (lf 3359063) (lf 58827831877675))) (node (node (lf 24740957921293) (lf 1531963) (lf 57731273498665) (lf 1015815)) (node (lf 972865490711134344) (lf 12953559201) (lf 13577312605488510992464) (lf 12080144436)) (node (lf 29139809902597) (lf 53331750363153) (lf 3473689) (lf 16107823216)) (node (lf 16040468655) (lf 1810525) (lf 3514795) (lf 16040468655))) (node (node (lf 10805715081) (lf 68723839311917) (lf 132506789388489) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 827445) (lf 109963377180726)) (node (lf 56627600613411) (lf 1540282755513507910) (lf 3178801) (lf 131955757547606)) (node (lf 62126769446929) (lf 69825498701911) (lf 3252619) (lf 62126769446929))) (node (node (lf 117110136348821) (lf 35738356244511) (lf 62129722712165) (lf 136349911810076)) (node (lf 1318945) (lf 8560262138234951729288) (lf 17114800353) (lf 109964048269376)) (node (lf 57727649128487) (lf 48934106505241) (lf 3473729) (lf 136355548954736)) (node (lf 12617949348) (lf 53332689952801) (lf 3408255) (lf 12617949348))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6405040a38032028a04fc019013d05d600d8174866b0cd42584177803605da199c33307e912ce19a84b287e70ccc1f947cf80321f3a2fec09106c114c629880468a23144400045758b0a15d22b8c5fd0ae1240630e812f0009125e24d8497061d23fe3ec85e091fb0f641b445c58bfa171421648fb8032006c10b43e587ce0f943f848f987b223de24f84fa8a97152c02342eb88020bac1af454b8a5617ac2a548f582a610a2479c4a5085d173e0ad820a86df0b841b745318b9e14c23e8c5fd0fa123c600f80bc91df104437448ed8c6a001214ec03304320a6e14e829b00a907be00d801d086d07960f781e491d720c410c42a7854a0a9c02a48e9813602fa470c2a711c11246248848d0ee1239e00c800491cb0cf426348e3843205b402a88e1812e086a46fc4110eb9237604388db87b20daa46cc3db06bd14362f5850d000116262ef85888b47100c28ec51d0b45235e26c875691ab135c3bb48d391721e9c15848d184d20812467c4e908d21422466c0ad11320ada465c4e10ead23262698756918f0cfc179482b843a086c0e1882a918b133c3c448c385f600e2460c3a908da00d417f42ad845609ec15688bf8f4e22e2044c08d0112145245ec27503fd0dc61ec8370917705ac3f648b98122083245bc2d9086115061c388a28a7b179429e45218a421502296c52d008d22d616c842c916701f4100456180fe0802291c523012215822a8c57d0ad2224228fc51f0aa122c6023859d0bd614aa457c16f043122b6086879f8f3e1392455c79d0315153e2f2854e9153055c10248a783160ad43cec79d0a9d22963ce858e91470cf4204459984a2228a183c599060d228e08382b09143026c1b6489f8136086a44ec16b043104ee09d818a8b37093c1574517860e145c2cd428d82c20a34105489b82ca10c244cc79d0a79225e1c284e4912b114419e82f29127026c10e489182ca082a2cfc5fd0b3d223e13381fe9117134444543eb87d60da2446c287055d222e33c88898c1a1e8a443c1e700a9221620c80048b2b104433d450f8a1e16541834169894a0f7c27a416782d2059c28a41c5894a110c3c941bf838a06fc0cb440f81da103a441c291041922060d48244908b13643474833908a20ca43fc4a5097d165e2cb8306907711b441d84e10c9521f6125820090f7093c37e487982aa080a43bc4cf0da921d60d4824690e70f7c27947b78f6e0912438c079040121be03d80b886b70b3c1ad486d89b21982435c46d10d30e94274486789a61d2a432c4cf0ea90ece1d983b10809218e3ec85ee90c3065c09581988feb1fd42e2485f874601ec05e48538c7a214c369485d89b61a0242dc2a10435216627084db0ea9215e12b825b0d6d215631e88538f4620ba428c41b061d210e42186c709ba1b32427c14903292136269869a9097104434b48498c1e13443d186948a8f17cc2a3484782a207b40cc455f8abe0ada422c82105fe0c0416683489087137c270874c90831e54101479f8f3e0ada41fc4d30e9920f626e8772906720cc16a440f881e048a41dc8370ca520e62368837873e13a241ac083040520ce18082ff05960d22418c16b000920be26f8772905b006c002482382da208a415c0ef00a920a630e87a2904f0014412c16b0439208e14d821690430cbc19883008a9314842a441e583ca01522e1c5f30b85207e30a87a2903b051c0ff481b87520c6e23684e885ab0c0417f831b05a9147628e85b890330ea42744817875220221f7c3ef06d5205620886ce8a8717b42a148138af6156e2f9855a902318e4002480f8c7a0012406c1510405202e30a80049013118c274455f83f6157c2bd46118c2200122abc5ed0aad201e30487a2900b09bc0ff480387520e843a947358c4e1cd402a48018c3a001230dc61b00091ffe0aa81fe83e307c40cb47fd8e961d5c27f87528f7b1ef415747fb8fb216d207bc0f7019d1fe618f82d28fef04bc0ff47f58bfa17422b2c5650bfa14e23f9c4a709421fc602383070a5a17b42cb47ef861a0f5a3f6c219043a03e405047eb85621e9c10647e987a60d523d6c7ad0e611f9e20187e58b0216f62df85bc884f139c21383568fc70e8c27445f18be217cc2db45638c421cc426b85628fc3130427787df8fb217423eec15703fd1f2612581fe8f7b13c42fdc7bd0bf5160e2c187c909e5171e2f285c68adf14842b747db878a043420147a18f42080a3ecc5fd0bf51f5e11c82b48fab171c2f286008fa704d400245e38bca178a3e8c5c5085d1f3e079809e8f9b148c2cf83608f97041c15b47c98a42181a3e3c6010ad317942b447c582de086421b8417038e12ca3e1c3610f8318043dfc5e50b451ef62fe85788ac71e8c39445258a42158a016c047005a14ac2f585248f7701fc10247b984d608123dbc1a9000914d62c6851b808e146c29a47b58792100a3d9c56b0a3e172421747b1879a0f4418747af8be617c23d6c4d70e511eae0a580048f5317f42e247a78af21e962fe85648f47105400247a1829e001220ec12f08391e7e2f1879d8bca15f228ac001008e14442f6852c8a27000428a85128f3714842c14799810e08323cbc001060e144c2ef85988ac31594106455f8be615820f0c04703c214ac2f5855e8f2b051c002479382ca10ba3c8c09507c20d823c7c3c307b6100a3c6c2cf06a11e2e111822b0c95) (ReplayFast.packedGroup 6 0x10c2506c9f10801282e1f083db0fe12826050821a940f0a2414587f0940b110c25384c494071f642794a018562226405649ff867a110443f49fd82121ed24fdc45b086d27e61ca831a922f00a41a089f3122e13124fbc4a50512058c4fac91d0faa10ca4f9c44105b20bca4f8c51d06bd27be1b5821d038603f415449ed88762782479c43b11e527ae03e81570405145625288b486130c241db851493d309d410047c189e61f041b249e780fa080a4e0c25f055d1e4e4e08364887f10fc3c949e5867a101a4f1c36d06d203ec04f49e1894a10b22b6c56d13bf14dc1b049dd8fca101a3e1c219043a09e404387c309e9121e252899a88ff11fc24349db822a0ad24abc7a912ae10ba4ecc37d12ee1f342bc49d7867a114426249d5891213023ebc1130fad274e21685cb0a6e0d7a4e8c1db050e154444649cf810e029a498c3c5067a0e040868930939b053c0ff49cb86c224e405447b38886059425287b3041d272609984e9032206541cf80610071271e49c8362938b0424054434f88520d3c27449c38fb221ca2e6c2d90b99270629b85ca9327253c4cd4931881224c426346f793261bdc26b86fc8b7714642dd49bf8472076c48947f98ff20d524dec79d031126ee3d48430915722ac15b49b987420d5a4dbc285136b041415849b384b6094c35d461b84a6186a4d8c2b3135f131c4d6c52f0afd093e127824d0da926ae1c783688357070409881aa910f07cc44349a9850e08324d3c15104d207fa4d2c21b043a09e40ad82b5085e14ac2bf4535885e10b40b1853505b524de49b821a934701ec1aa451585a60d42047c02100e202ba045c08f011614522e6c44702ca08a421885cd0ade22424d0c2cf06ad1f7e27787df097d186e125825b04be1aec352861b03fd267e13a81ff133b052c2d8499b87be13ba434c0ad015e021c035821d0406056c09b81808fe7118c43447cb83b61f2a080c22f04721b6a062c0c50202035a19dc4c709820d0c19d87f293331f1c45c49978822265620a88ec903f207c36640e181c203a4201428f8dce10542df408d811a0a3a30dc14b0c35264e20a861a84ab094c12a86bc93230a44278498993121d924c7c8290e0d263633b82750d59262e20a8810931310542ec498782ae053c30849858e721c6431887f09307075c3414981894210b209dc0210275022610580890419088611080ac828300840a0818a92ff062c093818892fb134c3aa422184420622147c28f041922c6458834492f71d1c187497988221d3a4bbc11305611cfe39f830e92eb04ac10c497384a225c608682b092df0a042cd496d8022003c056432d864e0cb4262496b864e0cac203427d820609fc1584111839609f415740e5820603a4054405b8222016a071c0e301ca13ca254c32d065613ba02dc02503ba0d0c02d429587c60a52149c293095213c246dc08711b61a42031c2ff05fa018c01b4487890e0c1a4b4c2811239259e3ba8965882a175a4b1c3a5123d093e125824f12c307fc4afc6b712bb052c2eb495b8256175a4acc14f0bad255e0ad821892ab12942774295852a13ca3f0c443094a1f824a9c94b10792546252891d129f1f7c260494d8832203a4a5c415101d252614085988a4f10443a6450f836606c4020819f0a1e149a1b3c367043908860ad8087044114a62c48528926724cc1b6494785120a2c207494588ba210a4a1c28110e52506362830e927f062c0c4813702b6080c10e806b010e02aa49ec219043a03e4050493b8226041c33b49398b3e14e249bc21d038624d60958174926702741998368926316f42ed492f829e2002496c1c302e924ae26e87769253118c1ca84e8924f1f041af49258502248e15785fb12390f7619f833907b924861ca891f88b213a248ec4a509e1246e208877c9233103c2c582dc922f163c2ea491588221dca1eec3dd07c61fc2489c02b08a2062a0e9c1d3007e06ca488c4fd0f01243e20c85d6921b229417a490b84ea175c484c14b03fd241e32d84190b9100060008559034524163d288908b3707442cd489580560e1c44a408982c20574044490389ba1dd2461c1d5098d18ae263854f0ba90b1619485350589188e0eb84c68c4308a411586468c1b00fc19f805a8bfb058410545f38792043406b45ed81e6028a0e7c1cf09021fc22d9c51b0b650fb61f683bc8bd707a416045e5854209222efc3b9048d176631780048baf190400245c98c1200122dfc619000916c631380048b5718ac00245a78c1a00122cbc6330009164e32180048b23183c00243318c420012173c33105cd0b8e19882e285cb0cc417242df8c460012162c32905890b7619482dc85b70ca416d42c5858a0b7a16ec2c505b90b6e16282da808f16c402340018b6200022c5c5df0b1516162f685968a2317b428844b18bd612c22aac5eb0aa9154e2c285528abb16142ae458f8bca163a1dac5f3076915ce2f9857280b716fc02d45378b7e169a299c5bf0b2514be2ec85d68a5717642e445198bb216421dac5ab0769016e29b805a808f14cc02344b18a56011a207c52f008d000628c800085d70de4175408980220222016c00f00590fd61bb85fc80cb019420743e986560fa2164c2c305910b7e00a82de85bb005416e42db802a0b6a1a2c32706890d2600b88c28077005c01d4037802e00da01cc01700710cbe19783488143)) (q (ReplayFast.packedGroup 6 0x187430c822b0c112ad601c81949497087407c82188f17292c30444f789ee1e2c3274aab8e0e08ac3734aa589ae1dc2551c6331176165a53ec70304561b8a53cc6e504561c124e4c6e104561c024d8c113067a26c247ac81d0bad235e16c80910f2610b2324c387067a29c2257c2270a0213f427f84af0ca21984327865d0cae23d426b86590ffe1924322827504d62722324c4650c920f2408684110cb6235c26c865293930554330827709b2179432946498c36097c4d386488be30f2408685f091eb12bc32548d788820cf42748373071e102432a85b70b720b643d7858f09d60bbc16388f48ff31fe41ab44af8a02235c257845b044e292c17284f709ce27245264a5d94ba1b52525c0031499235e257822711ae292c52ac01900360872525c45b09ce0b9400289c9913a22ec27c836891af12bc23284ff09fa140427688d70e2208ac37548d7905a295452582270fda1c14383833d070e12140ff824b14e219ac26c87010bcb01fc10144af8a0212bc2f2882d14aa29e44e488d694f7105438349c99392200253cc22b051f135c1474a7182120f242f8c4090be213aa52ac155028e2004525c22b106b135c373482d8dde08ac38747ed8dfe08ac36f45e58fda051c2f288e7043917960a3882c814302842f247ed89d220d41c788310fda005c0ca483583fe1b1427e8501106a09d4418883b832201840fa46c582da0a9410c44af8a021b1435e843789b61c3a20bc16f086e12bc20b46c589d2140411a86d510760e3c362483b8a0208d427b86151176202a3fac75706ef13643c4429d8fea1302113c83b06ee0a7452582271072291453e4a4b86ee295214ec83b06ee0a745258839150e297a525c37710760a7441c84e114bd1b1626c8a5e853b0ddc5388a7909c211b43628a4b053929e615d8a77843220c600d883094e320e4535c8590d8d297e53c86c6853b29ec14e4a47894a121421d8627098209e42e882190f52056c5234993887612944c94a31851212b4278464b8cc2136c325483b86ee20ea18ec31d065d23d623e848d090a192447a86588c4f1214518437786ee29c22e5c06b04050dde1bb883913f2189c26c8aa886ef2aac1bb85cb0e1e14043c445cb86ee2aac41c85cb11af136438045cb8a02235a1bbca77154a2aac53589f9156a172c551888f0dee0a44283883906ee1d2452f827103fd297e339874b0212297a55ac4d914ef2aac4fc86ef10720c6c3aa83a50eda1c3c3b183df14ee0fd444787bf0dee18041488872956713643b14a6394c60862558c1470b552abe0a38610954f09ac1004a6f954e07fa535ca6f14d62a42537ca6f0cc22aae5378aaa955b051c4084aab845627e43778aa98c8222ec2eb4aa7828e1762551c147107216c2537ca6f04562a8c552c4d910721b82551c9f910721364313c627117616c2550c76309b21d223e1c7c3153f1d3453ac4d90ee91f0e26b8a7482d30f7c0b484a502b61f0a54ec70103ae1aa254dc4d7153313643a64a9784e2080254ac70903ae1ac2529c70703ae1aba2e5c4b508da13b45294169894a291c2e585c7010e180410d827902d12a4e2708754853b0a740cb4a918e1e2a3e28287808e2329b438884fd0e152a3628185070e152a2e38185050ebd2a263638a8789b21b5252ac6d510722952542c4db1507135c3664a81900214144084a7f8e2208ac3784a7d8dc2089c3634a7b802e006c0cb4a79846a1c0253bc6ef044e1b5453ac1470bad29ce26b86588f171e2c326486d90da194a538c66114df136441c865294db1404282878294d720e426c8a6694d31c14282876894cf1c04532c5050ea1298e0b585aa94c307fc101826b0105297e3a587550ce60f7c1e487fa94bb08d43874a5b891a1a8a52cc0910522084c3e3887294af05ac2eb4a5589b21b1a529c4e9074a1422528c701149f13643874a4589b21bba27bc4f7148a1b6a27bc23509ed293640582351001292e0b5880a94931bbc4efc4d90dc1172e1ef84a5148e277c2e542138522084a523c43b085d0dde1c185070e02193c1bb87028707291c1c1874b06fa1d221c1c38306ee1d62523c6530cae0dd432a4a458d7a089c32741cf83be035c27580c9039d13de3c586b881e7044c11c8a40814303cc05044c980ee008c057436782e20872111c1c70d16088c34341c78466089436d4061832201840ca41bf82de06fc10c845b09d20d9c0e3841782de116c20b8a450992065a1b3c16f08b627ec0f782e307521fb2131c26304b21c3a0dfc45b09d20d9c0b78a45032e06fc264816f082f105c10c84f709650d9e0b7836713f5291600b888493a70b641bc83df13a5290e115888c948300ac1c380ae947f09d43dd4a3d867a100210fc097043d28ee04d839106d90bae1ed82ea8a1b14342c382c89473025c05f4a37871e13a251ac38f06a928ce08982b6946310ec4a84a2f89561fc2516c521015928ae2fd89769453077c0e7c48b039d289e2cf8364944b02441bf82d906c6283e50785a4838b24743ea81c4943f059450f891c9447044c43980ad0a42181a3fdc4f30ff6100a510c38f13c5287e3e38210929f253c27847e980fe1fa250ec06b014d286e3ec891c9433218c48e4a178746285245ec1511179285623284e882ef10540bb4a1388b613a2508c11d00f602ea22ac45509d127d625289f493a308a44e84a0f8a56) (q (ReplayFast.packedGroup 6 0x2d7e26d876c96bb136434e452789b2135c29345fb92e617ec4a14b5b828e203a22bc4e908ae14225acc81d101d2d5e38182390d212d5653c87a296a7237c3ad489788a6225a5a8c6f7163f2c7c35a4b4f87e213ea58fcb1f0cfd046608f811900a92d3627e84ff0ed129fe03d87f891ef29fc10e44c391ee130a5a5ca55054e238a427c16b109d2d261cc88a0968f1f9415b4375968e0dd41c08724968f1d241bc8722806300c402a4b4583b6275a5a1c4e90de7116c23682e48a5314a416442df859e0b7a12ac1f71686095412d86f296871c3c12686fc83df07bc44242d188260b425a0c38b05a20d4259fc4190b2d0b46168830e89370b4424d8428965b104417242df85be2cb20b8c17112792cf653c80049677021c0564b3995d2175a59bca550f452cd6172836896671e2427f876c9663075c5194b2f8e560dfc3ae4b2d81020d5a4eec11313ba0ac2595c0430b7d2ca6021859085bf0f4c1c6416d85be05b2021c2df0085079616f81e48f630b7c3d84ae985be2ba2443c2df110d0c3e16f830e85370b7c14d42a785be0a9a471c2df11c520ae16f882a8f8b0b7c3e2405585be0152593c2df00860012592c2df0086175a131c2630d02096c3354b23815223744f2438d871a1e3228fc51f030d2c8626e875a963f0b7c021880e963b28d43ad435b873e0d6a58dc7550d020f541e7897a96331d8c51a87548e8f0a0412682b085bf0b7c3a34b1788b61f8a2b6c3df0ad9286e25f8a1b0ba12c56116827b055d2c4e08a81df056d17ae08e85ea962300d43fc4b0f87322852586c39f1341083e16c835e824f049c107473b83b60aba213c07d0fc6109c10142df85be1cea585c12f02b12c2645f87d68f7b08cc3de49c3938615e2583c28713712c1603e887892e309644b84b0382ae23423dcc07f0f71146e08a851a9603054451f4aff82ca084254bc07f152d05d620a81748e77135c39d4ac784f221ca16fc41505bd1ef612b87bc90a3214426f8ac6958b1dbc562876495fb10543bb4afb8292119441d416d949605b402a4af9874a0e4c1714aed89ae1d32136c4d70edd053626b8694819b2b24396404395da2ba413680cd0352010c0a68a9a95ef22640534af58f4a0842181c3a508b20c0a0e3c1c70d7a08a435c4af389ba1d5247ec7a90fb227b44aa82d711f92bc63d287d913522bbe46e84f295db2ba413680cd0352010c0a68aeb92061d52574c26d019a06a4021814d15ba125e5428ae4836f135c383414d829a125c0db4ae78da2076c3424ae591761b52571c76d15c3135c3b24adf8d2a135c34e485189be1b2a021c0cd008621423e0c6930d1a1a4434386970c8e0f7c16c80910f812b760a58a3e8d3f1a4c34686910d3e1a5a56dc6d1123a1b3a56ccad9089611443944ad98ee2113c396455f80e6041c2af46f18de213fc37248c78eee13f43b848758052231a34fc6990f161a7a3f7c29104150c2e18587ee819b09b4066887495af0e7c3c64aa791fe21ca546c4db0ddd0a3e14786ee940b28143774a0b829e16fa502c4cf0dd927663bb82870dcd26e62c18976912f08ec44b4917879204341ef83790ff5235e52a88848a9701e4553449988d220da09cc13f0272144a24ac499092a25ea08bc54b022d15960568565042122ee26f877490670b3c4dc416986ea05a219dc1dd1065073e12881ce865b0cb419d4089845e0222419c451122d20861ef89d887bb0dfc46b432b86560f72306c32b1415022e008808a87cb0cac1f245f1904220ca286c2610be10b0e161850c8217042c306482b94aa20aa28ac003117507360e68a04887710ec28a45f384c217ca27bc0a509ed093e129824e858b00541624a69951a29a256ac07f0b611d0e3a1830e85cf007417342e5803a0b92098c13102e92b4e22181db03052b4604380ff01752b3e02f803a80cb00d4060830100ca02f24e2c09106fa2712566c45d0eed2b260b28ac89597012c01780a3017d2aee2468aba9593111c51249c785b20dfc4e380a8958f1b043c586c8958b1ca43c5875a958715f415a47cb84721f2a560c373070e0de432f88a10ec12afe22082d90b892ad64a58772929b25343bd4a83848a06a44074a7f82d6203a53ec8770da5108e211835094f3006400e836c94bb136c3ba4a4d8e9e13643be42e3803a0b8a14fc299043105b60b6829f0431272654186d49267211434e47ed93560c24499478b888212944e944f7807212bc284882d09ae2aac23284d913920e6c2744039895e089c25a846b0a0a140c01c878b09ee1fb453f882d14f20e1c52684d91391293651b8a7d07be2ad452e807f149a080a55acab5149b051c5264ab593fa16dc3d783c90f9213ac26b847d04060d3c5554a5d8cd208ac3354a4d8b7e08ac540443d887a10c23c5ca5d0a0a2ad43c588bb156a00e42828a4c95771ebc2754ab588d6089c55a8aba957b0c2c1694a5f8b3e0d7a52ec0390a0a11ac1138a3714ba297c55a85b094bb00e4282846b044e136452e8ab50bad2aee52a8004956b051c0b5806180c22ad255cc33f022a102228ec51d06c9182621e88b6807300e4330860908d613a426c8653071e22ec2e440398cc200e40f3c65b082229ca0bbc2750ac100e628284f7044e11ac2158ab90cb205540bb842b007105de0cc819503ce05da01cc15508d600e4026817700c12ae626b8660956f) (ReplayFast.packedGroup 6 0x48e09180be83e707cc433876a83e702cc05c82e5114229544be81f308c22b1452e860909a21dea304c6090e4605a439646098f1613443bf4461882a29320f9c46103e60664430815516b613442cb41f3910e07cc04b882b14711186230860917321dea304c461107e29741ef860909a21cba304cac1010e025c304888714c52b0641284dd0b61298e0ad818f09ba2e9252ec4d10ec120fe41f877288d328542344a4d8b560cc45d388ec93df135c3b1497d81722e544be89e18fc626d6235850892fb02cc05c8b95142a210a233c2cf08ce0bfa427c03508ce213c00249598e5e2ea437b49538f160cc24a6c76d10a3136c365446989be1d9205cc0b901662144274850908ba11a44958b60928b086c10c808702b61822495c07d0ff124964c381fe90a302e442887e30a12117424b479389be2972304c60906f20b643c948ff8ec6135c3ad48cb8eba200c3af488b8cf619f43c5866e90a302cc05c84e901722514284480383b6249210ac4d50ed502e610a80b912990856401821500fa25f21b3c08706cd1aee35d89430d91200e4ac82148b8b09a435b43638d62010c4764215817213545b986ce81732acc05c870d042a26d403e823389a61c0210ac0b90e1a2e144da40b981660be410a80b90d361bdc140836300fa01ec369867f0b8a08cc2fd876086c7214c1018785046f135c5b587728173085417c80b3017201f411b83630b8b026c4f7821a8173085417c842b016602e42e288488f8720cc34a45c5888a08ec5cb80f10ded0eae4b786aa86c7135436486bb0d0a1114078421585f2085403e885305f2085403e8876842b0be421580b3042a0b9c1b187610f0a078c2a5867f021a171456083ab0e5d18be26b877288bf0b3c22f82fc8b8b0f7c3da85b509ae167c1af877305b220cc39743ab89ae20cc3b94363909202cc10a88770402152c125826906c60dec5cb43638476111427285e90bce1e6c2de8b9707be222c08687b516ee1ada17cc97d12a61d4a10ac09b00bf02f405d805f1055078e26d86d281e30dec4a188ff09c902e604d836d05ca0dac1aa8357076e0be419980f1017106f620a85aa816b12942e240b3900602d41d580b311961b5c1d187570406055449540b3816606f20a2c145031e078c0f58054837b20942c940b5875606f440188d70ece2c141cc875907521c9c16c862f06e6021c04b80b506c6169429582150f86221c3b48827888227823e1c8610bb10856232846b0eca10ec3b441bd8756200c0de821514aa02cc41342158746080c0aa87c2837b0eac1d188d7149a2eac05a809700320eac1d183a9100606f410a87230f161d442358b92842b085444e84d90bad08561b9808707be0d843df8601158d06f605a809707520e645d78a63003208540cb81bd110e01540f5885115f616aa5d7c46508d621425d6c78b0ea12eae40183ab104a0e8c40584e10b612ea64a182d90c0a14dc38a4ba78f162042562cac50ee121463ad88510ebd2c1641285d89083134c2688701160a1c1a1d5cb9510060eac00c80b310812e960a385b095632ac410143ab900623dc40183ab07422e8e01a84d309a21d34233884f0b612e8626c8680973313443b743ab90062e545cc83ab00fa080c0aa8b9c973f056c3044b9d899e2e6e268877497330e444be4b9590ee214a493c2d9124d2e4e44388610b61200e4018b9307461fd25c9c803118a1e1a5c6c4d30f0d200e46b88030e0a1c245c6870d07320ea41d187030dfe1c043c584d915212e364018b8d09a61c0403e8b8584061344497870690072e1440183a316cd2e164018ab38ed6133c3b6480390062acc34d83a312652ace4248803971a235c1b9880309c60e641d483a315662e24391874f07be0b643aa8b85173a19ca5c2c3df0a962e62559c3a906e62acc1ef8b8509b21df4398868105b204341e285a30e292e162a586f712861364302877d0e6214dc5c24ab387322aca401cb8d11ae0dcc5c88b9307be2e543bd878510061d4c397807d05b208045cd8b8b173b04344f887b497370f7c1358b998dee249c4a14b9587be0d741b98b790bc217a42f387d90f3616f45ca886500fa08045cc888b021a2ddc3da86b704d22dc25ccc94304d61bda5cac24b1166092c3aa826110e219ca5c9cb9117262e445ca8b97899e1d8a5cac39110c92e4e3b083910ea52e462698952971b21dc5c686d307462a225c6c87717192e3e26d8788925b0874496821a971b21541d1885891970e8c4654b8b8cfe0e8c3394b898ec20e8c3a441c1848a0864098c1c102612e1e267870e822f0abc15881d9022d2e161ef820e95fb2bf42c94b838cf60b6433748ad84ba07444564b81802200541b24031802e00c25bfc4e509a611143a74b7d84ae07441574b7b83a21ab25bcc373047613944be84cf08a60e843984b778476074415b497d899e25f25bac24b04d20abc15881d1021a19924acc4cf09a2080c4ac877496e7106440549b589aa1af248cc28b13691c561ef835e86530ca448c440f8fb221cc38a41cb881e251c0e582b490ef135443b4b718ec6250c37e4237846e08ec342485790ae1b5412f86a0936726cc12a86d496df2d6c10140b7809603bc01d80b6922b135c48a4b6d84062dae0a7880e96cf2d9c3a54b6196c22d925b4c9170ea92d9e26c876c96cb2bb43aa4b6389b21cc25b0c4d91205)))) (q (q (ReplayFast.packedGroup 6 0x5ee36a807d1081057637786b9022b01f4088c4d70dce282c1014093808e0414070811701660454143817b0126032e2bc87a50fb221cc44884570eb9024e08b80e1008e02cc0828115050e05ec0bf80d314ba068c37b825302220abc48c81d903f605dc14386c90c261b0c35d83df0a5a181c22285430aae15bc2ba815d110609041218093019507ee143835f08ae1ac20d1c54b09c21a820bfc7630daa146c1ef854b02ca111437b417b822e0414070804700ce1b5403d8a35079e0f544a084131509045635c8067919e109c53f404781662a3414380b3008e2a3408b80670af205fc118406792e22172023c0b307560e0408280b3151a011c1188578808f034c5be84db0c7e1d143b1837b07be1bdc12a8b71088a04443a382af1232181c0ae817b022a14942b7857503f614c402389a90482090c03385450ab2032e065830503450dee59c837a87570a1c5464381820a01ec0708a3501a60d2c26f84db1636104c3ba437b96fa136c35b435f82ca224422287a507be15e41d5423189be0a1c3d287d9112221cc5a940cf848a033c123417f850e2bc20b0c8330ee1038608280b307020384481823102c21bb43c287610da60a1c43986070f3605fc33f8329821a0984158417f850e297435a8add101d05865028287099e18fc3b183df06f621cc30386050c021e6c2b785370bc6082c448879106be225c2728161065205fc4ed40e1920604141ae8381022e02cc1188a05050e03843c286d309ae01f43b983850af2297435a8157160628fc37b89730cfd0e163d287d915de0832070c28710ee2e74267807d06aa0d5c1df82c7059e1cc41c28453112e213c2f085e90bce1e943ec879b0a6616f410680e10415163652e896f0df9162e35b82530d491386574880a870307dc42a40e182c20382082c10514a10dbe25287d083fb15b410641059266041408b836f021a07f4143822907021d5413082b10af21e9454d889108aa1d3a1c0c4d90a3610ac1c083d907be13843b14381850e08a426c89050b6a1f6c1c088cf0e6103d61c088a2819f03d4067436f86de2e84339456b8296169a1b7c1fd050e041408b836f0ad613cc43983d90e92115c270456b8eaa08a414386070f36297435488590d8e01e44f4436f820a0dbc1ef8aa1022e15ac1ec842b09c3233c59a436f83fa1384082811706de15ae26c851b88ae1df21b7c229050e05944828579088a1bdc2a586d514ba0dba222c7ef0f8e13ca1fec04310210f9e22c881886df1a8416ec043101508ce021859683fb02cc37081cb81662912082c233109a041441e894b020b07f4059823109a604140e58608820b1ccc3128287020a1d220e5c35d0822072a082c87306f60f7c14386070c0a18043cd856f0a6e178c5bf889709ca10ac1af820b05ba05840bf858d020a0ad216dc7a506dd072e3998625050e1d3c0b2844512b2221c44b820b0ad61e942b4852b0af2180421884f305b60f8c1fe858b056a07640e5436f8f320dba146c8810b7d045e14683a315660a341d18915051a0e8c48180b3022e0a341a5839107420e8c1f383730a360a1c4ce8a7d0e5e245c3c2451b821a1bb437186df07be225c2f385bd0f6a1bba1f3c6691716198c33a866f050e2a9c44b428d851a2d9a17cc1d104ba0aba146c37301660a3436d868b0e0208cc1cc83a90e061bfc26e870708221c240b282d9088e283c38a428d822e0dcc05982f909c60e641d483e714920a1c146874916d21c8a146c10d078a1364146876287cf2e845c54105820a146a146c3df0ff507f60598866822f0dcc05980a501a607f41d1839107421b6439b862d0dca1a4c382876b0eb21c9c143822908a613942f085e90f4a1f643cd876d09e629741f386ad14c61bd4129828d022d298e57485d88db307f41d186d9122b2e1c38646d983fa0e8c059890304621b62481c8490d351b661d183a112061b641438a6314fa1cbc3c285cd122a1dea53ec287154e2de2531c391074626765cb87608db30e841c883a30dda1b8c36f86ef08a603c436c826b0f76282c41a4903874629f41d1885590ee21520fecb6714a202cc0fe8933045229220fec93305f202cc52883a907322924143823b00f22a84481875510e6181c3cd81fc92072d8c1438aa109b217343be8411120508ee53584e1150d08c611d86db04621c3211dc22904761bb21ffcb290d0507f652e86a904ea26740fe40e19572038416282f105de05f415a83ff09e5221e3a988870e9d29760e889c0949b09ac1028a39829e16c24bec14f11d92566143884e91430a1c14086d8846708cc386484d909a1a3a443c84f16fd20f641e875290cf1bb426986e0909f24142f04795829e164205cc8390ff102ce05c80b101661e5403e88c50f0e210621388cf0ff120fe26b87888f2b02c45c786d6817302c43ab80b3017213a426e8acd0a1102e65c680b1816602e40588461936a13a20f9c79508c102c6058870d017221044be40b192fa02e405981f3002e1e5444280b08f2b00d403e816d840605543fc40b1816602e40f9803505ca22844be879501621dac2688764816300d4017801706ea02c441f84d10ef62564407816b02d902c62d5882501622ac23cac0170f4507ce4be80b90166118446b81f28c1313443a6446180fa02f410180190f2907ce0f980b914aa213c23084dd17461d4a230cba30ee5) (ReplayFast.packedGroup 6 0x2c23d5c54b01c20dec3d58755074607cc34e47ab86f6152c07087ab0746109c0f9814c8f5713b4155868f00ca15d4576454b81c20dec329865f0cc2191c2a587a1942a29ca2a5c38f0a2a172228dc8790cb103862a5878506f6152c3d0851b0eaa1df403e87e30746109c070451b89da0aac0328503074e13a43aa8781087201f421381db04061dd44ae86b70a36122413c89508f4319842a5c17906f60aac3d0854b046e13b428180468a971e840bc84ed0556011c3d0854b06f613b415587ab118a1d4c03e8b6c918b2194213874e8f571e842a5837b0c5e0e9c3d5807d09ae1dbc45bc9630ff11eae46b874e8f43241c2a5c37b09da0aac2a580650f42140c11bc75300fa08dc10147a18a960dec52a88b70f420dec2a588b714aa231426b86af0f56080a462c8b1154922de03e85b10ea2076c52384150e9922c60e884430861152e2e4841514e510c6252848d0982253c2e8827912ad00562a58680802700540098430912f135c55a488b8ec6026c3304887820e1f2c4c182b6910308e411a868490ef148c29c486793322472432c5e30a111cbe12e8960845b08b428445fd8f4a17f20abc1570ff10c9e193872e8abf08d42af472f84721cba42ec37d144521561158b08888b0a4422240b781f202da3dec1d10f79157e12c855e8aaf110c4fb422d8a06155a059c22901650516001814482030404116484f855626ca426c32305a51676017818e868b12c42ce84a50a8a130426283150689210623e84c0907b23ec47143fd84c20ff433e46f986c61be236bc25f0dad0ff612f825307fa1aca419c25310050ff61fe86fa904f1a4408286e28ad715ac332406188ca0554030481988820b644fa4393872613a2405caa50f011f560d18680887724743ea843a8fcb1b444e886ce8fbb04ac2cb47db913225223e8c65d0c9a041432d474784be094c130874686d30da442b436386c619ea3e3c4ed09ae27623e2c7990af9173632885cd0ca91f0e1a080888f3314f42a7893e8f2b19e413a81ff0296165a3bdc02b03111d1e0fe86f68e5f110c0ed8ad30316058c012802b11611c5634e87810efa0414377470d821e009c466414f83fe23b40a7826c8e1309ac4e688108e0b08cc1c2866504d62492381cb2504c51b6e0ed89228db304ac2d346d784a609845a846bd84722d7235dc4d90f011a9634e82290ddd1a2637582290d31188e01780c08bf7075c4ea45e789d2140c23845e3874e11522f0c77b0fe61caa2dfc9630e6115d61d38a148acb1494101455982de284c1c9893c8aaf116c5098af90f89151616c88268a872d6c34d45378d1209ac331452582aa1e5228dc95b043113860a88aae822f19dc49d811688d3056c3f7446189ae2622229c5bd12d510de330823900721a721bdc4d906f50ffe14386ee876f09ac47a43ab94aa1e821c2c2690fb90046125825f04c2004430d42338cf208cc35743818d5e1054308437b89ba259a1b4c2dd0ccd0d7e267869a845b13dc34342238a7a2b0a10ac6a3165619a2008c01103fb0ffc3314011903a269c308400f8022003c0098564832715e42be87a50a7a082c057815b003e064a0c8c09103f90196032878903221e1c10a80f10dae109c46a421580ca1fd20c8c065118903c60328b8e812b26dc04a83e1144e15e2059c16515a5019602380b30eda03c40c886cb00fa0da4267876b07462c5c537835505ce01920e5c3a303e5064607880b3008e06441d18468832302cc10a40f196ce02ce02381cb01661c3c26789e10e190196032816c8167072c02380b306be0da44f080f080cb00d4236806501b60302078c07d10fa281407884cf09ae21e43b940f1850e1e143b1822d07be088c08686810a962dc437e860701e211143cd843902b62c545ce81c902aa06421b4c39103e50d7e0e58b9513c2011a182c9b5146d08c6445867484470a1c4e182b08397011c0e588650ea6206c0e5870101661b841438755008e21943a988590d8e088c3a48723122e19cc03c84d710f21d320e5c1cb149d071e1ec81c68397011c5c8881b172208c41ba84d903960a1c11887630e62137443987750c0a14dc38a82d9123508c60238223873211820e3cb4306d107162248489067a188a0bfc81d0b6105ee0eb88a30fca0aca08bc25d0561011e0598117008e1b94349870502f605fc365876d099e1dac22b8767038a1ab44f58ae2838b059403e8229050e074452e84d70afa1d942a78203106604dc3938447030505fe0238b5e82f7011c5b34105850e0712065c4db0d79011e023810501961af408ac1150e0e057626b870e822b01f449782028127180c295809281c311643fc40cb808e10da049c447116d019e1ef83791479011e08281170166038402386870d3a0a1c04982230d0a01f4033866301961a4448b868d09ae1f0a065ca3506ae115c467831f05ca032c1eb40938166011c34382870d3a045c0338663065215e43d287d9041a21cc46d84f280cf011c07081050d3a045c03384db0d09011e08280b3008e08a404981c681970edc4d54093822a1bba023c0e1020a045c059804701260574143817b01960a1c11883290cce19d403e887302fe181c37b861b0ade220c56882b084631d8c36a86810bf601f40bf86f682f702cc0ae828702f607ee1c2857882f705ec52e83290cce19944f581a389ae19e20bfcb750401)) (q (ReplayFast.packedGroup 6 0x180c3cd852f056617ec0e486b7026a06d2053c0e109d210e439881790056029c2f340e184961cba053c1db0472041c32088ab0f9604dc2be82030a7a01ac0538367000902c604e87310eea1b545b0801505561d8c058869d01c21bbc41683ff012205c43b68821049623d20b8c39b0a06284c3c0843b0ef9038604e80b10d3a005406fc0a5155102c604e8731002a1d8c36a8b61047200ac05886ef01be03843b640df8e621d8c0488287005608e41bf87210e8a1dd41cd85030f02076c0b8824b041e03fc083868100fe0f4c06f884d06a5083e11180ac82e3113c11c82af0e1a15e42be87a50a9e050404440b1813a1dd436a8b61002a02940b8876d0162092c0ff895b127902c600a81130e62113c01582390ec602c4340807f1216080c35b813703f7074445540b187be00540898239016209e42c182b081630f7c00a8113089e00ac11c837f0436251410c80870162056c18980ac82e302740bc8b61002a02941cd85e702e2175a04ecb61002a029427682ab09ae1b34319820f071e07ec34a8305146e284c28184390de61dbc3b8836d1356288404e840b06a200142b6889d02d605144d382a9009a0d220fdcb61041e0e3c394801509da08e401582110dce27640fd8765070e08b413083e50cf108b6089840c83f7005411c838f0fd2140c33c877104c207ec3e542118e5200ac11c838f055607cc2b584e90fd2140c21c86790ee2041c3e581db0afa22ac29e854f026e0624101815b00d6273c10e420f96c20844008875b002a2d8410886950b9a1d941ef84ed0556083c4ec8aab1371083e3ad801516c2084434a85cd0eca0f7c39480a509da0aac10786790ac209ac37b8281137200e41168ac4841f0f7c1bf89fd037e16d43b7859f041d17363ad80a509da0aac1cd850314261dc43b78aa30dce276455588668b8f1454002456d85561abc529843084230844129825f04c208cc37b42118e52005401582390eb60dfc108876502260f7c07089b90dce09e410d8087015a233429e81d10b721abc3da879484231ca400a802b0eb60dfc27682110cf20e6c3f442118472041c10886e713b202445004211873608e4274850308721dc40ed87c50f9505f6070856d10aa05f410845bf847219a43378677005603822d1c7e90ce916361c78043167915ae1c7826104be092c15581f303fe1fa42b5457591b20f042d142f3880e16ec17945578856297c49685391675152e130824b03fe158436c893c8a3f1a4c348868707be08ac583451b850e024441044a3850e2284334845784d61582216c01f108d108e3f48662881b26e446e8a0087cb01fc3fc434186821b420f9c38f03e6115c17243418fd219f2058c0150472029409b813d01621ac40b886108627147c29f41878436087413c815b05621e740c341f3871e1fb20c0c6cb0cee26342b0415787be26e2078c38706fe1d62074c18702be022a070c28701222172058c015020e07fc101826900d61bdc3ed80ae802b055c4a584ed055602c40708157142a005405880e902ae060427682ab01c207cc27682ab01e21f8c21183cd05db0f4411bc41312f507ce00a80b101d2055c26d8181902a1b5427682ab00ca1a140c081e78a061b420c0c42b09da0aac03286bf0c2612940ed810508861ae43f982e50d8228ec36482d90aae10b425287a90b8e174430084c1098a2554240848b06820f920abc18102ae1dd20c0c01509be27220abc015150903a642c8015151103861d380648163005432540478de6278a00ac0150f0a03841bd8237002b038405884ed0556079c00a804700ca0e8c03e869d142a03a2023c4ed055601941d18503008e07cc34c40478a0601f443e83a309da0aac023886502ae285434b8a1900fa27ac1aa8683077e12342754157850e21e434340478f8e011c1d1807d01d30d54588840d0181011e023807d074622dc34b40478a0601f443e83a309ae247434a85ff0f5e0d541df84eb09222034357401581c2079c05884ed055605e4074804707fe05e41d1807d0a061bbc3528781020a1df42f189630b7e1dd456c801502ae1ada00ac1db02220be400a858c8223122409e857b0afa15fc2e1854f0a5e10840c582ed098d03a60bc80e109da0aac02380e103ce01f405884ed0556140c08880e910ca25f410140e98a062a9403e85030f8e21f41d181db030208a426b888d0ede15e44b185fd15b21ca407486af02af055c10140e9911a15e43ec84f1094613cc2bf852f0af61ebc3d2848d09d6131c1d7831306820834074898483030e8c45b86e8822303840f3807d10fa05e41d180b10222146c2a586890dd606044f586b2830305940e889c10af215f43d2854f04062bfc09b808711e206022a5c9d103b6110c4a889eb14b5146e0588aa5093327440ed86270dcd044603e82870221079e1bd80e1016213b4155806503ce1a3c2ba8b64873b135c3aa41e78eaa13b4155806503ce1d3c2f18aec83cf1b8427682ab00ca0414281875081c302c41bd86530cbe19840f380e10f42191a0f3c0e10c8e193414386610736195c1cf8651071e195448b864500fe135c28d40e18cc2079c07086570c9a0a1c21587d1073a19340b2842b0932194417289e30caa024c439439d850e0e3c1cf85cc81c30e6c070865b08aa29ca070c42b0a061f42058c37b09da0aac070854b0f561d4c34d81f3073a) (q (ReplayFast.packedGroup 6 0xb4c4bb89b90af20f7c3d286e311221d72058c28102ea1a3434986910162245c342866300fe15920bac4110472094c14084db02ea044c4bb89b90afa0f7c29e875d0e4a1b240798447005601ac5008203010e04dc0c3417589b608e439386cb0ece00ac2238175030207443e2896e82eb00ac11c82530502041c5008087043608740e1817482af136c1c7815708220dcc05282230f82055c111838f011e0b4c17c83df10e626e4303824b04be09842b785bf11721ae4351807f11510be61c781bc85a71c9c3ac86e515921d9a111c373071e07cc143828b05121a1c36f86dd0c2e1b8c372802b022623bc0b8c3df05b2111c2ba82f313a60ce419f8a2e82af136c0ab40b18d2602c43484157882208fc1c7817102ae034c169845705521b0434286c90d9e044c01583df1372088c42b415782e20e3c1b980a512760a3415486670cc619d42a5823902ad0a36130828d056215e42bd857d0b021ebc29e854f0b7a25b418982f90d250c4e3ec84f109e609841e4840f10e613ac204875d0e4a11cc518832a85f31c9c365802b070a2dec434428d855608e45ab868d122e1a4a0b8c373071e07cc14680d30552044c22b86130d7e1b0434286c90d9e00ac22383df05b2274c2ba82f309560ce40b842d381a608e444085370ac10a3613c838f06e6107c05281d90cce198c2a5870503a20a320ecc27904c20b4c17c83c903b21a34348869707be0b644f889fc83b324ec144828b04f207cc14681d903a20c4c30986bf0d821b24367844707be0b6450689d30aea0ce4517431384360e142b180870d621aac01580ad07be0b6452f8538851b0a34043821a85f31b2c349821b070a021c35681d105190b4e155823916ae086c34686930d2e0f7c16c80870a3a27f2146c239127623340158562845b0e6c4f1408989b60222108c3eb08262d020e0c44108861a32044c039013a0224085c39b1429022601c839b013a005404486f702160844342850308aa07043674211811e0e6c10885030d32212c140891d0c0e1e6c4a4842284231044047825305020e6c172850303821ba43bc81db111a15e43d288831172021c1b688de8383023c129883305ca023c375872d02ca2b2422281c11195042e59b809c811300e404e80150112042c12f8261042a10441b181fd07360414281834082170e6c08586850d72140c22a87e48217140c208808f02161a6434b8687094a0a1c27886070f36223415881d7020e07f2085c08f0736042c09dc7790dd60a1c1a08905020e08b2085c08f0216265408286db0d4609e4134828c8217076c047848d02161cac39e871b0dd21144143888d0af215f42bf87a50a9e14bc09d87c3098d042e24681db05ca041422184a50fc21b7c26083d90ba226ac3d48545104d023e155822b0201022601c809d0112092c12f8261124a0da2044c0150736140c04780890d0a1b4457384110d9e042c13c86da82171b04228802b0c2a0b94367810b0d422c9c33381070f9615e42be87d90a7a153c4aa822107b20dfc4d586c882171294228848d0fc213041ec85d113561ea445a86c8811300541cd8503011e13a422a838508720224085815b043a0864043827904221cb416986b30056041c17c81d1114e15f409b853d143a080a108c2e503b61b6c157872b0af215f401587d90f3213cc59781c187b226aa044c0890d31042e1c28015021600ac2f0872d11621a9a085c385083e042c16986b3020e07444de82b68217076c0c4854f0afa1f2c38288b1029e09ac33d408f8472220427484550d320e1421c80898d2e1a0c0eb8430807321640e0809d002a029427682ab011211941bd87230d8e1d2c030815502260e1c284815b0f9200e404786f705020ac42bc857d0f4a14f43f786e10ffe05ac1018ad500d609dc21680ae811f02940aa8a608113070404e801501121bdc140825306f61c8c363874b0d1e044c11c82b10af215f43d2853d01e601ac1d586e1112225e2044c21106f61c8c363874b0d1e00ac089838706421b8418982390e261ccc4bb85790afa16043d2853d01e601ac58186a901122934339408983a208e41c381130056023c0858088864308e41c286a903a229742be853d0a9e21a2154c6cb0cee09ac4e685d8842309e4143837b0e461b1c3a5868f0dc200ac10d8113070e08e41c280870d52097c0e888cc8383027400a81c10dee0a04129885906920844281837b05521a3a0e0c85903820c841a4c50308ca02941bd87230d8e1d44030815b08220e4c3a788190e910c860e082110a06136434784d90d8e0aa4189c25f070a1aa2154c7510db625e20e0c279050e292405282ab03821564281837b0e461b1c3a8874f134e11043548a9d0861070610888450382098408382a9026e140c1bd87230d8e1d44015821b04061f2c043806b15ed0b4e36887090cf90706208837b0d8e19cc13581c08553041c281841106f61d3c3918751088e00ac0ed88aa842308e435e868e813b027410888ba845b15e4158422380860f7c1c382d90aad084626d809c83e712a439b86050226114a0b8c33f140d02c612d823502ad029e4b689391701027600a80a516c202c404e86d5014e288448782e4814f0e3c3ba84ed055607cc27485030fd210e43c08681020e0384053869d14261bcc3be89ab0bae12941ec840b028e22741a88279109a0b4c27a83210c0e) (ReplayFast.packedGroup 6 0x6643b187810dde076c14388bf056a041c3f486808333002c281825304be09841fe86f7042a08cc0ed8287089612144a7849f08b207ba0c3c181002a0294005803700a62b7c00a808f0a06061c3b187810dde076c14388bf1485061e26b8b3e83030054052800b006e014c047850302560e7c17381870302064623182cf00c5061e38a801504a6097c13086f7042a1be42d1828701220ff450f81fc83031c540a68aa502fb060424c826c80a707fc4b1893d00a624d2095c015014a022c095808f06f61d2434786e1050e02440c3838302fa2d9a0c3c37b0dc21a3c28180e9020a149c3a7412b806e005405281ff127a04ac0a1c37b0b61014e49e805303862822085c1d70d3100de0058037021620e4045410b801600dc41c800b002a029401b822713f2042a01bc187001606640a18781011624a4005839f08c6005405280368287002c0cc8929032206640a1800b002a029427682ab073e118c2848037806e06f620882e6806f0b3c22f82ff068e00da0c8c1910332002c494810b8286092c00a80a507060dec3a4874b14d6042c1ef851b02261bdc4dc86e104d609e4339821b0f6a021c3e685b48323061c0a1800b002a13b411c81710d320e7c0c8419989da002c0a18b61073e05c20c8c015014a08e44228436830f050c27682ab096a14220c0c4ed050e276426b86ee82e30aac4674143801621ac0a1850302e205d626d878082e3002c0c0846302e2050c0c3869d02ea076c00582cf0496005434084110f96157c3be857f026e1294221852f108210a20c3c4db028506063c9814282e321640a1c14302e2079c005886b0016050c0b889c908c60fdc0ba84b515ce1a1400582cf0daa184c12580150cce1f2c2bc87d908221b3c56d828b0afe14bc2be854f094a110c26084c508fa122c2148137064d05d61e98ad682e3002c3f98503101605d40b886f7002a002c0ab83a503021adc13a8681129215e43ec8969123e1df20c0c00b074a060426b86af04ea19e20c0c00b002a25242bc87d912d2135c48f876e82eb05c400583a5055606b43f4827682e309ac3ea82690496005408380390b8a057e26b86ae8073140c405800b10d6002c0ab81d7056e15fc297857b0b8615e40af87750d3a1224225813d0072131c2fd8421003e0cdc25282c706061df20afc7d90f4a005400583a509da135c34a815f13b21b9c48e84f311721dbc1ec82db0eb5057e45889630edd055e0058015014a08e41138ade82872d843f9800a82170a04085413f96b61ee209cc33d13b9045e22a82e4821728ac4a140e986f61d4206fc1d70286157a05ac7cf077902c61348a828017002c4a5800b015718bc3c2409d80fe2dba044c41905c900e609e81fa802309a43db400b802a02740058011011200e2045c37b0ea9022604487310eda0e1c155876301be1bbc41681568073002c04e869d007202261bd8755071e2d5201cc0150472002c008876d013a00e437b8b710502181c3cd824f12ed00e63b6891b0ec60f7c398802b04720e1c089863f0e421d1416c84470f162b2417989d30f021bbc19b8339067e127c25584ad08ba00e436a8089140614e42a6857901e602b4264897703f203a2044c239022609e450383ad11b212542d484cd0a42154c0e48220807308e41c28a5f0d6e14e42a681d110d10046005809d00220dec08587548023002c04e869d00221bbc2818781020a246a008c00b06f61d541cd809d002a140c3c080390dee004459683eb05da0842008c73100221d8a01cc239049e200c48d401186fe0dec3aa85030f021144015823907ee004436a8039123611440ed82ab05b2129405a87bd0af21adc38182ae80730dfc3c0845103b600ac11c863f0e421d14145828908221df4252833b128e00e44df897f027e04e4045806f157e14e405540398a9a153c3d485d5068900460ed823908ae1e64340857d01c21f2a005c09d002a029401c80890016004437b861b016203c415584f705020294049811712ee26e426d857907be057c3d286e308d2018208bc2ab09ee0a043ac86e509b622e436587a502aa15e44a485e50ced004605280b101e20aac05884f708ca05e42768093022e044c26d815f02aa0044284820300d60d3c23e84cb0332007c057853b0a7a1ebc2be84eb12ee0f24251415f8d721b240abc2870321045e15584f7014a1d6437282870122136c3658061022e056c57a8578822f05544d381ff0d5a09ac08b40b1814a13b41558305014f29542e3400b811200e404e8015014a055c00586f7014e03c4047825302e9029e5aa80930161002e052800b014e03c65968a20814f002c2088093014a029c3e082d30226023c0de83df10e61fec4dc86070792097c2b788b90429029e04981f3050e0a2c14486870dbe1b7430b86e30dca1ba4015811302e1002e5aa84ed0822002c34f845d09d1002e26d800a812703c40c38726801708e40c08113030e07cc053828d03b2087443986bf0d821b3c303860500560b6422380930a4214cc42e82f110ea058c0af8a410016022a0c3c0f106fa1c92053c28905160604089823903e6061c0ec83df014e087435f86c10d9e00ac0b8421d89d2115c22e823083b31b2422b8674830f034c0ec41818e4e1b2c15480f108ae041c0ec828c82af022401c809d002a0dcc1c781570dee094c058808f02eb147c20882530502))))) (q (q (q (ReplayFast.packedGroup 6 0x18420884bd0972056c2178a9481ab0dec33986810cca097c24681d7166215fc29788390cde0cf40e284c70cf211042ca402389da035459984ed0de2008c27f86ac8047039c2468261020e075c15b857b0f5e13ac2bc87a5107213fc39387170e6e18b40938a370eb2024c048820d05060a14011412788ca2b82073c4ed0459035627f8676813b04fc488813f013a13f4552409d89fa262a044c74b071e1d62011c10704ba0adc2be853d0af6156c2bc87a5119a02a4386802300da03542968511024e06ca029c0530d6e02941bd8089013a1a0c0af86a908ca28dc28a861080a70274029869d029a039c246814f89fa1a62073c25f06f61a3c27e869909fe1a4c598857b0f5e13ac1df84db0d0a01fc101842506b1014e04e808900a6039c27e84910f0212243ba40e786f60aac0fe841509fa13fc073883910ae034c2ec8811091a2cc4241848f0e8a1c8439885810b7a06ba073c37b042a1d52029c089013a088c11d84fd107208f4029885701ce05d40a782e30462116c20b414f966215fc29781d7071e284c0bd40e78d821b443668b31135a0712029c09d0112088c27e823d022608ec41c80a508ae295403f816d0dee053c1018373026e29dc13c82a70562015c2bc857b0afe15c43d7852f1016075c0de805309d6067c0ce84d70ac6090c1e383c1130a039c09c423d81120274111823b09fe2b8a11dc4fd09fe20e41bd82ab014a11940fe8a3710ae104428a85d9046308c40ba81d7166215fc297817b89b61cc40bd877c84631b0436886cf067a075c5988441135d088e1bd87550112027454d821586f60aac11181fd89fa11940aa86c5040620ec0b58ad4835f044c1bd838713ca228c1d785170b5a0f2a0bdc33d0882131a04ec69b10a60dec04e87528207044c4694089851e04fc081817b0112043c35b4089820604fc0bd885701121b544b288ba8113022411d8a8502260ac42bd87af0af21e9426d820d1172021c364838f09fa0db43688411091a0b9427583bf0719022611d8a8504f202240d7809106fa136c10a84fd0da22cc424681d70af215fc275859f0a5e07f210ac5f90f362cc4108c4fd0da107f61b083d907f6130a0d7c4db0d910226052838f14f213f404483bf09b61b440becb31157615ea044c38d011105ee089837b02fa05ec35486b70d0607f430d82b10af21e9426b88b904221aba0bdc37b02fa044c0d787550d3a0edc03f84fd0dee053c41c87810e62075c1c3817b055a0efc58c41af86f605f4089825f056215e42bd87a50f5e06bc03f88b90422085427e8490842b13ac1df84d71639084603f82110d220e3c51a8357079e0b42108c07f10f106be052868f09ae22e43a68749041627e4118417d84f209ec37b81fd04d61a3c12287bb025a14940ac413f912e1e12044c0050112278a081c103043a13b410a86f7029e1bc41bd80a509fe1db43a586ad10a209ec27e88390ed2075c26b82af0eca15e403087a50b9d043e26d86a082070dec376876b03f61e1435a825f0ea60f4c108810f020604fc37b827b041a159c3d285730f5e15e41208243055e067c0ce81af018613ac1d884d70ee6104c1f6817c8467119445d422389b61b1a110c4d70f09084611086f7029e088c10882210dee053c111837b04661a3c343869300fe09ec1e982b1146a15e42918690846713b40a780a5045a20e427f81990eda1b94158857909ae1e9410587650463056c030422d86f61ff2111c37b0dda1dac13d81fb0fd5088609f8215043b13fc349421586f607f4108c4ff129907f613581ff0ac22e9209fc13f0d3507ee3a9808701221d841c583ee827f0dec3a9813f10a507e61f8836a83e71bcc1b641ef820e1bbc3b189c511320ac20f3c7e70561076640e8596837b1cc40e2877514ae01820c3c2a10431009e4f28027030d066637a827b0dc9064626288f9080d061e2d983e8830709ec3774181889604f40c1417d8e3e18ec3a0874306221fc207bc3bb01ed05c623d81aa82af08f4115808f0dd9053e2c5813b84be21ea098c41b061d04ae0a3859681c3002c30480b189a6002e005894b001602aa031c0b10ded00de26d86d0802b1dd426d86cc8017002c00a88390116002c00a8839006e08ec3ff8a9a80a728cc40981b080730e7c0c8401580c6002c02980150daa24a445d40158016014c1ca84ed0556233c00a80630016014c1ca837b0eaa1fa40708680802b002c029839509da0aac46780630016014c1ca8037002a0dec3aa813b0fd21a040ff81070072257a082c0a50101018e276800b00a60e540b8800b00a600540528063020a04ac1ca82de8257018c54241058476018e0058053072a00dc00a80a50a06018c129825f04c20ff437b812b02761fa433c866303b604c410a810506c60b841164131948e24840a7412b80c60dec130825f0d52267c33940638016014c1ca891f002a002c281805300c604ec0ab81f7072a04ac098413b871a104c3d84131829a05f409d412b8016140c3f981570256053426b87710db61dba095c03704f20a0410c86f702620912031c37b0016135c3f9874c80a704ac02986d5002a0294005823b00c622ea095c015014a002c029823b0256018e1cf8463059e06f4031412b950a014e276800b02560e7c0b881810822061c02987470d39014e0c3800b03020054052803700a6023c281812b073e) (ReplayFast.packedGroup 6 0xf615082990f12002c387403382420464032402789f613fc1f94023826a03dc12440118122014a000c001001f1a7430787a302990006052800f0022000428a803c8003018c00881270001004600782ab004e004437b825500462a3413d84db0eda040c3b1402389fe0002008c027001e01640118033151a00442088792806713f400040118002018c1cf839b00d213b40084023801e0164013800100c6008c27684fd00e213fc3c989a100221044034866900e600ca034c09312760aac131808100e601dc037866d0c1619c433a867d170619bc33d8091012a1104512806902cd00ce49d815308ca1044173803301022a32019c2cf08ce10a417e80330639020626d87630e621df404889c680e3016400781f7020901a60ef870c80b3008c0078043007b136c2eb4027801e000403184ed00460aac1c780270dee095400881130f26054c232849b08260c3c0fc808700a62a32016c3f1016a07e2013c001014a018c0078023005a1e4c236858d09fe0e3c27e815309362b5c1eb830b13c607e41dc80270546027a016c001001e029403180f10f25009e0408b4e8023136c599400f8002018c052813700c60004011800f00221bdc0618027109e13fc06a402780d62032008c00f00d600040318023134e1b5400882dd0cce01c436486b9000213fc3658027117e0ca2013c6c900020a0c016839f0d82009c108402d850a0a0c1be8261020e0244361800109fa1b4401386c1005a12144d086cc805b0f2453884eb068617e40168a2c804f09841e4837d020e1afc30986491146122c24284810b821b343cd8411056e2c4c36784b9097a18341ee4011814a02bc034400f8002018c27680230022016413c803d0dee186c06184ff01aa13f40a888bd107224ec049800f0562139c2be8581004e14f42de808901520244046403d84f2000401180a5134e1ae405786c9007a13fc365403d8122044c01e40af85460e3c27c809f06d5004632086ef0daa13f44d388bd09fe20e43c080110dee1a043b6873104a20e1c0f78139146e0f6437989aa80b3000403184ed0046016437b861b018613fc06a84fd02a222f441c893b0126003c2738027011209ec15885790b021e942de88b9011b19d43af87250792228a044c6690dd61b7c06f864908fa0d3c101402786f61b940448199055a0ac40e48192801f024c49d861b142a003c372819911a61d62007c0df04f6003c15885790afa16043d285710a7a16f445c808d0416090c12080af12d619d43af87250372032401340df8cd21bac36f810f0dcd035635c86cb0d9209ec08140c3814a011e1c78047146d01660008063004606b44d386b90c261b0c35f80690d920b74333810704c213fc365837d138a0f2429c853b0a7a167c2a387af0afa16e43c880d909d60ca415b878f00b20a0c51481e080d3269c1c784fd09fe01a451a8357063e0b7418583d707e22d3c1dc89ab0103092421a81a7066901a64d380a505ba0202031c06300d60dec3aa868f0046136c1bd880d0d8d018e011800106f61a3c3aa84db06f61c4c312873309da029436384fd02a2269c3a887c90dee018c370899f0ce606fc083874f01861d2427f87fd07060f24034897303ce15ec2be858107c2151c3d7853d0b7a073c27580a9081212dc25d8087134901a6083827904fe086c04380a90a7614f42a387af0afa01a2061c10706f613f43a887130c4a1ccc27f89f90e961c8c1c383c9114617042db879b0a921ebc13e8069839e0ada031c37b04f6018c3a488b90f4a15e415881130ff9018e13d837b0e261894399835d13f21c8c3fe8113070e0cf409c82b10af215f42c085710a7a16f41218241015e039420483b307d20f1c01385af03421612029c27b0fd500f61be8877015100063c280230d3600040f1837b0ea62d640a88a3f04d2080c33f86f700d6041c407816b104a2274525808704f205142cc801f15ed00063c2869b004600041bd8753020e19fc58081e280031e1434d802300a6078c376878506f61d4c15581510dae0ac42bc857b0f4a15c42a387af01aa1dac28581ed007a0dec3a9871f0c7606b403588d10dee090c1208069147e19fc1e4807109d6082c23a81290372000201ec15100c61bdc120819b147e19fc1e480d909d600f423e81b480c718f40d68b1f00c6030c2f940d586f61b5c15885790f4a1bb40fd820d0dd9018e13487d3048d014e01186ed10a609e413d8062802309e413d80110ded008e02980d509fe13f401186630d061a7434980df0d31008e06a8023014a039c09bc0a7024f06fc41c82e5071e26ac53c84f911d5043e242864881bf097406f40e781aa014c276837b0d5219cc12e84fd0ffa1d543a880df879205f206ac0530d36008c155885316b209dc42d82a1113a239a011c0230d3a014c01186630d06097434d80d5091a221c2bd87af09d60f2410e40d5829e1a6a04ec2090879008e029837b027e027425a802307ee044c06a80e70eaa1adc377825d03ae2cc42be85810a7a16f408786d501be01cc2af8775138a04dc2328763071e049c398838d059e0c2c21483250939049e1c38b22821f0974598857f0a5e15f429e837b0eaa1bbc41c8731038a1dd42328155146e1d8c2e589c481cf09841e4817d021e09841e4817d06f61aa408982ab014a20e43538387114619242da85c1090a1ea43cd86af1466)) (q (ReplayFast.packedGroup 6 0x10542d84153859216240a9414f829e11fa0cfc14f0f2d065e0a78534832b053c3f84181829e143a0bec14f0b0905be0a7853082c3053c2964155829e12c20a9c14f060d054603e83a30ff1053e00d873909ae1d120a2c9cd000904462248110820b097c0be40c384720412057c443015d013605280c280670134019413987ee142209bc3f7065d04d61fb8332819b0f34066413187a20332093c3a70199048e28380cc82430e6c066411989fe033208bc16f127903fe26b8afc81e7047c31140f18732045c5a440e382f613a2067c443091a07544a840cd88c21db2061c17901e1027e0998218813b0aec10f8028812b0e5447e819481230e3c50a880a806f0d2c04e83a30736197404380890ebe024437582ab15221c4401b8a97012a1b4201bc769010e02243af867d006e066204ec751010e02240d0875f055620e404f4089871e07cc51b403790720f7c1ae80870e5a0b641bc80370f521f64279827909b61b44044821b0ee2027437540378b6a27f43da865d01fe0e8c01b80ba815b2ab4447409f95220d7426c875109ae136c3b886d101131cb43af82d9013e109c32e80a706fe02b43858a910e2229a454b83df14be022433e40ad8d32111c015875f06fe0b64271800b04721e0c3c084ff169a016449d867d04c2030c13c89770afa14f407980ad00d6021c0d382028187086c10c808702b602b44dd8538813f1d7c39684e30dd6027c385800b0f06109c32e80cd095e2b24000409f855629b453484270dd61d7c32e80cd02aa0184447815b14b21bea021c1a90086033a047c98b0ee101563bf80df0cb9000e00181208067000c019405180062c9a027c003033d012600181188053000c0f2401d80060a6a00dc0030f4500660018054802f0e8c05d400d87c6038c2014005800a000e00181b5001a05e400d85c9011e200400b80190a02164a00bc01709ce06d200dc1b5002e139c001816100a2013c02480190b26051409181270bad0066001800d036a005c2368331013e06bc0b085d9003a00643c581bc802f000c014800d0036005c0cb81e90c2206bc0a285930bae123409880c3066104c6001800d036a175c028804f009220e4093c4d90e69030e00181610bb200340d7809f094a007400c833d0f1611042d583710fbd00a6006813902f2000c014409f801a04e40bc8003036a014400e801b0302064c23c84b3028a00a64008151011e1722006c161036a04c4024801d002e000c09b800d06620e7c061800b100200a40bd85050be100a600181310186002c40081610bb204dc01485ab07be06d40068331073e049c2c88049003a005c0b2809f0a0a12942f884ef08c6180c2cb852b11e5030e001801d036a00341988137018600e42cb84d70bad030e0018593026e05840da850102450036001809f001a175a04fc1b50262000c4088a8109fa002c2c9400d826e000c01485ab036a05842ec800d100214042c9878b09ae04d2014c1b5003a00641c7836c801b000c0b085d9067a16440a78137036a049c00e80190452076c0618153056e15f42bf854f0a5e2d142638473090a04d40b2809f039a00a42e4800d07460de40dec36d0b5500360a980c3056e16042de800302c217640da801d0c3e003408a83c713ca0f644d5860d0b55054e00181610bb206d400b801901fe043408985a70b920e8c43740c38556000c0b085d9024e081c0da801d0496098406185a710e2172451081530b5504de028804f009204dc39a41b984ce1bda0dac1310c7906be09c8638834f10ac49b40e787ce039a0d0ca1301cd067e44280e6833b22bc073419b962e039a0ccc1bf01cd065649080e6832727ec073419188aa039a0b9c17301cd05be0b780e6831310ac238418188b6039a0bdc45901cd05ae215841c82cf10ac1734163885611ba0afc42b05c9054e0528127040e000c4008ab7011e076c015814f02bd048e098863d009e012400b80190746217c0914151826218f402880490036005c3f18197032a07d40a881531085023e00181310016164c31e8127040e023c0004161826218f40b085070c39058600181310c7a002c27f859282bf0dfc09380910262002c0018593067a044c056820f0a7e14f413c852f0b7206420a2c1310a0218f209cc131000604e40a288010016190a0a7c447089e04d20a2c13109fa18f209cc1310c7a11ac00d801703e104de26c8640826b18d420886328263133c320412794aa1862066c65d0d321d7c06686ea824300d404d810b1046046208acb471145042e1cb88e8820b076c519410383b628cc44c80f281cf18d43be84d701cd03de0b5859d1695007e00f82f481e312bc00040e78f461dba072c3c900ed037e06f85050ea2039c36880e5106e118c3c940e781ca01f43c084d702c103963c083a301ca1154405403780fa00da072c2ab14d21cb428087830ef2039454583df10e60de449340e5946e11c4213803681bf0aac5328505152203561d184d7142a1dc2061c61d0c2a096c32040b986a20b2c09840b5892606cc18c8420815f129c0b18432805300a40ee81888153026c42d409f888e1dea04ac4db1521024e548808d905206da044c5b513f9020652781150e0101de246826509d501ce1ef836480e3043412e82b680df0e3c1a8406983aa0602032c3a30171018e13d889080b32954002807f025e080a029c1d10215) (q (ReplayFast.packedGroup 6 0x3b633987550792043407480ed0b6e1ebc20a81ce81db1c8c19e88a3080a0dcc0e3837481bf138c00580070fe902b600380ad0296050a042c0a5010700b40038083018e02e2016c02d010a1dd40038a9881b31b840da8754810b261c101402d89ba0e74003c0d9015a00b407686ff073e00b406c80ad01da1bfc3878159010a001c06f40ed805a03640568801018e19ac07e80930e1e092c0ac810f14f5037e3c681b681b300b406c8501010b0214002802d00c21c3c271814e805b138c005802d01fd02e60a58004813f0aac31080de805b013c0ac800702ba01f400280ed071e01bc016809f09d213e44d582f702bd00b61c78a2102be00b405c40ed809e0564003815d000a04cc20a807d02b2052c49e824b024a1bdc08a813501da20d20aec35506b20e7c1018987157a05aa0acc11909c6048c0ac800b0f12053c2c9415982461c3c2718801029f135c20a80bc8203002c41f40df82021932042c0df000901360268084829724240424149835a05c20a2c1ad035504de0d68158808b06b4022412f835a09da092c2690109037e0a5808481ab07ac04240c784ea0212056c26f010902460d68b0a80c32014042402f806e1dfc4088415005d013613985ea806f1e0401b870b09c6031c026865d0d7603543a840378f02136401b86f7015a05d4368403794ca024401b86eb0052029a01bc2ab0e222994048875f006e138c148805501be2a3c26d86d1024a22e4109822702b601845524125852202443af85690c0221cc091411f84ce0512084c1d513a903be24488c281c7136c05f40d9920207fa06bc443094a0cf41a183df07c6065a028c0510109031e3c1800b012502f63bb800b0e0d001e00380848163112c05e4075827a113c0ea833d016100d626f80be80070d740b380030dde0aac28281230a022a443c4878b0e62031c01a8661031e0f7c25283f50f7e18044cd403588da0ea44608035059a01d2063c775018e2bca05dc39f08da230401a82cb00eb0c0409b811f1595000e0cc800308d611b43c08731024614043c5878880070aac54880030332048c28080d8800702ec0cc868109c6000c33082ab017e13a4280812315220dcc3c4810907be1e2c3988227106e1d5403a816913961dd404387ff0572086a05dc2ab01a6035c071850102462a443c4878b0e6211b441b8859017e1ffc05d40e384e202fc1198271017e035c15581230a022a4406cc7890f161cc441b8a9281af0d742718003022d031e41c873080871bcc51b400f870e08e408980ee800f138c071800b025e13f402186f7001e05dc0a480070f02262c26b88c6800f044c1df80070d0209443e585810b7a1504398839f1012044c1df868104a21f2c2c085bd0a821cc42bf852f0afa153c2bd85470e4218fc0ed82390eea112c0a08203012e01ac06280d7000a03240638125065a144c0a7400783b608e408983bf04a6135c061857b0afa16042a387af0a9e16f42758541091612042b1839f00361c643188679040613a4035843901b2035c00280c9018e04940cf80070042062a0a4c12f0292109c40341498292279c330414989ae279c32c41478002191a007c00f025e138c071804d13ce045450a834d0405010e13480050352177c02140e381c6263c071815c826b198407686ee825f052c002411594e6198207ec0810c9d03be0ed811481db044c115801111fd038e1378909000902be1ed83e105b2110419e80af168a0734250860d157216ec43a40af888217442ea87a90b1e26040be80af10ea0582070c309026902fe36a84d7103d02f614e843e81771f54138810a816f02ec56780bc81631224050c62b122502760768018813706d44cb4097873e038a042c6b709ae0e02019c09b072228ec0af836b113e224c01981c301fa00c2025c279052206e416040498142216a017c4d10ee1005e025809711c200bc0058787105601243ab807d002d0126470802f00160dda017c097043600bc024807d01c202c40d3404981de00bc04b8203016e02ec1d080b114720382017c8e1012e134c3ab807d043603bc05b80bb07422322014c005025e0272001c02903ce000c0178723142e1eb2017c1e7000600a45b14003809e00d4001846d1072205c1d4816705a900a6014809b104600bc412804903ca02fa014c09d02f207bc01482e9013a013c09385010a0a02140a4881103c216aa042c0290a0a013c28081270746051c04284dd03d1051e0148b21171102163bb878b0ee100a60ef8029023e0772014c09d031a025c01482e9009e07c4042880f02c62182042c1ed01822854042807b00f2210a042c501013a051c50a804f010a0d2c002889d002a09e406f883f0f1627ba0f8c50503cf079c04e41ef8a86203c3698149105d058e407814902c507b604e812303cf1e1440784d702921dca0c6c823009200bc05f88f703ce049a017c09d031a00bc00e821683cf141428081e683d32eb43ab41e7904a013c2c98ba70b5507961cc880e83c70b644dd41e192a6164a0c7c8390ea90276418809d031e077e01781dd803a20f20e7c7510e9a19cc3aa8485079213aa0dfc3cf07aa06fa0e4c317062a0bba0dfc4130e7d051e0a38004821720740024095812a17ba07fc0ff0f1100ce085809b006620aa031c22904f6018c3d3859a837b129450d41b584a609ec11485510e7506be4e685b0834f) (ReplayFast.packedGroup 6 0x2e6c3c2402f805e0d52040c08d0e1d01fe02c801880f72e7c10c407781a604ba039c0dd010901be063808480d7046c042406784e2021202cc2a501fd015615080fe8027004c0cb401184560042029c1d50221014622580ee809f112c08440038232000a025c0a9000500de003813e801f01e401b400189b61e4c26a878500f21e04005837b008a08d407f80010096003c16382cf0e622ccc015845101860e1c19e890c801f13543c280790f020dec0228235001603fc000804b009e0efc02880530e62003c090835680a7014426a878506f62c340224051809e13543c2837b008a0d3402888090e6101461bd8045077e13543c280790f02002c11a80ff0002012c0078131019a08da027c4d50f0a01e43c0837b008a08d400580ff0002012c027806b06a22b5c09081030e61013e1bd804500de1d8c03c878106b60d4c398837302420cf40158997018622944f9404d86f2228a025c24d0dee0964042825700a101261358084808b006c5b2403983a20444038402f879e0212016c219043605cc04e402980fe0212013c35f000b00143fb8027000e149409b402783fe001634e88490d362d743478005084e0532002c00510921a6c014868b001603fc0038b5d0d1e051c04f8059025e216c1508187009205140a484fb061a03ec0134005909200a4345800b01fe00bc37b869b16ba1a3c1358537000e01e4016848d00a6092c51b81190872043407285f90bea1e6c29782b3098209e424f8004805f2d7434788490d360e3c0038079005a1234014868b00a6092c11f812f00fe01641ab83550d0e0efc06d827b09d617e43cd89c1013e28dc21380c105f61fe2014c8490d3601e4016800716ba1a3c138869d010a00a4346800d0a0203fc0178691024624a407280950d2900be04b835d02ce00e40a6402990921a6c0038079005a1a742468271010a092c01184ed0006191c32481228047140407f401f823203fa002c4fb00460012006c5010007003426e8002801b000c1a5807901fe00341d48399024e03a453a899709b200ca006c003001a205c53a400d8006136427180ff00161c3c3ba812301fe01e43c0899702be1cc4052878b0ec62c3c1b6869d010e222c377800d012602fa006c165094a110400381d513ae0dbc2e8400381fe138c00580a5001a000c00f8029017e03f4091802f084e1dd2019c7310f161d8a017c0790f02001c0ea8489089600bc04b84a513262544058876304f2227c377402f883e0542014c4df001a259a00fc00d0ea9000e0068755001a03fc271800b0e1e003434e819b0746003409180030ec62c3c4fc808900860264070400d81fe138c03c800d07520e8c1cc81270e461d445c4878b009d003600680ff09c6002c04080ca801b048c03c8139001a007c37b84db017e047c576401f81fe138c005800d14ce189403c813909b602fc003848d003e1a3c0ea84d70e9a06440d787e104e201140728084803f001c0bf8029034209c437084a5010a26441e4886300ed003626b8079027200bc07f800d146e007c026817b102e00cc34a86e709b602fc4598007057a0afc02580ce809b01344958a84809b109c071401f80f2023a006c079027200bc02680ff09c6002c052801f00ce00b438e863700aa1dc40c8807b010a028c167872d06f20b640068073010e026c05b40a386ae026e03e80e2801b111c4e984ab095a0b641bc83df0b4216942cf87bf0a3214ac2da860110ea10040068339032a05bc1da85770192226c14b407b80f206fc4d14067809a02b405180ff0bde17dc3ec85bd090e019c4cb80970e5101361df83c91346021200fc4e300162a2c348875b0322007c4aa85ff0c061ebc29780ad014627fc04d82cf0e49007e0c88443094a18a4056801f014617bc2fa87a90a5e035c25f401f8792026c1fd83f9010a0b1c167887f00f6047439285d50182163c00f4045888612942f785f50f5214bc06b84c4805f01e407f802f09ae011402680ad891a001c0714043808626aa026c04d014713ac12584db116602fa026c19b00f200bc2f785f50fb214bc24389ff009a2c3c4fc8728809b066c014807902ce02ec392404580520efc1e4809b010a01ec08e8a11146a03cc05185ed01f2037402683230089026e1df83c906a601ec042406d83aa123404d406983aa08e4038857f0a5e15f42a7857b0b86156c2a3825d06f604f42258489038a050405a842100d204240d881d3059206ec09484770b0e0b0c0a9855502aa01b41e180c50349026e22888e4810b02143404093844a1eca042c8890345020e4ba813680f3006c27e84e3096a14140498101017901861bd8722805b00bc34c40078106021400384e3014a00b4270806101fa002c07f8a491696035407b8004805b02140168079014a001c0ac80ad0eaa1bbc4af87210c7e1a0434e8061078a03f404d810d09fa03a40ed84dd0eea205c4cb80f10e6207041ba876301ea0cf449882d90b7228342c781c9015d02b604280a5000e02b407e809b09fa03a44ef802d00f2001c0ac80b9102e265c078837509b2189438986730d1e1c8c3a483c9067a0b642868a0d091602ba05cc0071535026e271800b01fd021604286f7024a02e2042c085000e21b404280ad01fa037c00384fd01d2081c016815900f20dec2d8809b1036039c06c868e81371d54339825101d203b4347809b15d9)))) (q (q (ReplayFast.packedGroup 5 0x12c387863f0e4208e400b800700d21e0403c8785089a0e2445640078096002438780010daa001c04240178096002438780010daa08e400f81130116000c014801703a200643c2844d071213943cf85e9049604ec3cd82050fae09e4026812d026d006609e81d100021b54014823902260dec03c87810896122401682010496030c455857b004a00842ad85c30366108405a85290081005e387808b00021b54014806f0111002656f800309a2012c3308b6101022b9403e801f000600dc3c288b3074600e4101805f1116002403b803d0105002603e8003003e00e400b878500f21e0424487e3087222cc12583a3027a0744390802f00921bdc06880310e6206240e280190ba217742e985db0182167c2ae85c30b7a00ec02e81b3084202d40398009077e0152018c07d040600c409b806b00fe25d201cc78500f21e04459813d03a21bbc1148053009201c401c857d0e62153c059809680a71bbc114878500f21e0437b809500c6166c07380530e6100c61d0803080ab0bac1bc8ab9030101360248244803f000c268804b003e1e12025c4d70005005602a821902b6078a001c0150eea027400187070246000c383804b00ce023454f404b8eea01e43b8800700961a540ea849100061c1c07285f50a5e01b43948a99012e110c26084a50045012e003877500061c1c0ec824b00ce2a7c0068659024601e424887710c9220e4394402d867a0282001c09b173a1dcc03c877103ae002c016825d0096000c32c810702ae0adc2bd87af00f21dc404f801e8007012c373809b173a1dcc016800300b21d6c08680790ee2075c3ba83c901ca17e42fb879b0b7a01c402682290e52206c34a4059800601e43b881d7073213a421c8775092203942fc85f50f3614bc03888e504520244394404b973a1dcc016809b055601643ad80930096224c03b87dd03fd024e3b980790ee2002c12e8659003e1dd424883c90c92024c3948239012327e434a4059973a1dcc04d80790ee2075c005802d04ba024402c8659020e0adc2bd87af003e00b404d8b9d0ee601e404f877080b32e743b980790ee200b404d800300b215ec3d7809e81232e743b980790ee200b404d80990af61ebc0488003013f03943ba409186ba024204cc35d00b2024632c8239014e1a5202ccb9d0ee6026c03c877103ae00b412e8003021a0acc13c859712ea279c54f402d813200b40958202805b026c04c809104050066035801900b200b2018c0c1026e00c402c8974813b133c3b9409b800e1dcc2678774813300a454f409583061bf2049c7730eea01e40828770811f099c47a408d80520802044c95f0409021e125810a810b) (ReplayFast.packedGroup 4 0x240558aeb0e62001c001848913fe00cc2e8838f11f9003e00580810e620cf40068207008e0b8c019808f0cc21d8c37b83df14b21f7c0ad849f032500260558b610002002c040800d00120ba400780130022048a009cb61012e02aa008c001000e000c22581d50912129402785d10bb6264c3f089510f520f6407589ed00260b5c01f89ab00b61952007cb6101560e7c24b831b0009002602580010016020424b8067011a2baa003cb9d00961e1403c878080032e74000800700050016002869a800f008c110400181022e7424b8009000e007c0008003002e003c055801909ae075c2448011008a097408686610e620e1c22481c5067a26c42e885dd0bb609e43cd85bd1466101c0ab83d9021606740218077002a1d8a00cc4dd0396011200bc00100060dec0228839044100461a58061089224c2004c00309a200040018009001f003c11040098102001c000801f000612240eb8497002204fc0048017005220e404384d70cc21bbc3988449038a05b44d885d1071e09e43d4876300f6067200bc04509b2022a008c4970102000c00f800116c200241108029040e011c043820100921bdc26b86610ec6044c0084009892e2d840018221000200a403240078006134400180370069000600480070d161a7400080270d09001e004801f0006)) (q (ReplayFast.packedGroup 2 0x163c33086ef005622540c2815b04320a7c13c801d0dee21cc02b81bd052a0a4c162400f80020014055800b010200340048661000e000c1178074801300242b140058006135c000800b010202ac0918497000a02ac000800b01020024001800709122bac00687310892003c00881a1071e045c37740118002) (q (ReplayFast.packedGroup 1 0x2e7401b800309a2000c26b8001001602040558123000e000c002844b03aa04f4055800100160204244800f001a002419e80510ba217742ea87d90aa6) (ReplayFast.packedGroup 0 0xd8003006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h66 h73 h92 h113 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2456 u64 64),Z3883⟩,⟨(R (R Z487 u66 66) u73 73),Z1557,Z2755,(R Z3978 u126 126)⟩,⟨Z759,Z1869,(R u128 Z3297 128),Z4070⟩,⟨Z991,Z2234,Z3618,(R Z4163 u126 126)⟩⟩,⟨⟨Z155,(R (R Z1393 u89 89) u123 123),(R Z2564 u49 49),Z3916⟩,⟨(R Z541 u73 73),Z1592,Z2807,Z3999⟩,⟨Z802,(R u101 Z1937 101),Z3339,(R Z4099 u126 126)⟩,⟨Z1038,Z2264,Z3718,Z1038⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1469 u25 25) u61 61),Z2653,(R Z3936 u126 126)⟩,⟨(R Z598 u92 92),(R Z1653 u92 92),(R Z2881 u64 64),Z4022⟩,⟨Z880,Z2030,Z3439,Z4126⟩,⟨(R u71 Z1167 71),Z2332,Z3764,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1516,Z2686,(R Z3958 u126 126)⟩,⟨(R u7 Z710 7),Z1799,(R u58 (R u57 Z2956 57) 58),Z4041⟩,⟨Z922,(R (R Z2193 u41 41) u59 59),Z3564,Z4144⟩,⟨Z1205,Z2389,Z3858,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1358,(R Z2461 u64 64),Z3896⟩,⟨Z496,Z1562,Z2766,Z3983⟩,⟨Z771,(R u101 Z1891 101),(R u128 (R Z3314 u126 126) 128),Z4074⟩,⟨Z995,Z2242,Z3635,(R Z4167 u126 126)⟩⟩,⟨⟨Z160,Z1399,(R Z2593 u122 122),Z3923⟩,⟨Z569,Z1603,Z2815,Z4008⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1971 7) 37),Z3375,Z4108⟩,⟨Z1054,Z2269,Z3724,Z1054⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1499 u89 89) u125 125),Z2659,Z3941⟩,⟨Z609,Z1734,(R u128 Z2894 128),Z4026⟩,⟨Z894,Z2061,Z3458,Z4132⟩,⟨Z1182,Z2345,Z3789,Z1182⟩⟩,⟨⟨(R u1 Z392 1),Z1531,Z2690,Z3963⟩,⟨(R u7 Z723 7),Z1818,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4045⟩,⟨Z935,(R (R Z2217 u105 105) u123 123),Z3575,Z4149⟩,⟨Z1219,Z2408,Z3864,Z1219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1366 u59 59),(R u121 (R u113 Z2516 113) 121),Z3902⟩,⟨Z503,Z1566,Z2771,Z3991⟩,⟨Z776,Z1905,Z3319,Z4078⟩,⟨(R Z1018 u92 92),Z2253,Z3656,(R Z1018 u92 92)⟩⟩,⟨⟨Z185,Z1403,(R (R Z2618 u49 49) u59 59),Z3927⟩,⟨Z574,(R Z1629 u64 64),Z2855,Z4012⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3386,(R Z4112 u126 126)⟩,⟨Z1098,(R u37 Z2285 37),Z3756,Z1098⟩⟩,⟨⟨(R u71 Z328 71),Z1503,Z2666,Z3948⟩,⟨(R (R Z651 u69 69) u73 73),Z1755,(R u58 (R u57 Z2948 57) 58),Z4030⟩,⟨Z901,(R (R Z2164 u105 105) u122 122),Z3512,Z4136⟩,⟨Z1193,Z2366,Z3826,Z1193⟩⟩,⟨⟨Z451,Z1538,Z2696,Z3969⟩,⟨(R u71 Z740 71),Z1842,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4049⟩,⟨Z958,(R (R Z2222 u105 105) u123 123),Z3589,Z4154⟩,⟨Z1226,Z2420,Z3874,Z1226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u121 (R u113 Z2529 113) 121),Z3906⟩,⟨Z526,Z1580,Z2791,Z3995⟩,⟨Z790,(R u37 Z1912 37),Z3325,Z4091⟩,⟨(R Z1022 u92 92),Z2259,Z3665,(R Z1022 u92 92)⟩⟩,⟨⟨(R Z189 u66 66),Z1411,Z2647,Z3932⟩,⟨Z594,(R u128 Z1636 128),Z2863,Z4017⟩,⟨Z866,Z2022,Z3432,Z4120⟩,⟨(R u7 Z1141 7),(R u101 Z2311 101),Z3760,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1512,Z2681,Z3954⟩,⟨Z678,Z1773,(R u58 (R u57 Z2952 57) 58),Z4034⟩,⟨(R Z913 u66 66),(R (R Z2168 u105 105) u122 122),Z3524,Z4140⟩,⟨Z1199,Z2382,Z3830,Z1199⟩⟩,⟨⟨Z478,Z1553,(R u113 (R u101 Z2738 101) 113),Z3974⟩,⟨(R u71 Z748 71),Z1848,(R u128 Z3247 128),Z4060⟩,⟨Z970,Z2228,Z3614,Z4158⟩,⟨Z1305,Z2436,Z3879,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2458 u64 64),Z3884⟩,⟨(R (R Z488 u66 66) u73 73),Z1558,Z2757,Z3980⟩,⟨Z764,Z1870,(R u128 Z3307 128),Z4071⟩,⟨Z992,Z2236,Z3619,Z4164⟩⟩,⟨⟨Z156,Z1395,(R u113 Z2570 113),Z3920⟩,⟨(R Z545 u73 73),Z1595,Z2808,Z4000⟩,⟨Z808,(R u101 Z1938 101),Z3341,Z4105⟩,⟨(R Z1046 u5 5),Z2265,Z3719,(R Z1046 u5 5)⟩⟩,⟨⟨Z293,(R (R Z1470 u25 25) u61 61),Z2654,Z3938⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R Z2883 u64 64),Z4023⟩,⟨Z882,Z2031,Z3443,Z4127⟩,⟨(R u71 Z1172 71),Z2333,Z3776,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1519,Z2687,Z3960⟩,⟨(R u7 Z713 7),(R Z1813 u97 97),Z3052,Z4042⟩,⟨Z924,(R (R Z2194 u41 41) u59 59),Z3570,(R Z4145 u126 126)⟩,⟨Z1209,Z2392,Z3860,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1363 u25 25) u59 59),(R u128 Z2464 128),Z3897⟩,⟨Z497,Z1563,Z2767,Z3984⟩,⟨Z773,(R u101 Z1892 101),(R u128 (R Z3316 u126 126) 128),Z4075⟩,⟨Z996,Z2250,Z3645,Z996⟩⟩,⟨⟨Z161,Z1400,Z2594,Z3924⟩,⟨Z570,Z1606,Z2817,Z4009⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1973 7) 37),Z3382,Z4109⟩,⟨(R Z1072 u69 69),Z2270,Z3735,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),Z1500,Z2660,Z3942⟩,⟨(R Z621 u5 5),Z1749,(R u128 Z2900 128),Z4027⟩,⟨Z895,Z2117,Z3469,Z4133⟩,⟨Z1187,Z2354,Z3791,Z1187⟩⟩,⟨⟨Z440,Z1532,Z2691,Z3965⟩,⟨(R u7 Z725 7),Z1819,(R (R Z3182 u61 61) u64 64),Z4046⟩,⟨Z945,(R (R Z2219 u105 105) u123 123),Z3577,Z4150⟩,⟨Z1220,Z2409,Z3866,Z1220⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1367 u25 25) u59 59),(R u121 (R u113 Z2519 113) 121),Z3903⟩,⟨Z509,Z1568,Z2772,Z3992⟩,⟨Z777,(R u37 Z1907 37),Z3321,Z4085⟩,⟨Z1019,Z2255,Z3658,Z1019⟩⟩,⟨⟨Z186,Z1405,(R Z2619 u59 59),Z3928⟩,⟨Z576,(R Z1630 u64 64),Z2856,Z4013⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 (R u71 Z1999 71) 101),Z3388,Z4114⟩,⟨Z1102,(R u37 Z2291 37),Z3757,Z1102⟩⟩,⟨⟨(R u71 Z330 71),Z1504,Z2667,Z3951⟩,⟨Z652,(R (R Z1761 u66 66) u97 97),(R u58 (R u57 Z2949 57) 58),Z4031⟩,⟨Z903,(R Z2165 u105 105),Z3515,Z4137⟩,⟨Z1194,Z2368,Z3827,Z1194⟩⟩,⟨⟨Z452,Z1540,(R u37 Z2703 37),Z3971⟩,⟨(R u71 Z742 71),Z1843,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4050⟩,⟨Z961,Z2223,Z3591,Z4155⟩,⟨Z1227,Z2430,Z3875,Z1227⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u121 (R u113 Z2532 113) 121),Z3908⟩,⟨Z529,Z1584,Z2798,Z3996⟩,⟨Z795,(R u101 Z1932 101),Z3328,Z4093⟩,⟨Z1023,Z2261,Z3666,Z1023⟩⟩,⟨⟨(R Z190 u66 66),Z1412,Z2648,Z3933⟩,⟨(R Z595 u92 92),(R u128 Z1641 128),Z2871,Z4018⟩,⟨Z876,Z2025,Z3433,Z4121⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3761,(R u7 Z1148 7)⟩⟩,⟨⟨Z360,Z1513,Z2682,Z3955⟩,⟨Z694,Z1787,(R u58 (R u57 Z2953 57) 58),Z4035⟩,⟨Z917,(R Z2169 u122 122),Z3528,Z4141⟩,⟨Z1200,Z2383,Z3831,Z1200⟩⟩,⟨⟨Z479,Z1554,(R u101 Z2742 101),Z3975⟩,⟨(R u71 Z749 71),Z1860,(R (R Z3263 u123 123) u125 125),Z4061⟩,⟨Z971,Z2229,Z3615,Z4159⟩,⟨(R Z1309 u25 25),Z2437,Z3880,(R Z1309 u25 25)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1339 u89 89) u122 122),(R Z2459 u64 64),Z3885⟩,⟨(R (R Z491 u66 66) u73 73),Z1559,Z2764,Z3981⟩,⟨Z768,(R u37 Z1885 37),(R u128 Z3308 128),Z4072⟩,⟨Z993,Z2240,Z3620,(R Z4165 u126 126)⟩⟩,⟨⟨Z158,Z1396,(R u113 Z2577 113),Z3921⟩,⟨Z546,Z1597,Z2811,Z4001⟩,⟨Z811,(R u101 Z1939 101),Z3351,Z4106⟩,⟨(R Z1049 u5 5),Z2266,Z3721,(R Z1049 u5 5)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1495 u89 89) u125 125),Z2656,Z3939⟩,⟨Z602,(R u37 (R u1 Z1672 1) 37),(R Z2884 u64 64),Z4024⟩,⟨Z891,Z2033,Z3446,(R Z4128 u126 126)⟩,⟨(R u71 Z1174 71),Z2342,Z3784,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1520,Z2688,Z3961⟩,⟨(R u7 Z714 7),(R Z1814 u97 97),(R (R Z3077 u59 59) u64 64),Z4043⟩,⟨Z926,(R Z2195 u59 59),Z3572,Z4147⟩,⟨Z1213,Z2394,Z3861,Z1213⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u25 25) u59 59),(R u128 Z2477 128),Z3898⟩,⟨Z499,Z1564,Z2768,Z3987⟩,⟨Z774,(R u101 Z1901 101),Z3317,Z4076⟩,⟨Z999,Z2251,Z3651,Z999⟩⟩,⟨⟨Z164,Z1401,(R (R Z2615 u49 49) u59 59),Z3925⟩,⟨Z571,Z1627,Z2824,Z4010⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1974 7) 37),Z3384,Z4110⟩,⟨Z1076,Z2276,Z3746,Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1501,Z2662,Z3943⟩,⟨Z635,Z1750,Z2908,Z4028⟩,⟨Z897,Z2156,Z3508,Z4134⟩,⟨Z1189,Z2356,Z3792,Z1189⟩⟩,⟨⟨Z441,Z1534,Z2693,Z3966⟩,⟨(R u71 Z736 71),Z1831,Z3211,Z4047⟩,⟨Z948,(R (R Z2220 u105 105) u123 123),Z3578,(R Z4151 u126 126)⟩,⟨Z1221,Z2411,Z3868,Z1221⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1384,(R u121 (R u113 Z2523 113) 121),Z3904⟩,⟨Z512,Z1569,Z2780,Z3993⟩,⟨Z778,(R u37 Z1908 37),Z3322,Z4087⟩,⟨(R Z1020 u92 92),Z2257,Z3661,(R Z1020 u92 92)⟩⟩,⟨⟨Z187,Z1406,(R u113 Z2632 113),Z3930⟩,⟨Z581,(R Z1631 u64 64),Z2859,Z4014⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z2000 71) 101),Z3390,Z4115⟩,⟨Z1125,(R (R Z2299 u41 41) u61 61),Z3758,Z1125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1507,Z2675,Z3952⟩,⟨Z670,(R (R Z1763 u66 66) u97 97),(R u58 (R u57 Z2950 57) 58),(R Z4032 u126 126)⟩,⟨Z905,(R (R Z2166 u105 105) u122 122),Z3517,(R Z4138 u126 126)⟩,⟨Z1195,Z2373,Z3828,Z1195⟩⟩,⟨⟨Z453,Z1543,(R u37 Z2710 37),Z3972⟩,⟨(R u71 Z745 71),Z1844,(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨Z966,Z2224,Z3596,(R Z4156 u126 126)⟩,⟨Z1232,Z2432,Z3877,Z1232⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u113 (R Z2537 u97 97) 113),Z3910⟩,⟨Z538,Z1585,(R Z2803 u126 126),(R Z3997 u126 126)⟩,⟨Z796,(R u101 Z1934 101),Z3333,Z4095⟩,⟨Z1025,Z2262,Z3689,Z1025⟩⟩,⟨⟨Z247,Z1413,Z2650,Z3934⟩,⟨(R Z596 u92 92),(R u128 Z1647 128),Z2872,Z4019⟩,⟨Z877,Z2028,Z3434,Z4122⟩,⟨(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3762,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1514,Z2684,Z3956⟩,⟨Z700,Z1788,(R u58 (R u57 Z2954 57) 58),Z4036⟩,⟨Z919,Z2170,Z3534,Z4142⟩,⟨Z1201,Z2385,Z3832,Z1201⟩⟩,⟨⟨Z482,Z1555,Z2753,Z3976⟩,⟨(R u71 Z751 71),Z1865,(R u128 Z3295 128),(R Z4063 u126 126)⟩,⟨Z976,Z2230,Z3616,(R Z4160 u126 126)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2442,Z3881,(R (R Z1335 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z1341,(R Z2460 u64 64),Z3886⟩,⟨Z493,Z1560,Z2765,Z3982⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R u128 Z3309 128),Z4073⟩,⟨Z994,Z2241,Z3632,Z4166⟩⟩,⟨⟨Z159,Z1397,Z2583,Z3922⟩,⟨Z567,Z1598,Z2813,Z4005⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),Z3372,Z4107⟩,⟨Z1051,Z2268,Z3722,Z1051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u89 89) u125 125),Z2657,Z3940⟩,⟨Z605,Z1712,(R Z2885 u64 64),Z4025⟩,⟨Z892,Z2056,Z3452,(R Z4129 u126 126)⟩,⟨(R u71 Z1175 71),Z2343,Z3787,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1527,Z2689,Z3962⟩,⟨(R u7 Z720 7),(R Z1817 u97 97),(R u128 Z3095 128),Z4044⟩,⟨Z932,Z2205,Z3574,Z4148⟩,⟨Z1215,Z2401,Z3863,Z1215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1365 u25 25) u59 59),(R u128 Z2481 128),Z3900⟩,⟨Z500,Z1565,Z2769,Z3990⟩,⟨Z775,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3318,(R Z4077 u126 126)⟩,⟨(R Z1017 u92 92),Z2252,Z3654,(R Z1017 u92 92)⟩⟩,⟨⟨Z184,Z1402,(R (R Z2616 u49 49) u59 59),Z3926⟩,⟨Z572,(R Z1628 u64 64),Z2850,Z4011⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R u71 Z1988 71) 101),Z3385,Z4111⟩,⟨Z1080,(R u37 Z2278 37),Z3752,Z1080⟩⟩,⟨⟨(R u71 Z327 71),Z1502,Z2663,Z3945⟩,⟨(R (R Z647 u69 69) u73 73),Z1752,(R u58 (R u57 Z2947 57) 58),Z4029⟩,⟨Z899,Z2158,Z3510,Z4135⟩,⟨Z1191,Z2362,Z3823,Z1191⟩⟩,⟨⟨Z443,Z1537,Z2694,Z3968⟩,⟨(R u71 Z739 71),Z1839,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4048 u126 126)⟩,⟨Z952,(R Z2221 u123 123),Z3579,Z4153⟩,⟨Z1225,Z2414,Z3873,Z1225⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1388 u89 89) u92 92),(R u121 (R u113 Z2525 113) 121),Z3905⟩,⟨Z525,Z1574,Z2786,Z3994⟩,⟨Z780,(R u37 Z1911 37),Z3324,Z4089⟩,⟨(R Z1021 u92 92),Z2258,Z3663,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z188 u66 66),Z1407,(R Z2645 u123 123),Z3931⟩,⟨(R Z593 u92 92),(R Z1632 u64 64),Z2862,(R Z4015 u126 126)⟩,⟨Z864,Z2011,Z3397,Z4118⟩,⟨Z1127,(R u101 Z2304 101),Z3759,Z1127⟩⟩,⟨⟨Z334,Z1511,Z2678,Z3953⟩,⟨Z675,Z1765,(R u58 (R u57 Z2951 57) 58),Z4033⟩,⟨Z908,(R (R Z2167 u105 105) u122 122),Z3519,Z4139⟩,⟨Z1197,(R Z2379 u126 126),Z3829,Z1197⟩⟩,⟨⟨Z454,(R Z1550 u126 126),(R u37 Z2716 37),Z3973⟩,⟨(R u71 Z746 71),Z1847,(R u128 Z3246 128),Z4059⟩,⟨Z969,Z2227,Z3610,Z4157⟩,⟨Z1288,Z2435,Z3878,Z1288⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1392 u92 92) u123 123),Z2541,Z3913⟩,⟨(R Z540 u73 73),Z1590,Z2806,Z3998⟩,⟨Z801,(R u101 Z1936 101),Z3335,Z4097⟩,⟨Z1032,Z2263,Z3716,Z1032⟩⟩,⟨⟨Z261,Z1447,Z2651,(R Z3935 u126 126)⟩,⟨(R Z597 u92 92),(R u128 Z1648 128),(R Z2880 u64 64),Z4020⟩,⟨Z878,Z2029,Z3436,Z4125⟩,⟨(R u71 Z1165 71),Z2329,Z3763,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1515,Z2685,Z3957⟩,⟨Z704,Z1791,(R u58 (R u57 Z2955 57) 58),Z4038⟩,⟨Z921,(R (R Z2191 u41 41) u59 59),Z3545,Z4143⟩,⟨Z1202,Z2388,Z3854,Z1202⟩⟩,⟨⟨Z485,Z1556,Z2754,Z3977⟩,⟨Z758,Z1868,(R u128 Z3296 128),Z4067⟩,⟨Z977,Z2232,Z3617,Z4162⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2444,Z3882,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
