import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403964941) (lf 1925325) (lf 68727060930661)) (node (node (lf 11879456909) (lf 15435874328) (lf 11879456909) (lf 11879456909)) (lf 12148170915) (lf 117112149942421) (lf 8389566549)) (node (node (lf 103914654638235) (lf 125356405981236) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311931) (lf 139103053766869) (lf 3162371)) (node (node (lf 99517413531813) (lf 917583) (lf 99517413531813) (lf 99517413531813)) (lf 869299194305118384) (lf 130307497435301) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486540) (lf 14832738501) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 123155772080156) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 122060287918278) (lf 8523833403)) (node (node (lf 35736342749209) (lf 16644522042) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 9298154428528259072156) (lf 3178765)) (node (node (lf 56627600613411) (lf 126458870415456) (lf 56627600613411) (lf 56627600613411)) (lf 55531042054213) (lf 131407277777063) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 62128917192777) (lf 1144045712696983758)) (node (node (lf 116560313360516) (lf 116559507521576) (lf 116560313360516) (lf 116560313360516)) (lf 31339638497305) (lf 136903762026697) (lf 114852565098911132447113276)) (node (node (lf 2617548835) (lf 13422362691) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 1013431976446263456) (lf 3490073)) (node (node (lf 57727649128457) (lf 17046683760) (lf 57727649128457) (lf 57727649128457)) (lf 125908377182341) (lf 62129453998121) (lf 3293515))) (node (node (node (lf 112711552868493) (lf 2031623) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783085) (lf 48933972369429) (lf 974899)) (node (node (lf 50029859659795) (lf 123156845821996) (lf 50029859659795) (lf 50029859659795)) (lf 94905178115550791936065562) (lf 53332555817045) (lf 140204511707326)) (node (node (lf 24741763391493) (lf 17046683715) (lf 24741763391493) (lf 24741763391493)) (lf 12953575611) (lf 59930162520101) (lf 3457321)) (node (lf 32438613270563) (lf 99135754527527676485861384) (lf 109412288176133265261609002) (lf 3244383)))) (node (node (node (node (lf 13020446852) (lf 3441003) (lf 13020446852) (lf 13020446852)) (lf 97318390292645) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 11879587985) (lf 17046683672) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 121510330671253) (lf 7852433461)) (node (node (lf 103914654638229) (lf 138550545711156) (lf 103914654638229) (lf 103914654638229)) (lf 33539064438813) (lf 139103322218709) (lf 3252619)) (node (node (lf 125906229469349) (lf 16912449615) (lf 125906229469349) (lf 125906229469349)) (lf 869298094524989600) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 3288719403) (lf 14832738445) (lf 1135037413930401964)) (node (node (lf 46732801155093) (lf 16644276252) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 48933972287513) (lf 16980599019)) (node (node (lf 53328528777241) (lf 13087801408) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 140202833862875) (lf 3162383)) (node (node (lf 10847144907794593103878) (lf 139653010145376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042021381) (lf 1071984270166769830) (lf 3260743))) (node (node (node (lf 110512261111941) (lf 3244417) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715651750) (lf 123709085556937) (lf 7584211053)) (node (node (lf 10330428900450345582600) (lf 11275206696) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622837) (lf 6376104027) (lf 139104127525053)) (node (node (lf 11476967587) (lf 14228676692) (lf 11476967587) (lf 11476967587)) (lf 139100905906333) (lf 7181475939) (lf 3440925)) (node (lf 89464347826474012186542088) (lf 1630279) (lf 136904835915977) (lf 3244369))) (node (node (node (lf 139271) (lf 11274616856) (lf 139271) (lf 139271)) (lf 106114751766673) (lf 51133264076821) (lf 811091)) (node (node (lf 12483526811) (lf 16644407340) (lf 12483526811) (lf 12483526811)) (lf 102816351084699) (lf 68725718605853) (lf 8523849825)) (node (node (lf 55528088969221) (lf 123158724870216) (lf 55528088969221) (lf 55528088969221)) (lf 17114341567) (lf 107598382910851810972958756) (lf 3309867)) (node (lf 96218878664867) (lf 128106595147913) (lf 15906726059) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 130303739125925) (lf 7315497029) (lf 59930162339885)) (node (node (lf 10109185075051814354963) (lf 102265050841116) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 93091568007182266614972436) (lf 990909030104334484) (lf 16712007896)) (node (node (lf 8117288054694580748428) (lf 109963645616186) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 139103322218653) (lf 3416479)) (node (node (lf 125905692565637) (lf 123159530176596) (lf 125905692565637) (lf 125905692565637)) (lf 811075) (lf 65427854647335) (lf 3473729))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 7449600047) (lf 647239) (lf 69826572574827)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 1515687) (lf 15101272277) (lf 17114816731)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 1843297) (lf 3293455)) (node (node (lf 15503532199) (lf 138553766936676) (lf 15503532199) (lf 15503532199)) (lf 125907840344261) (lf 57731273498697) (lf 3424585))) (node (node (node (lf 24740957921293) (lf 11543085063) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 6107603027) (lf 974965)) (node (node (lf 10330573028833030774792) (lf 98967589650476) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 106115288703145) (lf 14832853203) (lf 1139548160517701820)) (node (node (lf 8338730055520019054755) (lf 15302418532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 15504023779) (lf 3457315)) (node (lf 128105521160357) (lf 1035941177416278210) (lf 136904835899561) (lf 3473749))) (node (node (node (lf 647215) (lf 12885426200) (lf 647215) (lf 647215)) (lf 1466419) (lf 102762974726248130400632852) (lf 2056419)) (node (node (lf 15944730714125) (lf 105565196386356) (lf 15944730714125) (lf 15944730714125)) (lf 9224227824150620029082) (lf 68725987057693) (lf 8523620417)) (node (node (lf 55528894275589) (lf 16644636744) (lf 55528894275589) (lf 55528894275589)) (lf 17114325167) (lf 130307766132963) (lf 3522861)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 16846250155) (lf 3391845)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3441009) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130304812884133) (lf 7315496973) (lf 139104127639725)) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447589) (lf 1827033) (lf 136904768684216)) (node (node (lf 8117414157133615890572) (lf 123157785346106) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 139103053652125) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 16644735060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1859779) (lf 108203214755541699262988326) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 104465954128038) (lf 16711950553) (lf 9372081034554964132026)) (node (node (lf 123708011454609) (lf 12885819456) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138589) (lf 123709890961569) (lf 3522835)) (node (node (lf 1035923583082487970) (lf 138553901154406) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 125907571875973) (lf 57731273269289) (lf 3162443))) (node (node (node (lf 9887797121270329483268) (lf 14227767303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 14698586323) (lf 958515)) (node (node (lf 50029859676187) (lf 109962706092076) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764072) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 55528088969251) (lf 2031683) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956063) (lf 15504007331) (lf 3309863)) (node (lf 8560118009301034123400) (lf 99135754527527676485877828) (lf 1049465172316979368) (lf 3342681))) (node (node (node (lf 1187857) (lf 1695768) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 119311307530437) (lf 1859763)) (node (node (lf 85837127663781805736280084) (lf 12080242740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 105181121531399715726917660) (lf 7584096321)) (node (node (lf 125905424130211) (lf 14228774996) (lf 125905424130211) (lf 125905424130211)) (lf 96716463925156082222497824) (lf 130307497681061) (lf 3424565)) (node (lf 1053937981860438178) (lf 876623) (lf 68727060930667) (lf 3539301))))) (node (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651620) (lf 1794243) (lf 62129722662989)) (node (node (lf 10805715081) (lf 917528) (lf 10805715081) (lf 10805715081)) (lf 1532083) (lf 121510599237829) (lf 8389566517)) (node (node (lf 121506840682651) (lf 126455917625396) (lf 121506840682651) (lf 121506840682651)) (lf 33539064504365) (lf 121510733455517) (lf 3187075)) (node (node (lf 95119098552453) (lf 1695856) (lf 95119098552453) (lf 95119098552453)) (lf 869299194305118368) (lf 1062977070778040516) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 8707709974640019669132) (lf 15906480325) (lf 1135037413930598604)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 1777753) (lf 8255266875)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 1826911) (lf 3195149)) (node (node (lf 56628003282983) (lf 15033303136) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692805) (lf 1071984270166999238) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 62127843385361) (lf 1076488969238724782)) (node (node (lf 31337759285257) (lf 123156577386536) (lf 31337759285257) (lf 31337759285257)) (lf 35737953443865) (lf 136904298930377) (lf 139105067180253)) (node (node (lf 2886000675) (lf 13423370312) (lf 2886000675) (lf 2886000675)) (lf 103915996946589) (lf 1013430876934635680) (lf 3522841)) (node (node (lf 89462576903014139050622984) (lf 16913465468) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172896167502018) (lf 136904835916005) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 16912449543) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783081) (lf 51132995624981) (lf 1007715)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 53332555816989) (lf 140204511576254)) (node (node (lf 55528357437477) (lf 17047249022) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 59930162274341) (lf 3506473)) (node (lf 58827831877675) (lf 114912455614661) (lf 16040960235) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (lf 130304007577771) (lf 1679437) (lf 62129722466349)) (node (node (lf 14027071633) (lf 92369446043676) (lf 14027071633) (lf 14027071633)) (lf 93089501971846011145191444) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 121506840682637) (lf 139650057355316) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860077) (lf 123709890928797) (lf 3285391)) (node (node (lf 125905424130181) (lf 16913129596) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 1062977070777794724) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 15906480269) (lf 1135037413527748780)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 12819308723) (lf 53332287234073) (lf 16980599003)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 17114603743) (lf 3211535)) (node (node (lf 11342766243) (lf 126459138850916) (lf 11342766243) (lf 11342766243)) (lf 97926090784102505085681668) (lf 1071983720075411622) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 3277185) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 123709085556881) (lf 7584194665)) (node (node (lf 10330573015638421438472) (lf 16644374568) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953526441) (lf 6241869851) (lf 139105000063196)) (node (node (lf 12013838499) (lf 15033172035) (lf 12013838499) (lf 12013838499)) (lf 7084401006900703232156) (lf 6778806307) (lf 3490077)) (node (lf 89464347826477860678582280) (lf 12027628456416746422278) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 647185) (lf 11543085080) (lf 647185) (lf 647185)) (lf 106114751733905) (lf 51132995510293) (lf 811059)) (node (node (lf 14631010459) (lf 138550008840236) (lf 14631010459) (lf 14631010459)) (lf 138001260044443) (lf 53332555767885) (lf 8523849793)) (node (node (lf 29140078338053) (lf 125357748158536) (lf 29140078338053) (lf 29140078338053)) (lf 140200686117039) (lf 107598678058756990325784612) (lf 3391789)) (node (lf 102816082665643) (lf 128107132035269) (lf 16040943843) (lf 3514795)))) (node (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (lf 130304812884139) (lf 5167947789) (lf 110016824881924623630434348)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 93091568025196665124454420) (lf 990910679573102740) (lf 16712007864)) (node (node (lf 8117414157133615939732) (lf 12482895930) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 139103053717709) (lf 3449251)) (node (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (lf 1614019) (lf 108203214782563847118798918) (lf 3506497))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 778319) (lf 62129856929839)) (node (node (lf 99516339626117) (lf 102265856147496) (lf 99516339626117) (lf 99516339626117)) (lf 12819259559) (lf 14564368585) (lf 17114816699)) (node (node (lf 106113677893777) (lf 123158187999296) (lf 106113677893777) (lf 106113677893777)) (lf 139100906021037) (lf 6510321697) (lf 3326223)) (node (node (lf 11745419427) (lf 139653278580836) (lf 11745419427) (lf 11745419427)) (lf 112713432342661) (lf 57731273498665) (lf 3457353))) (node (node (node (lf 24740957888517) (lf 12080021511) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605737) (lf 5704933395) (lf 1007733)) (node (node (lf 84628054252200188107194376) (lf 102266124582956) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184565) (lf 16846135515) (lf 139104060407996)) (node (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 15772459235) (lf 3178789)) (node (lf 6789194545579406164104) (lf 1646665) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 1597464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 102762974708232082422267924) (lf 2056403)) (node (node (lf 51129237069837) (lf 12080144436) (lf 51129237069837) (lf 51129237069837)) (lf 9224227824150619963546) (lf 68725718556749) (lf 8389533793)) (node (node (lf 88255274378863047984037892) (lf 138551887888456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019871287689390) (lf 128108474425541) (lf 3457327)) (node (lf 129205167038635) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 3424613)))) (node (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (lf 6936768500368374268044) (lf 14027432133) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 10469629980) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447573) (lf 1777863) (lf 2056315)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 33538661785629) (lf 9298167940976811344076) (lf 3522821)) (node (node (lf 8412526037914533249156) (lf 138552693194836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 108203214782563847118569510) (lf 3195205))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 1958095) (lf 140203773485287)) (node (node (lf 98966516703364) (lf 109962437656616) (lf 98966516703364) (lf 98966516703364)) (lf 1515577) (lf 16711885001) (lf 2072701)) (node (node (lf 105563922071696) (lf 16644571200) (lf 105563922071696) (lf 105563922071696)) (lf 139101174472885) (lf 1013431976714764496) (lf 3408153)) (node (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 62129454227529) (lf 3195211))) (node (node (node (lf 95117487743109) (lf 15033171975) (lf 95117487743109) (lf 95117487743109)) (lf 35737416572945) (lf 1794259) (lf 1007735)) (node (node (lf 32437539397651) (lf 11543371820) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 14967070875) (lf 140204578824383)) (node (node (lf 29140078338083) (lf 2031811) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705583) (lf 15772442787) (lf 3375401)) (node (lf 8560118009301034107016) (lf 99135754491495030974873608) (lf 1117020815994978472) (lf 3359067))) (node (node (node (lf 1140957193) (lf 14227767320) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 119311307530389) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 13893009460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026805) (lf 123709890978005) (lf 1729451534465237088)) (node (node (lf 99517413499043) (lf 15033172047) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 130307766132933) (lf 3473717)) (node (lf 1053944579064430763) (lf 12175328519692063703106) (lf 62129722712109) (lf 3359079))))) (node (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (lf 90673421238057828838834188) (lf 1925315) (lf 62129722662957)) (node (node (lf 11879456905) (lf 2031640) (lf 11879456905) (lf 11879456905)) (lf 1466531) (lf 121510599237781) (lf 7852564565)) (node (node (lf 103914386186389) (lf 12080513076) (lf 103914386186389) (lf 103914386186389)) (lf 33539064504349) (lf 139103053766813) (lf 3195139)) (node (node (lf 125905692598437) (lf 2031695) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305052832) (lf 1062977070778040484) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3162487) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 13758931085) (lf 1135037413930598572)) (node (node (lf 29138736029701) (lf 126454307012636) (lf 29138736029701) (lf 29138736029701)) (lf 828761849185206420) (lf 53332287332425) (lf 8255135803)) (node (node (lf 18143888220177) (lf 139650460008506) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187757) (lf 12913153249393756454942) (lf 3244301)) (node (node (lf 56628003266595) (lf 16644833376) (lf 56628003266595) (lf 56628003266595)) (lf 55530236715013) (lf 1071984270166999206) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1144045712696787118)) (node (node (lf 31338296188937) (lf 125355600674856) (lf 31338296188937) (lf 31338296188937)) (lf 12953526453) (lf 1117015867454554312) (lf 139105067180221)) (node (node (lf 87650737709102135901454371) (lf 1597519) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 1859683) (lf 3277083)) (node (node (lf 89464347826477860678582308) (lf 17047683198) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7822338331541218279556) (lf 128108608659657) (lf 3178833))) (node (node (node (lf 112711552966797) (lf 17046683655) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 46734814781461) (lf 1007699)) (node (node (lf 10404368998033204142098) (lf 126455380754476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 68725718605909) (lf 140203706269886)) (node (node (lf 29139809902597) (lf 13422420040) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117051) (lf 107598678076773038304280644) (lf 3522857)) (node (lf 58827831894059) (lf 128106595147973) (lf 15906726115) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (lf 103915460059301) (lf 5436448837) (lf 68726792429645)) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (lf 93091568025198314593337380) (lf 990910679573217428) (lf 205617131085926)) (node (node (lf 121508719763613) (lf 105565599039546) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860061) (lf 139103322218701) (lf 3326211)) (node (node (lf 99517413499013) (lf 17046683727) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 1892455) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154468903) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 1515699) (lf 1549291054346960968) (lf 16980598971)) (node (node (lf 35736342700049) (lf 12885549120) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 17114587355) (lf 3244303)) (node (node (lf 127004935774371) (lf 15301738596) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 1908841) (lf 3375433))) (node (node (node (lf 109960827576452) (lf 10469212167) (lf 109960827576452) (lf 109960827576452)) (lf 26941189365801) (lf 123709085524113) (lf 7584194609)) (node (node (lf 10330573028833030774804) (lf 138549740404776) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16711688377) (lf 104576584825608357357961242) (lf 139105000063164)) (node (node (lf 15235063971) (lf 15033983072) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 7181492323) (lf 3522845)) (node (lf 89464347826477860678565896) (lf 12027736546106338197510) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 385055) (lf 12080021528) (lf 385055) (lf 385055)) (lf 797232803100295312) (lf 102762974726248130400632900) (lf 679987)) (node (node (lf 14631256219) (lf 139649520484396) (lf 14631256219) (lf 14631256219)) (lf 7010609527555859234970) (lf 68725987057749) (lf 8523751521)) (node (node (lf 55528894341157) (lf 126457259802696) (lf 55528894341157) (lf 55528894341157)) (lf 12819325103) (lf 107598678076771388835266596) (lf 3440941)) (node (lf 129204361732267) (lf 128107668971721) (lf 16846282987) (lf 3539297)))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 130303739125901) (lf 7315628109) (lf 139104127639781)) (node (node (lf 29138736029715) (lf 10469531676) (lf 29138736029715) (lf 29138736029715)) (lf 93091568025198314593222676) (lf 14967054547) (lf 16711876792)) (node (node (lf 8117414157133615939724) (lf 13893058618) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221912093) (lf 121510330736797) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 108203214782563847118798886) (lf 3522881))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 909391) (lf 69826572574823)) (node (node (lf 117108525670533) (lf 105564391079976) (lf 117108525670533) (lf 117108525670533)) (lf 1466535) (lf 16711885013) (lf 16846250171)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3358995)) (node (node (lf 15503515811) (lf 15435956326) (lf 15503515811) (lf 15503515811)) (lf 125908377215173) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 42334217805837) (lf 12885426183) (lf 42334217805837) (lf 42334217805837)) (lf 26941055115281) (lf 6107586579) (lf 958563)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 14832853147) (lf 2089087)) (node (node (lf 24741763391523) (lf 917571) (lf 24741763391523) (lf 24741763391523)) (lf 69823350956091) (lf 15369789603) (lf 3211559)) (node (lf 8560118009301034123428) (lf 48933703852103) (lf 136904835670185) (lf 3539285))) (node (node (node (lf 1433745) (lf 13422362648) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 102762974726246480931749908) (lf 2056371)) (node (node (lf 51129505521677) (lf 13087703092) (lf 51129505521677) (lf 51129505521677)) (lf 9224218816401005428890) (lf 68725718556701) (lf 8389533761)) (node (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 128108474425509) (lf 3375413)) (node (lf 129205167022243) (lf 647245) (lf 1941613) (lf 3457381)))) (node (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486564) (lf 14832771277) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 13892812828) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 14967005383) (lf 8523849851)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 139652204838996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 131407277777123) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 1712209) (lf 140203773485231)) (node (node (lf 116558702747780) (lf 11274936360) (lf 116558702747780) (lf 116558702747780)) (lf 35737953542185) (lf 123709622493385) (lf 8389615725)) (node (node (lf 123156108116112) (lf 138551351017536) (lf 123156108116112) (lf 123156108116112)) (lf 106115557073053) (lf 1013431976714764448) (lf 3424537)) (node (node (lf 26940786663433) (lf 2031728) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289221) (lf 62129454227497) (lf 3244363))) (node (node (node (lf 112709673787525) (lf 15301640199) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446953) (lf 1744981) (lf 974947)) (node (node (lf 50029725442067) (lf 13892943916) (lf 50029725442067) (lf 50029725442067)) (lf 94905178124558541550665770) (lf 9224371956933029675162) (lf 140204578693311)) (node (node (lf 55528894275619) (lf 16912449603) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 1876069) (lf 3408169)) (node (lf 1400875) (lf 99135754527523827993837576) (lf 1925227) (lf 3244381))) (node (node (node (lf 9731940489) (lf 15033171992) (lf 9731940489) (lf 9731940489)) (lf 1482931) (lf 121510330785989) (lf 137454121795762)) (node (node (lf 88521223397525) (lf 116560312827956) (lf 88521223397525) (lf 88521223397525)) (lf 35738222026797) (lf 139103322218715) (lf 1729451533659799616)) (node (node (lf 125905692565667) (lf 15034081376) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171361) (lf 130307766132901) (lf 3506485)) (node (lf 1053944579064422562) (lf 1679555) (lf 68726792478821) (lf 3408231))))) (node (node (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 1925339) (lf 68727060930637)) (node (node (lf 14026940553) (lf 16912449560) (lf 14026940553) (lf 14026940553)) (lf 12550824099) (lf 119311307415701) (lf 7852564533)) (node (node (lf 121506572230805) (lf 16644472884) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860085) (lf 123709890928845) (lf 3227907)) (node (node (lf 99517145063557) (lf 2031823) (lf 99517145063557) (lf 99517145063557)) (lf 869299194036617376) (lf 1044961022799544484) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3228023) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 15906611405) (lf 1067481769849749676)) (node (node (lf 46730922074117) (lf 10469900316) (lf 46730922074117) (lf 46730922074117)) (lf 846776247694688404) (lf 53332287332377) (lf 17114833147)) (node (node (lf 35736342732825) (lf 12885450816) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 15101321435) (lf 3326221)) (node (node (lf 10846892702916925472774) (lf 138553498501216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042086981) (lf 1044962122311188646) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 3211649) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 101553901283135817486237712) (lf 1144045712428351662)) (node (node (lf 48930482233353) (lf 126455112319016) (lf 48930482233353) (lf 48930482233353)) (lf 12416622761) (lf 1794139) (lf 139105067049149)) (node (node (lf 11208532131) (lf 14227767363) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 6913040483) (lf 3391773)) (node (node (lf 89464347790445215167578120) (lf 139654889193596) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8412634141899923931268) (lf 128108608659625) (lf 3211601))) (node (node (node (lf 918820095555379332) (lf 10469212184) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390276241) (lf 51133264076869) (lf 1007667)) (node (node (lf 120409073885339) (lf 11543642156) (lf 120409073885339) (lf 120409073885339)) (lf 138001528610971) (lf 51133398294557) (lf 8523849841)) (node (node (lf 55528894308389) (lf 116561655005256) (lf 55528894308389) (lf 55528894308389)) (lf 12953575599) (lf 107598678076773038304280612) (lf 3195179)) (node (lf 10994736874783114616866) (lf 128107132035271) (lf 16846266603) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 95119232770189) (lf 6241755205) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93091568025198314593337364) (lf 972894631594852500) (lf 136904835801273)) (node (node (lf 6936696433977169445004) (lf 13087752250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977645) (lf 123709890863261) (lf 3350935)) (node (node (lf 125906229502117) (lf 17047347326) (lf 125906229502117) (lf 125906229502117)) (lf 680003) (lf 65428391780391) (lf 3440961))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 4228243495) (lf 663631) (lf 62129856929895)) (node (node (lf 46732801187861) (lf 94569274638376) (lf 46732801187861) (lf 46732801187861)) (lf 1564857) (lf 1549291054346862616) (lf 17114816747)) (node (node (lf 53328528744465) (lf 13893107776) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021045) (lf 1144037465621479630) (lf 3260687)) (node (node (lf 11745435815) (lf 16644866148) (lf 11745435815) (lf 11745435815)) (lf 117111747322053) (lf 62129454243941) (lf 3408201))) (node (node (node (lf 1155085) (lf 11274616839) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 1728595) (lf 111225344864161882050265136)) (node (node (lf 10330573028832560971784) (lf 139649252048936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16711622825) (lf 14967087323) (lf 139104999932092)) (node (node (lf 11476983971) (lf 15301640259) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 6913024035) (lf 3359011)) (node (lf 128104447402149) (lf 15503794375) (lf 136904835899593) (lf 3424597))) (node (node (node (lf 647199) (lf 12482723864) (lf 647199) (lf 647199)) (lf 864788446912544912) (lf 102762089264516544363790356) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 9224227824150620029098) (lf 53332555767837) (lf 8523751489)) (node (node (lf 55528357404677) (lf 13422690376) (lf 55528357404677) (lf 55528357404677)) (lf 17114325179) (lf 107598678076773038304034852) (lf 3457325)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 16040943787) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 130304007577765) (lf 6241755149) (lf 130307900350637)) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (lf 99517816152213) (lf 1777875) (lf 136904768684216)) (node (node (lf 8117414155484147122316) (lf 116560715481146) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 139103053717661) (lf 3490053)) (node (node (lf 8412526040113757855906) (lf 14227996756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1728707) (lf 108202919607636519910162470) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 1695943) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 1564839) (lf 15101272265) (lf 16846119099)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 123710025212065) (lf 3490067)) (node (node (lf 15503581351) (lf 16644882534) (lf 15503581351) (lf 15503581351)) (lf 117111478853765) (lf 62129454243881) (lf 3539273))) (node (node (node (lf 9887797112474236461060) (lf 13422362631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695672361) (lf 1745107) (lf 958547)) (node (node (lf 32437673631771) (lf 13087637548) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184553) (lf 14967070931) (lf 8523735103)) (node (node (lf 29139809902627) (lf 1597552) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 15772475619) (lf 3227943)) (node (lf 8560118005452542083208) (lf 44535120453641) (lf 1117020816129425608) (lf 3211609))) (node (node (node (lf 13825851536) (lf 647192) (lf 13825851536) (lf 13825851536)) (lf 3557187603) (lf 102762974726248130400518164) (lf 1859795)) (node (node (lf 51129237020685) (lf 109963242962996) (lf 51129237020685) (lf 51129237020685)) (lf 9224227823600260169882) (lf 68725718491165) (lf 8389402689)) (node (node (lf 99517145063587) (lf 14227767375) (lf 99517145063587) (lf 99517145063587)) (lf 4362592289) (lf 130307497681093) (lf 3391797)) (node (lf 837765199746654370) (lf 745551) (lf 62129722712165) (lf 3506533)))) (node (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (lf 8707655931444491223180) (lf 15906513101) (lf 130307497500845)) (node (node (lf 15944596496389) (lf 116558702215196) (lf 15944596496389) (lf 15944596496389)) (lf 103915996881045) (lf 1827015) (lf 8389615675)) (node (node (lf 18144022470681) (lf 12483166266) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3227913)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 131407277777095) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (lf 12819226795) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 116560313417877) (lf 13892911144) (lf 116560313417877) (lf 116560313417877)) (lf 35737953542169) (lf 136904298930389) (lf 8389369917)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 1013431976714698912) (lf 3473689)) (node (node (lf 57727649128487) (lf 16912449648) (lf 57727649128487) (lf 57727649128487)) (lf 125907840311429) (lf 57731139051561) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 917511) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 48933972369477) (lf 974931)) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 1810525) (lf 140204511707358)) (node (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (lf 11732696719070832476190) (lf 59930162520133) (lf 3424553)) (node (lf 32438747504683) (lf 99135754527527676485877768) (lf 7315742763) (lf 3277149))) (node (node (node (lf 10805715085) (lf 15301640216) (lf 10805715085) (lf 10805715085)) (lf 12550840499) (lf 121510330785941) (lf 8389566565)) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (lf 35738222026781) (lf 123709890977949) (lf 1729450434148171840)) (node (node (lf 125906229436579) (lf 15301640271) (lf 125906229436579) (lf 125906229436579)) (lf 7121298999747529801888) (lf 128108474179749) (lf 3522869)) (node (lf 1417261) (lf 1794253) (lf 59930565189677) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb625184ef025211bc07d839b0742013c21683ed12e92c7e1d0846e960b1a9c58289a912c61aa44c78b1f115a272c369834116932cfc49f4b478ba22d0e1678692963b0d3c15c4b058d4e2c7c456890b0d121ab44928273160a0a344e2898f12c62bcc58e8341127d2c7e353890b0d121ab44928273160a0a343bb87110eba27144c789630d5202bc5a3893f168626a44ea8b3b166225d44768b3d0b5a17444e08b1f119d2d0e3be87190fa61ddc388873b09de2d0c2e785d112ea233c2528889166704a45994b438ce22d0a5a3c6a712161a24356892504e62c1414689c5163a2d1659f89a896871a442c184a316830e6c2374b3f8df2270258ec7770e221d7459d8975167a16b42e889c1119e097458e4b3d89721a4259dc4c31673173c3484b37859e233a582c6a7138a242c34486ad124a09cc4b1898f154a19c40a985850b12173c2e8842112ea233c0af88ed166224fc17d8b21051e1ddc388873b164622b45828889166b12a4599c04101a52cc619f86d2965b1ab4353892504e6258c4c78aa50d522cb2597c6710ba61612596c61b0c422c5c4d989fd11d92cae4e583410da52ca60a98290964f171c2c241178692045a592c0a908e52c8e1a486d2964302a44444b1f84ae2c760e68b1b8082222258cc33f11d9045e0328117044603540ee82e0962f263c4b182f9060a0c0c45688ed13962c5631086d29627186c2c24b1183560ae2587c3bb0b111efe0b081cc8e170fec38587be961b01941124b0b8ce60ebc259848a96131fac3a04b078ce2154c4ea86ca960b049c4444b038772161a580c2b9069e03341bc89e793ce1cf257fc239010a01da57ec7790ef61c4c38a883b0fea1b04331856695f30c0c57c4afb866607cc1114af984e6280257bcadb0316075c2c28587084600841e24af58b8211041ef4af38da61b3435489d495e315441e785c50b4d23962d685650ade151c0b6816711ca172c4574ae38a022b8a577c509097e124a576c68901520a520cec28306c20bc20cbc19700060672575c683063a0a323c3c32304fe0a821afc07306be1cbc40b878695d3062c0eb4ae7811201da572c3bb09152b8e22c849095c30cec5164adf86761b3a56ec551076a17142c34adb83160f042c34ad98a561b7a56bc52708b6128256ac45909152b4e2a9858295730da455c47b9811208ec03b47038e061ee41fd4ad184e60bec1464acf8a8e159a566c5e30c8a091c12082ee959702a4254828f0cda11ca564c6a105b92b1e2b58ac593c20a32561c90702ce26ba560c83b0f9f20bc3e74abf80ee0db60f5836c957b0ed42c14abb8ce21b423ddc7bb07f50db61b682ee8e971c643a54ab98d4e1b8a55bc52b0dc52ad60ba81d2956707bc17a4ab18a2e115c2464aaf8d5a1acc4e34aad86c601da555c3350d9d2aa637b89c294430b545104aa78892150a552c6a90d561022551c51706821b3a519c8ab115a28cc4464aa186d601da54fca0b08e52a76187831311d52a6e50582929533241c3448998952f2a0c47e868512012a562a885829527063c548c61d0b092a3e0bd8a888e8f20e43a34a8d8276150a545c42308421b2a544c34505412a1e35386ca950b1a9c30e86ca95071a1c34489928f53205c3d44a818d660bda519c6a7146520f640e883c94ff1dfc1484a7d86d21b8253dc29114f327842b54a778fea20743e84a75847201da539c7150ef51d3638e874c8edf20743b74a7184c601da537c8390fe129b60bb82a094d70a041504a6988b21232533c6cd0da61aa44ee4a65863e13d43604a63879e169a3b5c8390ed5297e52f877894c30cec1514a5f905e1db2513ca270f9927be4f787f094bb239c132893894b718743664a578622295c1458a59939a1e3252bc31106f11d9e4198766929325240044a5592f201da3f9c82f0fe5243e487800894a719d43664a518d4e1b7a527c2c90d2929362e1869094971e3c389873d0199292613e82a0948f186c2c48a4588421b4a521c55b0cf929062aa867d0d8a162251fc07307f61cac41987ba947b0b2451dc4b50d2928e622b839b091d28de33b84790b0d28d6285848c94671b34367861913b928c625f8a2a945f145c3674a2d8d4e1b32515c509091928a62e186928fd31fac3f44a2790721f923ffc82f0ffd28961e085889447035416f4a1f943e0a82510c4770541287e0bf81930011287622b867c9437145c3684a19896a1a5a50bc4590cf91dfe38e877e942b115c2504a13819e28463bb8a0f90721cea506c3690dc5282e4f9877c904320843374a0982a61612503c0b7054d281602f82248e671eac387c0730e1e1cca501c05f00ed28060af828c93ff0c744fec16d051927ee099807693f304e403b49d993b211c24fbc2730d820a3c4fac9cf107527ce38c87d293e309cc14749ef90721e3241bc839106d27b6168838093d70b2434949e98fde1fee42187fa93cf20bc3c749e581f603e402980db01ae1c2600080730e0a20cc395470780021c2438349e38ace27863bd89df903a1fd23cac71d0f29277628085130811276e1b4836f069527663c689d790721f324eac4fd0a1a10224e9c00107f61c1c41487bc93a314243654521880e14824e7c7130ef1273641c877685cb0cc417282208caf04d403b447782ee061c0044405880a0022237c46f0cae11da4e5c5050a3210224e4c3b50915) (ReplayFast.packedGroup 6 0x17444e08601136520f6134826100ed1fd641e87f48e870cdc150473d89562cca38cc82f0e79045e35381171352263c354896300c226744ee86730e3212c424647198d4e258c4c78061133a1d0c5338719022e26a435489dd154a19cc507848b05320ef4595c10901751d0e35386a912c6263c5528117135201844ce89dd0ce61d0a507c6a700c2267408b8b688e331a9c08b89a9131e1aa44b18061133a277455286730e32299c3a1c4230962122a38ec71d0e851c663538117135201844ce89c50ce612fc518829b0d29045e35389c5022e233c4c786a912c601844ce89dd0ce62dec38c8777896a1232395c2bf127d1c662438715859e1a52388c72b00e5045e35389c5131e1aa44b18061133a27745528673022e108c5bc411796ea1a9c444877700c226744b1898f154a1ab44928a6716f60ebc1dd8975136612ac0208a0f022e242c19d8345127e23b412982c302c607343b087150e7e034208bc0930d4e258c4c78061133a299c17c88890d52277455286ad124a1a6c0b382c10d0e028408b88ad0e222cac1a4875d127e1c644764b7b8d4e258c4c78061133a271435489dd0ce62de625a848a941f010417c8b7912160cec1a38345127e22b4476825305862ccc0b18a0f03992de6139816705820a2c5bbca1101a52dd62d686a7138a01844ce8b73896a1a423bbc6a70eee22225b8c9e105252d5605b82a28eef1a9c35486ab0d5a258c4c78aa500c226744ee8777135204745aa4777823a263c4b18129026222b449f8b2b068210ac0768114822f09cc3bb8783051e0a34050815302da045a5b4c4b113512d5625882998ce6150c20d848a80c31a9c4e28b55127e0a644ba806105922da25b7c5c90d212db6032822296d7130c34a4b698d2a130c5a24b678e2a1d825b2c5d516c712ec34b4b61858e2d7e0d882b896bb0b141504b5b804e02f25acc2d30d252d5e20f841d0da52d5635389c50d4e018414c897515e70b4c522c4bb0d291d7e417875e943f19d40c482d105411d0621285888e33094c0e642998d4e0a644e2471381462cca14cc6a70e2626cc03089630cea0b2414c893f0676287a14cc6a700c21c4c4d98963131e2a9414c85d1119e1c6416188888e331a9c44486a70e2626cc4b1898f154a018414c89c10ba2233c12e82c90d2a128c2d6861b0cea010452282f9068e22b409380a31602034c0cf874103961c643b14a458d4e263c4b1867505420a8c579815301262d344d442998c3619c42c285830d260a6452247138d4e271438989eb00c12d4e26f846e8e271a9c38989c48f7b1ef41fd4b4d82622cda23bc96308ed2cde12e82c30082073458dc0d3141f1d8440e873e8e27018416487128f9b283c3e64b178ade1de6537875c8e2716b403086a70cea1a543bc86c50542054c38947798d2a0e8403086a70cea1de43fa87150fa22c5c04982a3068e22b40518888962f128c23784b909be26a436984ef068e22b23bcc5ad07421a1403086a70cea1de40a98a8911da058c46785cb138226ec3028a218a8e15923bcc6a70ef224fc2d683a10d0a01844c789630ade270430288ed068a2bcc3f8c6f913511de62d683a10d0a01843538963131e19d419d82d30d2a0a8c15084a30126054c3898af30da626a426f8b1f0f9a1f4438887150f5e1fd42b585471376172c46789c108822c6c1f0471389460e8434289630bea15bc4e087f10e221ebc25c89a908820f844448a210082233a030c6a712c6263c55286ad124a1aa448582730d12271458b806105761de44ba8b3711120b0415f80a9119e24fc34985d113660e8425c89a90e261fd438a877b0fa20a4c58f816d09be23b43108b308e27172c4dd85d11366151c2d687130ad6188419f826502a62cc42148224966f1a9c4e28061165b0aec34a47798d4e0aec34985d511120b0446740618d4e2714485868912c6263c55280610bea186c3108b2d138226cc476877b02da1c543fa8b2112ea2d442d685c90ef2159a590c3a10b7615ba582c19f0389045e476811711592a9e0548a8d894e04c406649d5815e272e2778b1e8ef3151c4dd40618d4e242c59080608e2723b44728605138101863538aa7127e1aa4356892512c6263c552890b138a2c5c58289b30d1209cc147877b0e2a1fd403088ad13961b4c1a488ed02da1c4c34885ad0ef225d42e489bb13821f4e2a386050acd1de63898691151a1a52389c4b916890fb62b5866908e5018635386a90d5a24944b1898f154a242c4e28b170d1209cc147877d0e321f4c3bc87130e922a9c49f8b05136603bc59f89a913aa2bcc1a5806107da2222030c689127e09cc1478b3f13522d34348806112ea2a363448273051e1df438c87d30ef61c543fa8b37074216b434481670ad619a423984a91111018634885ad01de1dec38a87f5089217242ea89bb119e151c0b3856b073610b40308a8c96a312ec3484b1f894a2c7a553c6a70d521ab44928963131e2a944858b170d1209cc59588ad015e0a3c3bb87110e762224553850d16a12a9e35389c50d521ab44928963131e2a944858b17160a26cc59588ad015e1a24139828f0efa1fac3e988890ef61c543fa87790e261d243bb87110e762cc436983ed06fa2a9c5a8c9a9094e2d3e09480cc954f23b43448b4d154e1a444ba89c1074218144724b4d8d1e2cf21f6c6950d260fb45a5c4b91351)) (q (ReplayFast.packedGroup 6 0x1042e081cc988311543964c3f83c2153c0a24c3d806e072261dc25500a2081a600c4b91801303e4bc833f1846303a610c005184130e612b81cc986f114c2384c35800e00144094c33897624aa618c007000a206a617c6cf0d561b4c3108619125e308c003881a985b02cc40e4c19922a3062615c68901520a3a614c6051641309e2e48b50984b0a040bd82a098333064611c6cf0da61aa435586210009308600387ea983f1b3c36986a90d5618846054c1d897625ca60dc0071045306636786d30d521aac3108c17800e243a60ac04115e9304e0038808982301042558af4981f1b3c36986a90d561884606c0071291302e003881c8e13077c3844baf82c62b3a5c1c3a308dd2d3649c82d312092afe218873307191f4e0b186850fa52a062fa8566946728cc44682fd112128ce17f831511a5258e0b181cc92bf0cec16982a292b718ec2d149578ce612324a9c331140925460f78be7000d2536226808e928b1adc26e49438aa619f2494c28306de2a0247ac2870805085610a82110059235e07386b7175d09d613a82770e0d22e621384230921225e141836f10e71acc1774843918a1804464483989aa1adc2018833850e0bd2418c673091d20be33d8490905b222c0b388a290570e4c248482989562d3221bc331157d102644e8a3287a31aac5c143cd886e0f421c6c43107190f2e21883ca871b0e341e643cb871a0f2a003c0070811001600284088013255c0044827929a0022412c95f0011208e4398008903b256c004481b92520022409c8f50011202e4a980089013225c004480792a20022402c9630011200645c80088fd7235c00447e3928600223c4c9450011100e2018008872b0e540044397872e00221fec3fd00110e4e1c9800887330e6400440018f120002393c7890e4d0fee3f183fa80e71f8c039479f8fc61e7a346c8290d191d5e41487568f4f20a43d347bb90661eea382c8330e091e6e419879a8e4720cc391475190621d4238dc8310e351e8e41888128f2f20c43d140918f2e024200cc79700311d963cb87648ee31e5c3b8466f905e19ba3d8c82f0f611cd641c87348f0720e43c147298fd61ca2386c7eb0e191ed63f587b48e6f207439b4233903a08ca398c81d0e611f6e40e881a8f83207440047b3903a1eca39cc8430e71133642184cc828b210c0a2472d90861cb2346c8270d191dce416868c8ea32094346474f90561a32337c8230cdd178640485e08e7320142f047379016178239ac8070bc113363ed84cc87f71f041fd42338ee608ca0a2c74f02891cc63a8814481231ce4048472d8e6a0242394c737012101ce39880728e371ca403947178e5a01ca00cc71b00311c3638b801880031c3400049e5861227925a6c5c116992cde2e08b3695ef001457b43ed8d0a0fb2565c68915952afe1418abe9467225c5194ba98ca22ea2389c4a50e252bf633f8afc959b10ec56648e58d0e2392590c68516410a662838298960f0e6458349ff8cfe27fa5d0c68317412ebe1b08bae970711645c14b698d062da257dc61915f50db6141836c835300c40d441a78062069a31cc4350c71111e2178446875b0e2c1d64525886614921d5c38b0755010e0178042879b00cc1e643cb80660f2a222c42f08891ee621d87b8981310e45734a8f85022a3a1e2c3930789190e21d86428a5f10e429743c387260f0a1e3c393078d190621d86408c8b10ec32246478876191a1e8c39507a12e9e1208ba6980f18d4602c5470b29300e1b48386980314ac29e4bff879e168a179c2f300e52ff608a8bfb89b603b2382c70500012fe602281d297ef277c2b74bf585be1dd43c0c8430f0129d60448a7497e70b6415c4bf18aaa05425f7c66b0acd1d4e295853e8e03009c0604173800205cc38088310ea52fb6335829097d7107c0474821908620825f4c1ef05dd2f9e35a82ee83e307c40a84be58e760332269c4d3099e1b8a552caa5051d2f8e213842904412f865db86e3035e2f7e33a82b897bb1acc3704bd985060cc45ec4bdb85062f6635a81f305dd2f5e434816710fd2f560b389ac97a702140164bd1815221c25e7c0eb05e11196232846c902f18ec370472f8e061e62179c8170e5d0bb6179867505d92f360b388e29797109c28d4bc989a613541784bc7864a0d941c24bc585221d840e244658cd211942b54bc3835e0ae2268c4d1099e12825e0c36700ed2efe5bf8afd05192ef60b6815f11892eee0578866977309ac5384bb78dca1b8c21d86750bda0ae40d88642976b0adc0e94bb386e201da290c4010a412ec61658386975f0a0c19382f0975b09ac03b4bab8c1e18244d64ae980922ba25d4c6610cbe2e625d3c5ef03f12e960f781509747012c0ec4ba184e60c1c1494b9f90621c04000479d90521e7238fc8290e3d2e7616a82a8973709941c04b8b8d122e2a3adc7fb0eb52e661478a0b08e12e5e22b8490972b0b441544b93862624fa5c8c0a1170d1f0e3e183fa971f115c2474b8d851e28440644b8b894e02a45c34b8982ce16f40e64b8781a628441474b8584e60bec1474b258d122c925c1c50109b92e0619c82a896ff19fc333866b0d821fd42b34b7d94ee15925bdc68109da11c25bac66508e12da618389f096670afc14a4a2187422882560c291154b19b42384a7395da1d86539876094cf1a043608ac108e1283e25c869493bb) (ReplayFast.packedGroup 6 0xb04051812704ba0c445c2837912461bbc1a78aaf156e271a2b1c76302b226c42e78973008212a44df80a30b5a24242b1893d0586049c12e8b370396054c0cf827d0592317417c8b008ac730742f64159937e17b405185ad131225744318563137217244b984a90742289c59687f702b21f5438e8a9e82b30e842548685014611bc2398c9909ce19a40b48158965b2c2454fcd5b183a24f2513c6850582059c513866b0cd21c8e54f82908ac715740dd89bf0bda16b42c685d909862cb42b183a70752151c34280a31312218c5b582c9059a242449e8167024e09741888aed0efa1dec4e78b090e962d9c4ef878f171207142b38379007a068c302811b08ce033208dc0f901f6046c02c87230e21158e2b18d6d8576283a2b1c563196b356449e45638a8e158c6b089088ac71a140b383110ad6278457641598aca05642b14c1d92120b4c5074a278d0a059c65a47338b2a164c0d187328fdb0b3434a45ed8bda269c4df86f90d2a0b3449e47338e660f2a2f6c9a709de04a405185ed0fda23322f6c9bf0d1e129c2ea85d112e626c42208d6d144e17b23f6c68f09de04a40518c1d137e129c02084410fda17b64df85350a461be4376893d138e0da437186e50cea17b415c85a11adf09143214d6d963e30726b5c48b091a35a601483c6906320c421089569a7b17fc69e4d67850a0e4a6b2c52b1429358e2c48029121d18f631e86e09ac30b24507474385f20c4c18b831911de234c4488743031a05ec4874d5f8c1e31e23e6c7cd019d35762b2866908d9356e16180a3024e2cd269dc3371a7535661668a0e9aaf283c4d04d5598ba33bc0c980bc9aa7283c470480b914a02cc4054d51859209f41524d4f8f661f42695c3431a553536140881c9a97035c08f80f89a930f3c2d185a718e2091420386449a570b2413e8c5d0546009c6954d47859a0da41c14d45894e2dea6a1c3b9072535060c9817f072528161348a049a7f114c2394d3d8a9231e269dc383071209a45504d39804e101269bc063102534d605989489a670b8408d82dc912b1ef42a58706909b213444a8a3e8b4b15640da85a48e870a84154828119fd063e0c787429a6329bc4eb83a902d20fb2697c301060e23c2696c85f12aa28fa680c54b1a012d065a085889a5705ec40d4d298aa217142c24c9199220e3c51f485d92fe253c42e8a3e9a4f05fc4004d2586d22ada691c62f0b251efe01b87be9a430f2c2cc4d1f8aaa162268ec03702d2073268dc1cd0282072a68cc27d058a0da415c45638c0617dc2b187c30002114c04b8472981b262c0038005104925e64bc8c0c98371aac3548879000a306a68bc34f156d345635486ab1861344e68689ac84ab09540e64d11807a04940694d0f8c42342a686c61b1a17260c0038005001134260cf85949a0f1aa435588fa985f30bc46a4d0584e630aa681c25704ba2352680c1590acd2d7613e8b5c99ff02cc4874cfd807a04b40694cfb81de02f260dc8790d521aac60d4cf9867633ba67bc70b099918ce38287070e2218cc3de4cf58d5603b2679c33b068e224a678c063100933be13e82c5054533b61a28347111933ae30e89ac99d30e5c1cc867c99cf00dc00b81cc8e1711c42078472899b1c2c3ef84f88993114406f84e709921332672c33b01de338e13e82c505462d6c150438f871e0e2c2394ce18c3a1b4266fc1210199132622884c908e133760548b8499b30e3c1c8882095772aec2c448bf917e336266dc6030f79336600280071001335e25c88c2995b0cfc6564cd58972269a669c2f905fa3174475818d02f62092668c5cf16c5333e3ab81a8999b2adc4d24ccb8efa04a46444cc999160a42663c0c1023133162fb85490acd330e22884e108e133061d885c50b0532fe6598970997b1aa430a86d09977064c0bf881c981b00146064cb98972264265bc3470d9d32d62b587f90fee1dfc4f982910cda2c92659c0410952033a653c15f05822bb43bd876f0efa081c101805500a6329a658c2070406015c0f187030e4104460768110995f0b34656c83d0711325664a8694995717242a3891c99530b345224ca7815209cc0f081e30f7a1c1c22980db0e51329665088d4994724ac650c2cd0d2530c64978c30993f172449b4c9d84e601042548a131855326e25c8932993312a46264c9795da284459a4c9589762362609c00518252f360af8bcc99271df44f98b24992300bc0674c8f8ec20732646c15f1885322e3be8c8996120332643c17d10351f063d3827507960a441acc5930f821dea1abc35706b21c5a58dc2c116362e223e2c5470b66159a223c4470e061f1263ec0a309de31f43894c8594de1eba641c7d11903277c2b54c7f8ff215aa63ec73b13ae2c7a63dc9df0acd1fb63f6871d019530d630d861511f723ec61a4c7982c6159a63bc5e30c8531d60308ab698e704c409388a098e314bc2504c6f82fe31b60c9881a98d7129c05184ef08e131a6020892a98cf15442e1858498cb0b2434b4c638ce2318615885a698bf31441588af098bb0b245244c5b8b46169c122864498b308ec3214c57874215aa62ac43d0a7d314e1cd83c907b1314625d85c90d31313e25d8b38989b16fc1d083ec9897053433e4c17800a305a624c4a309521a442e48910981700146054c1f930e307a623c5f50da5307e6118c1e988b00f409780d29887))) (q (q (ReplayFast.packedGroup 6 0x17542e488b3175e247239fc73f0afe245c48686cf00c21bbc48f479591a616b42448aca8e7f15fc48b891b0b5a0a6c2fa890d09122454286851109fa224460b861911a628cc39f891107421e543fc8acb8ade23940b188ef05aa22ca3cac2bb09121dfc3ca88b305aa23bc43780a902da0a523cac71d15951cfe15d85ad091217542e488b3123a058c2a3856710de1fe405182c90efe0a54477457f859e21bc284829b0d1e1cfc36782c90afd1cfe48a86730d561aa42458423182d15fe459891b11de059c284868f057616b414d85f50912245417c857f0e7e188430c8349182e224422c80a109160a541cd8bf70ef51cfe17c891b11de059c284868f057616b414d85f5121a1224469834b04a61cfc3ca8543123e189c2f485e518922bbc2458093016a19ec14a890f0ef605445b38b04989316b4244839b07d615bc4888a318ff21d94621479585361b1417c85f5121a122448a811d021228c457784590736305c2b785e30ff2247c3ca83790dde0d3c37089248e7f1424211841f15de04242a1457f8432065a14dc9150e7e15fc48b84bf0a121b2c33986ab0d52255c2458695182e0a6c1de8b2b053115fe2bf891b121a2cf45078c4918eb0b244774c498b5a1cfc59b891d0b92172c48888b3074221bc6248b798152289a59bcb37059e22ca59bc5ad123e151c15d886f04ba059c17c848901522ccc3bd89cf13be1e3c2b3860511a60d24448812706f21bbc1a78c7512492c0641087749597356c437473f922a1b3436986ab0d52143460b457f8afe245c39f88b30ba22cf22bfc915160e12fc28486cb0ce6365c245857f0d211cfe48f886f121a1cfc59d89108e7f362417c8915160e1cfc44885110d961bbc030473f895201042e082c304ba028c0938d5b166e1cec39f8153139a275c5b3858903960e6c0cf8acb11de0b2413e8b00968728b4376892489132d0c6cc89170d02248c342891b1aea122467f892116f2243419d8d5496f32d0c6cc89170d02248c342891b1aea24846c88d890536283a5a1c8ef0d061a243438923122e246c6ca8b430ce215c42a98d710d952d0e477868712361a0c4918489168622cc6ba8b7902a6057c469861d1ac52de64778687123624846ca8689122e1a0c491891f1b3a234c30e8d9b16f20cfc2848d831219367649088ef0d0e246c6ca85cf12221a2448b868312462d0c459886f0582247c6ba80930cb2095c621875d139a0a2c17c8d9c9b2b23bc343891b0d12245c2448d751b2a243c1e080270b0d3656343891b0d12245c3418923124212d46ca4da18d52305a6ccc4891aea02e44874a4189662722244c9210912248c3408683122e23bc48f86f50de6243448c82d3105312fc34a4489923e122448b86890d0a23bc48d828102fe20a46c482a112320b4c37c890c9053122448b868911de000c6ba83470179122648f8d991aea29044778687123615546ce882916f211fc24486c70b12052c33e4b798d9619cc6cb857f16f120a66cc88ef0d0e246c2e7891100062d0c4598d7501261b242bd8d7d0c3a1164469848b02be12fc43780bb123220a41a0890c9b3b366c2be86151b2e35c43674a41923e0a045208d9b1b42367448d855502fe365c50b8d7c9b43366c60c86191ae136766ce890d1b3f0b4c51d4d9d968622cc46981631aea21bc05b8891024e293c5a188b31aea024c25184c1166e2442520c91f1aea21bc1408b431166024c14f834506760a6c469890d0d2a11ec25f84870982246452089111052058c48d4d9b8d9a1b4c3548d709b33248448f8d751b32243459e8d829b33000c3488693096a0b4c0604b43968624826cbc9150d561aa46be8b0f182d2d0e5a185d112361a1c34288ef122e0b5451d4d958aa635c46ba85550cee122c6c9c029073135c648a85011ae1363e353867c9aeb35d448b86811246248434488ef0d0a246c695890d1b1e364648c86f9123d34ae169895f067634aa6c7c86f1aea245c490868911de1a1448d86811246363c4598d89068e224419d890d0146049c6c885cf123e24442548b3702a635426c8c68911de27ac4904d8f85aa36362e886929b171e3c1bc4d89922a362435586a91afa305c28686d29b131b3c36684fd1af9361e28486ce9aeb115c6ba4d81830e05dc4874d75924235fc4908d7512361a1c4778d810982293a6c2c2c304ba310a6c0c9211aea246c34388ef096a123421083c7005635426bac9211aea23bc34189231b02116428087769b03115c48a8d810776305c6ba88ef0d06248c3548d7d124228c448f86cb0906360c3f6890c9b071be448c4d819242115c6bfc4b5091d35f648a86150c36305a6bac9211aea35426bdc5510b4d35e616382a49aef19ec2464d75832605fc4874d738d5219f26b8c513182d34ae154814b0326243a669c4b3091d32d6189830111dd1d0e1808742993304c415f8b8a983b334c17d890897d324341868d2f0616224c5b5cd2b11a91c8e25a8a1483f31a141d085bf163e29dc2b74017847a07e2007c0a5001e034c39d89cd13ae0a4400b8b24801f003c0088722965b20942f6c28717d107e60a781f882b317b40ac8a9f11991e4e25480a3024e0afc1888792953f0b3c507479397ca158e4e689d7159505662f681591362173c4b985631612356c49e8c1d008212a405182c1019d158e4df85ed0f261df42b18cb50d12) (ReplayFast.packedGroup 6 0x36e44fd8bad070d389e1b48e130cea34aa6dcc3691c4e01d41318db89c4f0da45db8e2589321a52711c36f156d3576360883b0f9e1fcc6ae4e21863a05b41494e1989fe13726e0c6f3110d21e615d88791106386417c8a0f10fa1be46e088709c3f02e44114e1d86de0e0270cc2bb1c3238744434a218d0a288270ec6a7123a22044418d8d10fe21e4507887d0df221c470e8e1f1b8336646e04e1f86760d0419f832910da219c435829b0d0e05b41398df10ff21dfc1498a3b1b9d38762fa86050d9a386e19f886a9c330aec44186f3141e21f270bc177030e0e5a70ac48f091a10841e34ded9bda2422137c1d5010a09ba709c1af06e20ae2708c92b057e23da707c1d5003e0762706c5eb0cf92c461428b109bf723fc15f89329bd737ac6fd4df79bee23f2705c2b903b2012c5e04e0992060afc49b4dfd85060d8415c81af175a37f2703c901057e24d2536c28114d92e760598b9c9c0b101c28e4b9d830e2e72701c4df0d9d3806498825911bd37fe19c8cee9bfb0c9c4fd837e9bf70ae414288249bf31a0c33f89009bef0afc4984df586c20e0254dca9b18d537ce33f86011be3151c2d7856697770be41a08bbb0525301e3458c069bdf24e415f89048e571cac4854ded857e24f26f5c1ab104937a640982bf1035379e2ea82bb16c5379621d84390dbd378e276846c9bc304c416180d283cb1ef40f28716945712c45154ddf8a521ac43714ddd9bb622d415f88689bb70af416088709bb30a141ca4d63895216fc6b14dd79352269c37389a29bab1bb449c4dd38dee374637c89be810b075404281d685eb03ac17a4dcf815e028443d4dcd863e0c4449e4c138aa2062c0bc83950b4d27564d98975133a275448548378d06273441b828d0cce1b0244ec89d1825372e22b84b10a1235aa6e4c9870c2a186c60540d3808212ac0694dc78d5a1adc6064243847e090c0a8474188561d026e2c17f14d5370e00280ba97331a245cc4dc186d20e026dfc4731b7b19a42b248958a9222526ddc6350b2936e609e838697db122c246839b01262fb42b54db7973e1e641d54db58c7e0dac3704db38ad6159c20883aa9b6314246d7c48d0916024c1cd8a79052936b608b86ce8eaf1d5c38b4dab8a5612826d4c28d0cd615aa6d3c29b124136960b3856e9b470da46d0c3830f720e02459c4cf09a622cc36f4d9d8cca1b023bbc4570eed366e08e83869b3309ac13182d715420e0c60486e30dca1abc48e8642946b142c51a81370916150c05a841b078d365e16986949b2b054c2c34d91816e28d2642c565190a0f626c4c5d10d2d360e4eb846c9b03170c34b4d7d857e02840938b7716650296599828d014a09d26bac60102ce2e243ae89cd14de33fe5f7828c959f18040b38ace98930b3451d491f82662f04624429b8536248c48f8cff09721bcc48c4d71859e24726b1c3a116f1353e1b48d2b89321b8a684c2af156d33fe34a829b12460b3448686f5123d336e3168d08995716f40b381c4992f353c1f04c8394e63612603c5af180d1d0e65a82c90e8531d61668369189320f41c04a8983022a2261cc5510802185460ccc67141b28342c14bf78e361c863908056975f115c391848d091614bc01483ff078d2d6e1ec85930ff61eb25a1c5f719b52cde26f8b0588ae122a53fc7b7012629fa577c5570cf90a6e14d891e959702a464b4a2781421cf23e2c1670f89283601583c4923b172c349491b8baa2d42488c6ab0a021b3a487c4c116dd122660c88d285371224486829b1b0523be255804101a122ce1b58642891321bc48782bb1476245c24485f5123a22cc16088ef06762d746778a0d16b5122648782bb0d2a12ec4888a3b122e3284244891b0ba222cc16088ef06762b2c6aa448985761a54251891d074232842d6829b1232122445982c1008223bc19d8b5d02a615bc3fb87b507c2110448f490f921e22cc16b8a3b123a245a506c9150da61b3428285191b41247665085d11236175448883a10b9624742a385ad053624642448a0d144e23bc5778341067e224446984ef02da320c58f4aef941a32842e8891b0baa24441d085cb123a151c14d8919123e16b4244891514e222442778b1f0fa2277c2b285f5168529c616b8a3394662f045388380946704cc1358388944f0cec6c08b5c941b024c0548cf911dd243e3f684bb096a244448b8a0d0152243c4774a0d8fda128c65085ad05362464506889106822bbc48d83a1144e23bc5ae8a3315be0184376891e95df2bbc36786d30d5635f2577c9150a0a14646be8c170d521b32565c34116ba34ac0bf8cfe941b1fb4251829b123204a439e84ef0e321f9c48f84410a6a1bb4291892500c22832519c15319420a6c48c891509be141428c8c170d521b342fa857d03f2246a487c04105a60cec65085ad0912024c69582a30552246c33a828102a60e84366890f0bea06342b788d30ff2247c3b28c388537283c166829a8f2b095c621473f897e1fb214dcb3d0536283a2bfc76118850a6e14d868f0afe35f42e185cf079a2b5a2bfc2bb053617d44868489123615fc48b873f05f21e541a2834911de247c44880af159622cc0b3829513c228ca565c5cb166e2472519c5ad09122c842b38cab12211e5639f82f90afe245c48d829b0bea234c3ca87f90efe31d415d816d15da21ba3cac8d30b5a12243ca83a11222)) (q (ReplayFast.packedGroup 6 0x17c00386b5086d280e0018ab306621ab428b86d11357188430c80069067187c003424380062acc14382431cda001c2ad86b50cf920c64188833135616dc4d648338b6616f44da4831918a23242d788c685cf1ba46eb424383de000c5598331050e20c4173817d0aaa090c41983bb000e185c5018222906715540be848b0b12145430b800685cf20c40f7800315660cc470a82e7091614540838833000d0b9e0f78331050e000c1e38423084210945b68221029a29d408a82e70cf920c60f7800315660cc42f689510d5a20c428a8065012602dc245839b08460eec5b6822102a605d4125883d162e37e4466888712e624244d889bf1cea37b46c286870eba27345378bec9bf337e473888b1117623144648ddd062616ec73789e1051539c67388e759cea16f42e0896a9ceb26b42df896e9ce339cc1618e709ce71bd44414e718dea24144b783130082323c1454e6f8c0215ba58bc93910e224ac478893d126a22d46ee86830b7e180458b8c429cdb0ebc28a848a9cd700ac1c94e6985aa2472733c6a71ccb1b3421386ce9cc71b3c365861d069539861a4861d0d561b42559c33101ce1adc47a8ab29cbf02a42384d31814e34c272ec097186d21ce1b2887286c70d8c1764e5b8a2201843674e5981261dda0fac1f51065395e1398d349cab07843834dc78c1e0e846ae4be793ae2b025d0c31d0c1e05b44fa48338d6a20ca4fac69f0d062e844fa86c0965b07ac10d4b0d8d6e039c1784aff8bd22f9a35cc38915fe0e0a052c3130d0602920b2cce9080a100c35c415782ca055c383474186620a0c3a089b11ac624241648c5d057206340a388248e83374c4d38741032205f4412474186622f6c141898b1caa2cb43388dc70e82143c30f8b6d161a08d4175865702292cb6198898b05e22cb407383bf0009395672a86711b8e187c2c44e5586622f6c141898b086e0bc4596805f01ce0014287861f089610b2722c27d05451d7e3af8d8a9c7b1de45904e33824e0bfc1bc4ba5850e15640ba8ba492c716fc4b1494581ce25126bac1170a021b2a290c0750a4133762de8d74992f129464b48b38d6222ca567c683159d1f1634387c494570afc66e462b88ae28aa312c625080218aa653c31b194d18ce21a86329c43379403b4d5d8d023572705ccf31c652eee3448bba9aeb1a0c6ba4ac18d122b0264bc5bb192d36fe3428dbe9167101c4594c83857e320a48fc33d123d003e344800e89931a942644db78596382a6c9c6771b2535f61658dfc94670b2c5194acf8b6e2b3a565c2c11595357e1c58db69a5b0c446be4c75867a31d2596c33116592bde4c08d2c909b226c4264951850e2542574cae915ed34d63418e209827171c6094d0f8cfe357a67ec2c319f933763448cdc987f09e461f4be984ce38f2510c5b114411d0e3a18be8998315446604a05867a281260ec30118392afe0198abe99d733ac4734c5398a6232a686c0b71a6933ae30c8d0e984318546864c1799d6239a4adc55712b5237646e8c20922b245460b4c0b930e302a6e3c6b51b8d348e1988cf1023125364c780051c891eae02f894c8373114422980010f55053e0a781b88f571eac3e183cb1a45394e2db825d038939463b0828c9c9f20843f74e4d830e0a926c1cd830f5d392e1da848e9c93186436647f58fea1b02723c4fb0a0e001a722c98f000e2012290c643079a11342a0853b026a148232cc457133108362a385b10acd007e02d802b003e0834104821105e2023c216810301d50a5624f849907e10a2e1458659052924861838e4506c22482722c2f9063a0dfc13288e89c872ba440e4e418c3a08925fcc26b17f138fe05a881c88e70e842394e3b86c238ea71ec18317f138ee14182b89c172ee40d885cd1c16298a574c5d315d1382e33c81b10b9a382a71cc5d30b0538de2e98ad29af7171c6bd4c538582241a60cc6150d992ebe1e984b508ae2ebc629848a975f12d45d741d78aa2168c62d84010bc63062026c085009a075a6c9c48b1b26123271ac3410a321b4a718c8bb058223da716c68702da18146f84a71868229c25cdc33f173538a605189ca9c4b29dc5904e1183c61ce26fbc02b105d21e61d086850ad5030e15d8bad0576030c70889bf123a1a5443c8df71bdd38460618d6d1c5224e4704c6f7134527a64f485929c0f228c0598806818738a406182bb0d2a12e43174e058d660dbc370462f8de61bd449945e18c5e078c2f04dfb87120e041b589fa81870aec5d682bb1b1a030c4d8891d0d2a21e47038df7897212d471280c4818738a40618e2c8fcf1f9c29a4c978742110464b8b1e818b1a9c37186df048e0312061c6a70576247434a88791b1a379c061827d1c2612e425a8e250dbe03163218401080e178c36586cd068e1472061c6a705761a5425186930b5a38447048547097212d46fd8a971bee11041d08e3107c2030c0628e050bea28843fc87f70efe27cc4e58473163e19b426f86cf0df238ce17c88f111260a4c0b6834911a938161d084410d4e1b2c36684df163e1f443e789df0fce159429a86050a461be437186df11aa0dc4321834908023812718c3a10f5e275c53785650bea1b2c26f8b1f01521be44784e2f8042074a716ce2905761a5449e84b91c571be44d34e2985762eb2713c60502da2dc46f84db982b2266a5d6c3690d2a389c5db8439141e) (q (ReplayFast.packedGroup 6 0x3acc1e186ef13690f0e1e186f10ef22c145268a911b971bbc4d64c398582198432882910ec23612548c68b15221bbc75c4a919ac61ece37789968ef312e425a84bb132225a46b1899f0aa2170c2c38a951346054c30e8c83061e23821e1c6f10582197c330865107360f0c25184b9096a12ec4c8896901522c946b187d5133e1dfc2a885c318560a441878153152223821e1c39b0de20b0436a865d0cc219443bc80a90786268c3d98c5f133e059c2de8a7a8f67117432f89690082358c25485c1133e2c942a885c318721f4462d87b307920f721e1c0a908ba0b043458c27149a0f0c20d84230a861b4c08e82f91d4a1df43778b09166a3ae23bcc39b0de20b04144865d0ca23aac59e8c27149a16b4084899712ce264c12e804102ce2e243bc856a821318ac6e5802908462a2c14c80bb02121b4a75dc62b00520f3c1d7881d15ae302c14285591ae53ace37789bc9d5f0be417d830f1b4e23a43568ce094131bc4160865f0cc2137c75784a319aa28244d285090a22266475988a89413128c26f86f105821a2c32f86610ca212e44d084b5097626444b480a91cbe2e646b187d5061e267c3bf88e10aa22822759c0a906222e6266accd513853abe7568eaf1cf5298e0cf8a629d5f137c160868b0a12144437789bd1d721a4475785c31d653ae63488eb7936a3ad62e4896e9d6726b4758cd63132d3abe4ca88a5015212a41888ba89ca319843288e5103993ab63788eab8dde268a504c5c30522187450447cd89be198432887cd1322145c4508c7301420c445c647cd8cbe194405484a90f9a397a74ac9b70cb226644b883cf1d2a285463884d9099e19f4245848d1d5300a46b34ea58cc21944146828f02ce3a92753cc17137d3a96049877704453a8e4db897115e226ba750c3b5092535264db8659133225c42598e951a91284650882909d3b2664454851713853a6e4cd88ab0a2a140c6064e998a2e1404289889c9b6719743288db29d2f10e421b881d0306254a74ac5590cee0f3c2598a1518e2133c6c94d95964a0a441cd8d949d270be4189831105f6270c4548e6d1b4d37961d08b2495130b3c34b498f86521b3239bc2c7151118c63188736931700ac1e3498785ae363221cc439130d1d5e3ab81a89307067c748497d82fe064c1cb492f823a0e0a21cc98b125e10e44c186ed1ab225f221cc98b087224ba4c5c9831d26263c6f286a70dea262a749c6ef13053a3e0948b909d1b057c1454e89816e37fa671c11d019910ee19d8ce28873263c21c843b1d11292624b867c85ab060416a8a489d130da43724dbf84a6057c1014cc785a60a8258bc1670f8a27845684acd82ce2b143e24ab385a229b2555c6ad155525460bc81750c4d1eae28886ce8c83288447b451b897e1a4210bc2d514d9030606082168447264c054887e842f0cc40f78897042e1004743864107d20d8411143e99d1a3a52111c1ef06622c5c41e821b02f6051c10b8be30486000c12489fb198d085e10b83311d0e07bc74c800315660cc41b08950842f085c0018ab3066225441b08938842f0cc40f782171d0e225c74942178dea3a1a0d6c9d714de36fa060c1ef01820a1c2ac81b502a2085c74b40c1850e07bc2ac81b502a205ec1988897018206b4743824300062acc58b822304420fa408e87ab159a176c28d85a4959b2b344988bf38dea265a566c1ad03de0a1c2ac81b502a2054c7518ea1159a3a6c7444acd926a21fc4b5831315951eae19881ef050e15640da815102f606b458b8221112e030453183cf0b56146e5668e8b048e2fca1f4c1ef162e0cc411081b50ab23a1c35d824300062acc74e8be30a36001c35a85e3086e16942d58e8f07d21eaa747c33100062acc0f78b17044606b47438e9d17c6001c11085e30b4a176c7478ea383de0a1c2ac81b502a205ec74d89049d1f06b41988003156607bc58b822304423a745f180070bc616942ed82431d0e03047508ea3135a3a3c4cb4ea383de0cc444b80c11d1a3a1a750c8b51d3f1bd44644e9d8662000c0f782870ab206d40a8817b162e090c66340c184862c5c0f7800315660cc441e821b02f63a741b0895101822f8c08c451b97c6146a74ec33103de0a1c4398e870d7604dc173c2e713821aec3798dd69d3707bc19888971d223a3274bc33103de2c5c7438221107a225c7468e969d33225c7464e9783de225c74ac9391d271bac4e04e8f8b4a17247444e8d8dea1b9c49f4e878662000c55981ef162e3a1c4d589c31d1e086c0a38e8d1d230b3471d4e8d80062acc74389ab1d193a3e0018ab31d0e26ac41e8e8d927a26fc19881ef1d193a1e19881ef162e088441e8e87137e24f4746c8970dde271a1abc68b0a8e0af40e68d1d007a1f041ab4a638b92298a745c6b50d66191211dc23b0c893a264418d6312dd3a1e19886ad0d993a160548884974b1be44d241ad835a2e9273ec221043617d40a98566848739f41214e839276280e37a89bc8487090c19885ed0d6627145018e769d031b9c4de4bd591922f544824e7d848639f273fc9af137a18044e14e7d866239b41b78e789cf71bbc4df4e79938a39de4de8e718dce270a736c6ad145d088e0be8833044537e6482825d11612c3e0be861f161d37b6461825d13452fb64ba88cf1bc22222121c457096a090a5b6ce750b762312419c61710652c5e0018ab300ca) (ReplayFast.packedGroup 6 0x169c2ab855918160ecc40e41098d76304c34589b70daa0a244cc86591b2a0f4c58584b10a12122c767881d050a156433e86a90d56302c1dd81089da700845dc81d29da30cd47364b0b98262c2a767c48b005212325dcc43917712ac604980a1156222a2766c5011ad3144c6054c47891612345458d6896fb17d45be4c138d16304c62384b913421bb44da4c13988e12e46b88ecc95d327cc6f2404d8aa2304c574804c9d9b0f0c46186ed1191311e1e1868b188e1c544634e9589523a52763c4a7095225a2623c3c3188e3b32762c2cd0d313af6330865101523b1c5b6c65f0ca212a472f48438cbe197432888c11176233446284a916da210c74acde507422df2623c3c31d8a0ac475e865f0cc22aec6ac88c11176377445a80a909523a5462384df0a222e64188888a9d2b0f0c55d8ec51ab23a52623c8bb0952197c32e86610ca229344628b6d1bca0e843ea87d10efe277c615856505f2311a762cd711d893af675e868b136a0f0c75e8ecd95762322644cc890efa0a3a75ec68b07863af41e18abb1d9a1cfc37788b49d9b2aec762c3c30dda230a75ec8c71d770b3c51d4e95916a1bac4664ccb8b96170c4624af58b96172445d4abb8b962a2253fc48d091600a41d78d67103a302c2ac84d90cf90f0e53f89bd0dce0a2455d8a7f15862bd422e82c10d161b5433086511b2a332c25889a507863a740508a1194221cf21e1c6d50d162bd453f8d95199612c44d28441094606ec55d83d30bb601044e189af0b7a0a24561845d0cb226dc1e1893b0582197433086511d2a15ac75c8567073623a42fa8491067e1b4404986710d520a4462d877d07921ed460a4e958cc219443fc87f70efe1ed414883e101260e6c5cb4ccb8daa1a2c57a8a7f1b2a270c55d89af0b7a0a24561845d0cb20b04330865114f63a7428480a1134a0a442558cca94f719743308651091629ec2464d959386117432c89b712e212cc74a85091d76122a53fcaf5078629fc5754d57896a115c32e86610ca21ddc2458a7b81260e6c53d4a7f8dce2bd41e18a7f15d7312449c4a7f87862bd455d8a7f05121a2c6318aeb07a6312449e893308ae12d4664c5090212122a53fcaf5189229fa5d7c2cd143129fe36a81bb07862bd43458c6315d61104255853107a62aec5b682c10cc2194449a893d02ce29fc28b8893014204a46644a7f8cc219445d78a7f0eed2bae4878aea98c7312449b4aeb989224aa55dcc63137a1b9c5758da718c62bd422e82c10d161b54330865113862aec2848e9d134a0284182828f0efa2c2439e897109663a5255dcaeb1b4e318c34589b7078624ec57a855d058226f455d89a51d7e12c402085c1160a0eec6ab857b1a921b2a6abcd571379352635486ab18152aee2988aeb1b4e1a2c63189b70aa22bd422e8659078624ec1608d490b5a17144b88041157623a40af83031b292aee19f861d19c232f43558c0b07762c3c2488abb1b03009c40e4d4995d6369c3458c63136e0f0c49d8af508ba0b0436a8d49008217046abcd811aae23a40af8d9584ae39426abc33f0c3a338465e8a950d56355a6c0c2f906060c1465e88e9115218747308a951aaf0eec6054aeb8d16318c4db855115ea117432c82830cfa1ab435a86b71386302c575850716172e444d24aeb87761544160866109162c2c24884a3096225c404989a50082355c45480b5103a2c3c474815f14262baa6abc6610ca20c7c0948b8698c70f0c3458c63126e2bd425a8a4c9927067c3bd8b670391318e6248af58d163af47628af518c60b343768d5698c72bd475e8c9318c635644c84a5582ce0b0433086510efe1d94148828d1712028417c824b113e0e241c0813306ce2952649cebd05821b5432f86610ca202a46ca85510b863b342538d81079e316c2d185e318ce160c0a9839b19260a426c0cd951d7a170c57a86d51b013b3675e8af51b2a3b3436a85c31b03075c166849b1b013b362ae83d3167628226cacebd18c6309c6ca4ecb8cba198432881670b7a18044f182909b2b2bd475e8d951ac635644b44d9595ea3af46ac899e98c71bb47624c5f9d9226c257acec51d7a0f0c160868b0daa197c32e86610ca224dc49880a915ea24d40b38d630b7a0a44495877d0ef6172425d83cf056227cc4ef869918c624cc6a28c6b1d72159c253893d112623542fa8e5f0692137c3684af58b862bd459e8932928b116c4a24af58b86154449880a90582197c3308651094e317c49581d700820f2457a87b70f5e1dfc4eb8d949d8b0f0c49c868b1d8a3af2764c1670582197c33086510152358c148897312d21df44f98d449d8f282c1484ec5936a309c1668a291d6326b4758896e9d7319743288eb89d7b26f44cc8ebd0dda2692761c5bd0acd3af674089c3078624ec75e8ec191d20cfc7524ebd81520b04330865102be0a4475e825713793af60af8e8113861a2c160877b16ce277c75e8ebf188626f275fc9af136e25c475183cf096e17140da8ad7103a37241dc8a949d7b197432889bd1d7318142de8c789d4b307c28684fd18161aa47244b918dda26f241ec43910792a4661580a90efa2c2465943c38dd60f0a2d4c4a3096e25c402080ce87df049c5c842b18b9212e41f782b10d310fbe21c84b9079e2b5c2e485a90b4e17ac2ac8399000a0ece1d9844907dd28264b48c5f133d0f0e73d8a090d16))))) (q (q (q (ReplayFast.packedGroup 6 0x2b342fa86031dc20de40b38d1d12f6216c22e865d0ca239440e281a10346355c2b5803d09be145c6af88a1012a046a771cee3188e14244618167133d3b8e32e86511dce36144618ee311893b9e32e865112d23b8c4b547cd97da1a4415d8b39149a0f3422b84a10a560ab446189691b1e01042b987cd1609162e5f6805b05761984328828f051a024c050858a9dcb197432889a3135a2f54771ca8113a13b6e4d1850913a215ec582458b82a6162c5de8edd1059162e2c5868f1db53b8636589d10a2e31ca76fc1671b093b763538349145d2ef65de8bcd115d3b6e3538ed50a2e3a6430a8edb0aa6250c2c482850782202276dc67708fa162276ac493146f15ec365458b8d2228dc76a84831d3218542c54ed58d4e1b2c24883c10aee359c6c748ef961223ba731c007072d2fb602d82bb021219843288bed11da3b544d482cf119e057c5008e630ef6271c5b389df059a24fc1298edb0b5a2cf276dc65d1a1e07344d98041167625d2731c1091daa26a45f688ed00b60aec330865102be28043bd8b6713be3b744ce8edb13663b7c7314edb82123b6a76fc0a902122cec4ba8c3913813b7608b865d0ca2274425f85f50d2216b463c89b3167625d43ca89c09db73ae44e04ed582123b64731c2cd127d2fb616782cd021224fc5f681171cc6271a743c5f102a12fb60848bed07d2271a731c6f5138137f622b8a40887310e46fe40c18872030235cc4390d7136de21c8db6935710e44d54833887220ca6fdc4391bf5391e21c8e469b8710e474342438872090a573c43915cd29c621c8a709b3310e46e14d7d887235f2519c4391465247e21c891e9a7710e46cc4c75887231d24fdc43913f532be21c8cae995b10e469d4c67887232b2002c4390009308e21c8c22800f10e40034bc188722f0253ac43914e92ece21c8bb2954310e45504b0788722c1a4fcc43913f110de21c8436955b10e45564077887201da32bc4390cad2fb6084893f119e26344b0886500b60aec32e86610ca23b544dd8c6706660d246d388ad0142049c147877d0ef62c243a589f316ce277c5f685ad1db226a473189b302ce2b342b585f508221b2c4e884df0a1a13f44ce80f9129a0ea406d80df0bba1f0c00089c10342394a731c1090512187459d8e6313a225d426f8b6d13393b660848b3e97db2cf45a88bed13513b5602d82bb0212319c1a488ad0142049c76a8691149a17244e089b312ea059c61c4ed58ca21984050828f0efa27cc084865f09462e1c0208975121e130c4ce8c6b1351319e32e86610ca21b3452d85f5136627040b385bd13c7278c146405b859e016a5ecc2890d4e1acc5e9cda705f634bc49e4afb8a0a18644a6495391da1d0e18e89c6842b019410d8be3004e046202dcafb059a085402d8741953a24f418e88d4842b369c3a182fb1279016e21c8afb059a3a940848b9305f20a0c359836f112e0304178843701ce33a402d8ed5042a041c2108427083a007c5e98952842b10e417c8afb059a3a94060810905062e4c1b786b305e2039c76a8ce9086e016c1b68bd9112e0aec32f86610ca21b8476c8215116a24f449880a90e82319c148877d13e6351476d893298cf054c0b3893518ce190a3a0c61f126a3b2c49c421588723b6402d82f90626233410a87411db7195c2258119005210b23a0c313133623345ec874118be309c3214741989e1d0276cc0b50eed08564df825d04293b0630f8ec08e830c4c466899b0e8225ca76bc0b5077a124a760c191077e162a10ac65d0cc219442fa861f084626c40b385bd0ace1fe43bf876505222e24049803504293a966e688ab0626224a5c9cb93138d2f2621c8bc91d812bee35d82f902120b342f4830f06220bec57d8da7155e304e3678e650d9a1eac27e889d0c3222322f4c2f9127e1a9c73386cf0d9a304c61886190bd2235444b83031b4d304e269850506de2ca644983051b4d2bee35d82f902120c3c17d8da7155e2bec47686cf1cca1b341b7889709a617a446e4afb8872042435d82fb1b4e2abc18882f905760db476b836f115a26a403b805f1826267425386cf01520424456865f0cc2194426f8ea50a0a397c4a687d515f61dfc5944c13915a145c6094ed785f6369c14186bb155e0be42f686bb05f20c3c18882fb1b4e2abc1778c1317923a9476a8ba70dc223b276ac43917b63b060028ce89d4b399c28c88ac98271aec55786ce96170c0c149494581520afc54641099826042473b465986260c1c49d8e3b1b4d0f0e21c833d14650426609868b136e0f0c46581b10cbe1984328810901522c2c1d989710952251402689af1bca1f543bf8659127638ec6d38ea5052605b47604ea585f20c0c6cacea511d1196632f810918260f0c465868b136e2c2c1d98971095206c44a2804d135e37943ea877f0152198432882bf18562e1432c8da6809b171c02649458212304c1e188cb0d1626dc58583b312e212a4054865f0cb6198415d82cb127625146d38a2b06aa0bec3ba877d17521e044f984df05be2c946f280d5073626bc2e38a951b92149c22d86ab09b9251660983c311960b2c49d82bb02121a2c4db8b0b076625c4254865f0cc20a0c356865918561df44f98b251bca0e6c4d785c70aa22a5433e845b1b91196635682f9061e0c4447488a90a221b4430c86211816149c4a243b38362173425b83cf15ae) (ReplayFast.packedGroup 6 0x23be764899e82171aec16685ad0cba19444d68e091a1e14ac47387c707ce14ec2a088ef0d5e0abc37286430f721484120813b021a042c73e48ef8a562adc36f852117651f9e15d866116721bd44cb8a9112dd1f1e29584a10b1719cc68440dd8d22088c2d68bed00b60aec2c580dd0f8e1984615877b13be1df44f9874b01520a2432f865d0ca226d44df89ad17aa2b34353856b0bea0e9c54384df1cbe129c4d1852b156e144436f834f06de0dc44538da70c86049c52b80f91a96177412d824f01be2bda3e3c0d1132d037634882230b1616b40688bed00b60aec12e87c71ca2059c06e89b113261a9c2538d09133d1f1e34885d907a609742d680d117da016c15d865d0cc21944017803d006e1f1c0548c2b0ef6273c4ef878f0fce129c0638379069e23bc4d889b902b2269c0b38eb90ad62b34455852b156e377c475839b0bea19cc35784a1181a0f9c032850f085923be4e7878f04ba0de41a7877b13be2d9c3be874b0cc219443538ab711de26844cf897b09be2b347168cab0bea180c470822f0d9a0d2408d88a08fcf198402d82bb18561df458480a917da197c5cc84df0fce38ac477c6610ca22a1c2fa86f913422b344cf47e799c630023e3c037007a00bc3308651133625dc4c989950d4e059c566828d0bea18143be877b0d961b3446f874b16ce277c26f8349066632ac6d9889f1b4e068c3ce80a11a961c5a2c5c0d117da016c15d865f0cc2194459c858b132e25bc05484a9173201045c384df1932047460089a28b171a442d680d117da016c15d825d0b160104728815f0f3612a4255899b13221a9c684479b808203445f6805b0576197c330865107de1cbc05486f917322e1c26f811d1802269c3b9ca8511c11cbe4cd88df113e1a9c2c7c34914b50fbe330865107dd162e59c86910b5a03445f6805b0cc2259c4b689730d4e162c64c8d0912d1162e330805b057603444b38c2b139e1e3c3bd87db0efa27cc5f686a7015209742ae865f0ca200f401b858b17322c9438584df075a1b2c3cd85f50c3a1f1c46c86f902be11145e2858f0c9d162e25380c712d2345c1bc42238b5a03445f6805b057616342e185c91d621bd402cceb102120164393877280b3097402c80411ca2059c06e84a91325016632f865d0cc219444b3896b12e602a461581670d4e1df43bd8e510e9627cc4ef803d006e15ac2b38eb9074e17d446c80590d961b3426f83491cbe226406380fa81bb197c330865102ce2ef44d8822313261a9c5c38b99024e137c45183490d9d034616784b501ba1f9c06e87cd01ba034402d82bb11de162c16685f78cc2194449a89370c022b322c5c69101a223bc2ec83d301ba115c2d6845d17da016c15d865d0cc219441668c63125a249c49a893d159a059c353858b0bea180c2fb86051b62355c366877d0ef6235409184df0a2e0ccc3a589df1126369c2b580a1025203ec07c801501be1cbc6d948ef81ba115c5f68b39079a128429588ef059a18ba477c457094214b416682ad127a363c2a985551b26203e2898c308faf0b3449540d181ba03443e6c2cd1271034606e80d10fce037434886f30fae16b402d82bb101e01043e647d78b861f5a407c6910b92170c06e82bb125625ac4b48ecb08ae028451a88988fcf0b3445a47d7859a24d23d8c441095630443d881290fcd1f3632e86610ca2059c1468e510ef6193463d47318cc219444b58167051a04be4f0873081a3115c34885c90b862fb402d82bb0cc2194406888cd11761a9c62385170a12222c46180a1025212ac64440d188ae1a442e485c30b1a16b45f6805b057604bc0b3896b01a21f32097c6910b92170c2c685ad01ba2fb402d82bb0cc21944146877b13be1cc4068812e8f9b26c44cf86a70a12311a398c65d0ca225cc495896b1d72159c46c84ad8bea0cfc516412f8cba19441668123126a24f42b386a70bea2742091c2cd1265034625586610ca20104068812f024604a4256828d1ca21df412887b5157e3052068c041095619843288b87014212b414680d10ef912b60b38bbd105a3b744d840dd896a0b3c06e86f705121cc434885ad095a2fb402d82bb0cba198432889ad17aa268c146877b13be15ac1cd84571aae3424247850b0a0e13ec3578d988e6312b406e8bed167229341e68457094214ac70444ad8dea037616784b501b908060028ce881bb2fb425689bf0d4e1a442d680dd1db62fb435382890b16278477240dd8d2212b44df81310f9a1f5c2ec84570d2216b44df845d00b60aec144865d0cc219441e9898112aa217c464858b135a2f544da877d0ef6355c566874b13be137c28985170a0215ac453839b0822028407c848f01f6366400a85dd1b661e643ce8703101e03743098d5f0402068439847d7851204c43e686910b5a2fb402d82bb0ca23ad44648bd5095601047288d2d04a6229c76e88e68f9b0aec59c88c90b1625bc477877c81a32c2406844ad895a1a3c5b944ad8df211745f6805b0576198432886910b5a1f34431895d131223344d3825d1dc226c40b3828d1ca21df43bd8041007a00dc5848b6713be25cc6d981c5121e1e643cd89b90fae06840d184ad173e1c6c04a8cde9dc32ce452683cd1ac91f3634885ad17da016c15d86610ca21a9c2c5877d0ef6273c3a58b6713be1e3c3e684571dc60f4c4878d09118637b44d0899f1c5a)) (q (ReplayFast.packedGroup 6 0x12e415f865f0cc2264446180a91732010426f85910ee5050e068800f0d2a12ec507896880b30344007869506263354084800f01a20be4189830f06220bec6d38aaf02860afc34a84a30cbe19443668e650d9e17d426f80590812397c75e87d113be1e6c3bc891d09721e864cf8a2113411e6e52d8d528ef32ef441680c10c32396c2828005104d10264c88511113d016617c810906260bec6d38aaf0d9e0c44068800f0d2601642ea89690a22226202cc00f0d26042418982fb1b4e2abc17c830f01a20c44367838f0d2a016425d80dd0bb1016600780590d250e3e4d485111159050e4148409145e269a068cdd301a2003c34985d500b6050c1c78ed91b1a0afc32f87510efa1be44f989ad0446265a3a8c6a70cc21944615828f051a264c050816d113e237c1a486cd1cce1cbe367861907df14144bc438f857e28d44b34143801e1a5476c837505f62f646d3836f1a550346068800f0d26050c1c785d88383137c0e0438f801e29120a1c1310a620afc00786930cc2173c76c8a3b0df223244cb8e0912de01044df8b8b0d4e0be41878a5b11cd03764b98a5b11b1034600786930b9628a42e4805b0df23ac4464405b801e28ea02cc37505f62f646d3828306de0ae42d086e0801f0b3c06e868f0946034402d82bb0cbe19840a1800f118223146158b510efa2ba445d400f82860b3406e868f01a2003c498893516a2358c3eb400f82860374347800f0d76016437b84bb167a23ba02cc0d1167a1d42007c00f0286037425c8059071e12ec4cf8d6312d10e3e32f80590946198402d82bb18561df458480a91732137c5f686511bc212ec4b68c5f12d62b340e0c5f5150d016634784a301a22fb402d82bb0cc219444c98995133616cc5668b510d4e17d44b386cd00820fbc2c8889f0692237a007c143059a0374068805b0576197c330800f116a23044628c2b0efa27cc11188bb098628d4461400f82860b3406e872f001e24d46b18c32801f03740a180d1001e1bd470484c31d61003e06e84b90b1a197c330872f01520aec02d80dd09462e6426f8c2b0ef6277c02c877d13e62c941cd814317da003c3bc89a6801f02a433082bb18561df458484a319fa197c32889f30e160e3c3bd89df0ede2e6426f8289026232646358cc3001e197432889ad137e26045ea88a70d4e2a1c36785f506920cd42b388e71b4e07046584059828603740688bed00b60aec37c879b098639d402c479b8cba19444cf89a702ce16f45408a868e5f0b3406e80d112621cbc25c87518dee2642397c0d10b1a265c02d82bb028603444c982cd126203745f685bd00b21be4261899082870b3406e868f028622d459e83ad91861be44644143828603741d687cd0cc2016c15d872f18561df458480a90d1e2cf45a8896f1bc2268a397c68f094603445f6805b0576265459e8b511322259c02085b907de164437b872e8b23057c1298e50875b050c16680dd0d1e128c068805b0576197c33083ad0b2224c40548b99167a13b4499459181ba0b340a186f5075b1a3c25180d117da016c15d865f0cc20eb4498893d126e02a46158b99167a2d442db877d0ef6137c49987d70f6a2d9c5438c11008218742c88d0303950eb625180d1075a12ec25c805b0df225a43cd872782be320a1d6c6f91971050e06e814311920b3445a86f919ad050e16680dd0946016c15d865f0cc2213c0548c2b0efa27cc0a18b7b1936198415d8c2b09461df44f980a90cbe2dec0e1c6f50972268a0a1c5510d1e197c251866100b60aec615877d13e62c941cd85830bea161c0a9865101521c2c3bd876f16ce2c242ae82cd028624f430e89391a06235462182071256005426183ad12661e846358c450e4e015a0a1c5510d1e197c251866100b60aec615877d13e62c941cd85830bea161c0a9865101521c2c3bd876f16ce2c242c6855d19fa1d445048ea704a6080c103801512de01046ad81c300ae08b40a18a85999e1c92504c0a9187212e4504475181521984615877d094617d432f865113e61c2c592877b0ede16342ae810907a6130c5048ea704a6081c00a83ad0ea21e62504c55d0df22822427c0d1132e034406e82cd12621bd425180d117da016c15d884f12ce01041f7872f02be094c72885c1132d213e06884c30bef2644085c6f9132d037634885ad01a22fb402d82bb0cbe197432d86610ca20b3406e8931125a249c42a88b5015230ac3ba877d0ef61e043fd874b13e6277c08589351ac6059c49585670ad617242fa83a7126e1f342fb8eb9198a24f446a86a7150e1b3426f83490666397c4498da7094e352c499852b0f8e2adc36f83c9069e2ecc31682df05ba01e42cb80df045a28fa085c66100b60aec06882cd126230ac3be89f3161202a45f68b39149a0f343eb87c7166a2db4299812281bb1a440688bed00b60aec32f86610ca2037446080a918561dd43be89cf0f0227cc3c7810b118a088c57a88bb119228d4461852b0f8e0f9c29d854109be047423a83a7109e22de37a88cc909f14ac42788b7117a196c33086a7156e1b7c1a7836f06e22ecc6d3864300f2144416e82df0bba222c1bc822901ae037c51f4a358cc21f9e615877d16122a9a111c4a91bc9042e59c8a4d11920f343e386f91185037634880d117da016c15d86610446037435d87e70dea265c37b8c2b0ef6277c08583cd0f8e) (ReplayFast.packedGroup 6 0x22a2256c00f095a26f248fc5550cf912b600780f5134a26642568971008212ac2f48109001e27143538aa7145e28b453b88a90c32247c18d88e8954f003c17c8341123e22a2256c00f133203d425689bd001e17a637989c2895b12cc084800f138a0a2433086510d4e17a455889af15860a443bd89df137a197432885bd1d72159c25688e89523145476b4a778d9e39942808c0a94ab1a9c2958457096214243158ecf0d9e2cac29e40f5801e24ec07a8a359406270a07ac00f1276232c3cd853305121a9c07a89af158628d44cc80a914ee2adc1a78a5513792a0628684fd1815295633086510522273c3c7877b16ce003c12e8b89018e295c1bc88a90a22295253bc00f137a003c465893b0f3614cc14480f51586198432886a7135e28d44cc80a905221dec4ef865f0efa27cc72f84df16123ae44748c1f069222a409380cc94ab0be41878a41983e23a251ac65d0cc2194474989d1051a17d43bd89df1413159c171c5bd137903d63cd85330d4e003c49d88cb0cc2157450482e3133230ac4e7878f01ea12a42958ab70dbe0d3c1238a3506de369c4de825d0c8638cc30a88a90a221b2a51ac58d1d7d03d6330800f14120b8c4cc8c2b139e1e3c3bd876f0efa27cc58480a90d4e25644c2865f0ca22ea426f86cf150e33f4592870b137a17d46e4861d04ba131c6ef88e9069e057c1038379002a03d44548cb1066a369a171c6a70cb61984328850913a21b3c6e4861d1bbe14a41e888e9069e03541718a0117ea369a504c2f906220c3c17d8eaf115223a46d385190a0a302c0f9889693bb001c3f1496d86260bec4918aaf050619f2497c93b15522692477c28510390ad615a867c8f37003c49d8773934a1cc637c89bc8bd3115c25983b51482123c2898501181637242a989430b120a1469c4533801e04244e240d385ae2d9202dc4b91b5501663b98974801f0424007869500b2016c0698b4b141e1d4449940d380b6003c34985cb145217245078a3b1186267c4b48d63132103464d88d631335016e02c800f0d2a034c02d82c101a2030c3a888b481a3003c08480d300b60b0451d86930d2a1cc406889c7119e27743cd405b81a2016c0698059001e1a542518a3b0bd214cc3a8c3691a9e19d435782b9093235bc3724533927a14cc49845e98212271c4ce8533815213b45d440d1801e1a5408481170bd2353c47785e90a66030c0078d8d00b6016432f8935147624c4068875091df17a429980c3001e1a4c2ea805b00b21a54251892b096a23ba299c5330bd2042408b800f1a9e1a5248fc6610ca23a3a477c96701522ea427787d706822262299c05b00b2003c34a84a30cc2377445a8a3b097624c449580a90a6517a6084811700b6034c02c800f0d2a128c49f8a3b097625d42f481bb1b1a1e6c4e089b30bea181458c86cc8bd304244ce80a90cc2233c160853380822ea42998b8a80b70164007810900b617a417c87d7109f24e4421c6f312791f5e1b48d47070202243e68675057208dc03b47cd9b4629f22f4c2f9127e271c4a9831f115a037648f8cae80b70be40698059001e1a543498109022e1b3473286cf0bea016c2f480dd05821cc43cd80c306d229f426985e3117d1e6e00781090cbe233c6c6879a8e63050c06184bb1175050e4ba85d5119d0376084805901a617a402d811705f21b342fa86cf1cca14c432f80dd02861cc43cd88b314e214723cdc9bb136626743bcca2114ee088a398c14307a6003c2ec86928287042408b86cf09be3994366800f1b1a296c30a8731116625e445f814311b91cc608488cf133a23b40a1c15f1d79037617c8109022e1b3c73280d30a620164007869300b603740a185d5125625d44598a330a39050e00786950d2604be25d85d881bb0be408b86cf1cca1b3435d86930b9e185406e892b12ea0c0c4598da7000e0a0c1b78bc881a714c402c800f0d2a128c34985ad0cbe19842e58a290b92034c097805b0e62050c16080411d621de40548b9909da317a398c109001e1a4c2e58a29025e016c3b98695022e1cc46a78ddc8e63003c34a86930b92016c08485cb145204bc3b980d30b1a128c32f87510efa1ed44f987311996088c460473182123ac460a838d0f521d3a097c0d3001e1a4c2e48a290b9601642d68109051238c457a897512de1bcc39840d3801e1a4c2e48a290b9601642d68109025e016c3b9879b02860b0417c85310cbe0104758877901523b2462f8d45126a0c1c3ea8da70e3a0d9449780d28ef3264c4cd86010ef11e6e02d812f05f2003c3498109022e1b342fa87cd05821e6a3e6c5cb0b5a197c32e865119963a54460479b85f2042408b86cf09be1b342fa800f0d26172c514812f00b61dcc2e480590d2a128c2d6865f0ca2010475887790152358c72f89350faa1c74069811d1a8d1de632e86511262264c0b3856714aa1fe23b9c8cf1366358c4ce412f801e1a4c2e48a290b9601642d68109051219843288e3115ea25d44b7896b02ce016c4b380a91d9604bc14841c3822e28ba068ca0b04450166007869501a201640e18cd48b230dd431789a28287210c464405980b2034415f800f0d2a042432f8143169612d42c88d8d0ee51646007869501a212d40848b4b0286016415f865f0b221dce3a8877d13e612e44c88223133d1646007869501a212d40848b4b0286016425186930b5a))) (q (q (ReplayFast.packedGroup 6 0x21ec3bd83a1190104263678e650d9a22b457d88ec81eb003c44488710de221f202ec2f906220c3c17d886710d621bc06086ad05061b3c73286cd0a0a1864100404591121a2c440400f8512042400780f505760afc62989c512760da40228ab70cea384c03b89f904d60e1a022c00f01ea0aec1448c530212271415f893b071a197c32d89a5008a01744cc80a9094e16a44e184ed1cfe299a2d4c00f01ea01744cc80a9008a26bc4d282bb0512314c08489c5057e24ec1c683690cbe19843288aa717360d0447488a902da2a6a1c6c2f90cb22a9c4e1405d801e269455f800f01ea0a246298109138a0afc49d85a9008a26bc1c689b706d20aec3308651154e2e6c1a088e9115205b405082930ef6277c4ad4045801e03d44d282bb051204244e282bf1276314c2e68abf06d22c4440e818b0d4e2a9c1a086e3017e14b46e48bb9150e0e1c28e8421027a0174022802c8b9b003c07a828918a60afc49d8109138a0da42e689c3137a1bcc4d245cd8d4e1b7429686e28b5319642e689c2871b042400780f5138a0afc49d828906d2314c15d81b1057219d466680f5001e0aec1448c530212271415f893b06d208a44d781b1057219d44de88ef0cf6163432e86511b6e1d3c4b887a9095611042dd838d0fba36d4710849917d22fe44748027005618142478c8507422662114c1b11622390c02640f5845216a407a800f02122714295836905961b8c33a8e1300ee27e41358c028fbb06c41b482cb17be1b8a299c6f5136908a63ee800f0a6626bc49d886112b226142d48109138a14ac49082890cbe196c33086510d4e295455b8999069e0dbc1b88bb3015230ac6d380790eea1df44e787810e9627cc3c782df05ba088c4b884b7089a150429d811d0cae137c28684fd06f222a423a8c0b0452352c06f83a70bba28fa5d4c6f5138514ce007853316db3a0c4e14533801e14cc2d48109138a14ac49080f50512197c33086510d4e29545288ab713320dc40548c2b0efa27cc32186150aa62a1c26f8b6d08ea25c41cd8e388f7313ec3dc45338a661f76007893b001e270c0078a028d1b18ec60545338b5214cc35386bb0b1a248429880f5001e0424144865f0cb61984328898512b2218452a8ab707661a344cc834f06de2ecc4b887dd015230ac6d3807909521dd43be8ba90f0227cc16e82df0e16132c0f280d709f1307e31d85570b55304630c8c0a92db15646c949218212003c4e280f512da24825e9c28917a5248649d831312412ca6594831105f62242490c92112752a9e35387cc92db0a2433886730d4e1acc4b6893d1a5e24323f3c9310626266a2d4c5a90a6603d400789a5133202a42538aa70fce24ec6088c1e8fcf003c29985a9133202a44d284a7154e03d433086f70fce24864e182f906220c3c17d88a911d2369c1b7828317b6370c4904c1f975213b427789c3115230561a08a3298230be416587cc97eb141428c8c0a924310dc17882671d2e039c3108c0a8f3718542c445a9801e2694299879b0b522fd455f465985960c7c4908659115206bc4fd4bf581ea003c4db82cb06d2198432886a7154617345cd86e3115223a429680a1051e1dec4ef86dd135e256e71689bc8dbb1a9c22b8b191b92302c2a9894312b623bc0c585888b531e6c299800f134a003c55f80f5001e16a22e6c6a7154622a417c831b14ee28b430c88e88b531a9c22b83690b521b742e686e30a5a12646058513188d2fb6357894294ff171c2a88adb14fd2f8e4f0856c977b144c5c54b9f81ce2e2a53fc67d036237646bd4a0988ba3a6474d495b87821d4e6b3867d0aaa0e4a2e6c5c70aa22b6c477867c8b53115c25983cf0b9a12844ad852d1ad229fa256c5050d9d0a66280894c81eb003c46580f5095a2e7c2d485330ea60a623dcc5070962391c002839514291d4e00789af06d2003c6ef8ab70d5e302c2838752853303d42998369095a14cc07a8ddf0b522e7c00789af0a562adc37286af18160a643a9c99901523b2c4de42998ce614ac2588299177a18fc4fc46dd8d5e28222d4c0f5095a14cc5cf800f0cbe19845f680a91a4a1acc35786b11b4e302c18385a90dba0dac55089f9089614fc2a084df09462e622d4cb9f01ea12b42998bed015234943598da716d2273c41d877d16120c1c357800f0d62302c33986750cb619443a9852b0dca16a45de84df083a1b042a089bd0c8618243dc8245048223a415c837d17c52ef6250853b08920f323a9cb9f01ea12b42998bed015234943598da7060e1abc00786b11816197c330852b0dca18fc4fc875309be10745cc84a30a811d4e29586e50c7e27e45de875297db003c4cc84b11a4a1abc3588c0b0776141c5824b9f895a2e7c07a429989620a6253dc50908ae12c453d4bbd889601da574c50d15d12e7e0078109138a270c3538d2497170014003882696f700140ca43bb87820eec595c00707252c662898ae98c362a1a504c63b14f912b60078109138a269425680a9094e2824553c65f0cc21a9c35989c31b4e13b41838b989413129c054800f01ea0a2432f865d0cc2194455389af15860a443be877b13e6277c6a28c6b1cbe270c45484df06821b4c2fa8a08954f129c0548109001e27145538abf93862ac637989bc940b281421b4aa7954e2ea426f84ef0d9e2aa61a088a8954f0be43678a2d14b6372447485050636) (ReplayFast.packedGroup 6 0x2dd21abc8f70562240a1aac3470f5500067568a9f000105be2618a908003000437788c880033ab43938b3b1d5a1c9c3758e2109862dbc35d816f106235b43448c1306ae0a6c350835504e634146e587750ef6059c3c08cd913be1bbc564885f130226d456685470bbe278c631856b08a2114c1d387c307f6000440881e10c250d5e75686eb1ada304c71080a90d120a2439384c316de20c41e9816f1c2a1bbc42f898112aa26b44da8bd5114e2bb4093877b16ce277c3e285f50cb2239c12984f90dae0d5a6b6c7271d5a130c5278d6c8e4f38f475686eb1c7238840b780410952304c0548e430e4e0a6c723ca131a091c9e70a8c7b1c8e229c393888c9c8f010425486891a5a057c37788e69c8711743778eb09c7b1bbc4b749dd800a2772640c8d91356320271cce311d5938ae3678e2b0d9938ce35486ab11392c562868b149c6335846b6c6ef12092b1e17c8e15158e35b26c0c4b91499304e17d8d8105f20c441878c129c57186427e889c9c431bbc4414d6d91a20b6c35686590912399430c8d6c9c2b14445554d6d89fa23ea69bc73b019d31fe6b08eac8b3738f46c241cb818234dc08c4033806600bc018859b039505be6b68eb28033014c0b78039003231fa701c01d03a537be588881c8dd71bac73d4d6d9ada3ab26decdbd08e937960c6817b10390f2e1e58592979f005c20386b5179d2a6e54d88ca9bc7222c0c3880898af062462b4dd98a8e16cc63c4dc3859231746bd82b9004e051c4134dbf91961cdc4744db19b6222aa6d9c8e91b6622a2232c68508c936ce0608c2c9b6302cc4124d458a32351267bc1270e3a03325baccf716e936ae00e80bc9b4b02cc0044da384fa0b1c1514d93801a2fda244c6cf0d5a122239bc27d0e6d2dd63298b74929f0e441c5856d129d11962df84649b071be448240cd814603326c0c6ad053535ee13e82c9054535be627892a9ad308bc2ca4d578c4230c26a3caab1125351630d86d09a7f0a0c1784d398a3214146184d2f90e20a243768dee9a573ab46ea893299af24dc613892a882b13bc20a4a598e76251227cc2bf04a6057c1bc8a5916650396228845301c9132e38584cb09f132e628c8be78c421b42548c5d515112a364e68be6882b08f439d8a8c813b09dc04e440f881e10542b4479b8ce61adc35a8cb88cab154c3cd409d813a335a2b7c689013a34fa2b4c5690caa15ba121c243066219ec3398459072e0bbc54881f30009349e3438da49a4b108c3134d0f8b9e2af2671c68313850f662dd83a11b060f6261bc689013a30da66fc3470692234266bc4531731318e0b48c62999706341534bbd8a022ef265cc3bb0921009601283c699371ab43674c998b7225c2644c57d0d99320630c80050fc531ee30e865898c70ea42b54c5f91c60e8446c4c578326349a58fcb1f133130e670a802b091d2a960b6828a92af255c76a43c5800a0f124f1c27315491d6e34386670cc6278a2cdc75b0b3517ce2a985f295a31a1c568480f8a02203a619c5470b66343a594c30f1d1927c64868b2913e1300e4e08e2d11d92fd617f82fb111d069e3828755034d2f5e0bb818710352eee0bb8187129120ae1cb882a963f1a144d74aa596022b4232cc6ad0cb108f634489cd13ae2a920a7c28305de0ae411e814e95f714644a64aef861e36fa563c315111d070e1a481c2953b2a74484831711a111961d08a6f13ae119458f4ab5996a2f4c48441d78b86075a54dc177030e207253dca6d0546360415049f98d522bba07ac55901e9256e0b688e090df144c4374921867e296a437c005000e208a40bc6af0d62001a3abc61b000d163e0188756808b22b42c788ec801f003c0228884900f1abc40b460b8c16015410347c791de20740da82b88ea30f0402ec1910b110116022805c8cc31504100c3e7079901160078201059a01143a887ec8ca31a9c6a7446d887a0f82100c8070f8e003c43f82cd147621ec34985cb0b9221a45eb887504020e843fc87f70efe27cc2368887147621ec32f86510d2a283c2518de310f911b6007865f0cc2194435386951776128c23648078b8632823e3c00f0fda22243d4c4b910fa1bb444146dd97ea22a232ec18b02f2207230fc61f0c2e302a32dc005000e201a32cc3330d9915964708619171511b6701846c84d71a9c370405d801e017444241e58cb6198416f82dd01b6037c06b870703c9099e5f48267156a20720e0c6b1077503d60da85a680bb03d413582cf14762d1c00786610ca221c4061887f10f61a4c2d685d510ea283c1d0887d0dee129444386a700ba070436e828f02da373c435886706921b3c73386cd0a0a18644d580051045070632f865d0ca21df43bd89f313be11b40e0856484d703d4007865910e209ac3d484b90a56003c33086510d4e2cf434a8ab710d221c46ee805d0f8e0d3c1e683e711062cec2a0825d17ae047414687dd94b20de23d4c00f0e9e09ac438474f897214ac59e869514a2167c3e34659801e196443846dd8cba19843288ac68cb3003c43e85cd8df2220a135c00f0b5103d600780f5110a003c438826b001e01142e58b3c8b5339cc443426b801e21f4378888881eb003c07a88848403197432885bf18ad03d607a800f111221c4375888681eb03d450780f5001e19743308651057621c4022805d05622cf443a85ad0b8621fc5eb8a7b051a)) (q (ReplayFast.packedGroup 6 0x2f26359836f1d25164651a86f71ac2164252cc45b1c31276625389a4886f09cc5cc4415889e2762117c127014603e2100c2010f6610dc4e38061069e0dd420a890b0e5602a45e4822f094e29644e6823d1456137c27789250d9e0cd4456422f8f660d3c1008437138e018420a890b1792322c1ba872b1352283c16789c1119e08bc36786cb1b7a23b40af8aed19061dec4ba89df1676309c4d98e2d137536f62fa87b30402233c21b89c708ba0ccc30e89251366016458b8c27137508be10087b3069e10dc4e38061082a242c5e48c8b06ea1cac34489a91382283c16788cf04ba2cf42d680a9131a219426f838f024e36f425489751676309c4d989bb13c61df43bd874b13e62d9c4ef80fb171234746558e2d1ada01ec117811a9b7b1ecc100834f086e271c030841512162f241ba872b1b0f02a40664bc985f20c3c17d86cf1cca1b3447689250bda18641418bc8991708043d989c4819b08f439d80cc882b08043d984151689042617c82fd05fe042220ac20106ef1ecc6b089c484030ddc6de8c8b082a369c515877d16120d4c1a78201128a361a6e8c50d0c422a1a6c3cda714561dec5b387750ff609ac31687b300c20afc0078ab710b625ec6c384a309521a543488969059e16b42e78c27118637b44cf89a31342151c5c4803d0e65361e7658da6882b361c37c834f1b7a08046c384a70f6601841418ebd066a0be405482bf082a229a6c3c7b319160d3c10080611b7a0afc55b82831d7a0ccc17c8d8713463334576877b13be374425184a90d2225a42e78c27133e38b44d04dd1869e08043d9806119160a0c75e82f91b7a0afc6668aed0efa2c2419a80cd114133360b6815f133e2d1c4614acb82be2b2a65ac4a71999322e398834f0f6608040308ccc840332d435884370d5e30343398ec9069e080409884a7191508064d38b3d0402056428788aa991710dc6de82bf015232d46458922996b10dc1a78dd119693b2e05482bf1917322c5154ec9886e270a75fc9c3018623326cac2f91152269418a8d949d7b1b8436784d31d73399436685e31b2509062f782410c853ad673286cd0bc6302a759c34514b53abe1a38e5a9c132adc47f8e93134936f63d98dbd00c20d3c55b8e091b0623fa704c34f1c113ab622884709c131ecc0308ab71c123a4c5d24e978b7a058c0e24e098f66018474989bc987f05540d08c3e9b7b10dc48489c3086e358468bcdd3134d32d655b89a6961b1be447f49238d4e1acc4914437886e2a761ba83e88b3f030c6de45218dea382221bc6f51c12345c37a86bb069e11741ba8a03085b19cc29584b9167a016c10086e50b3e0f342908e9707ce143c09d8540840314ac25c8b3d00b61b9429d859f0401072e35d82f9063232d454e8897111e1acc141836d086e2f6c060805f161a195c47d88130a1e112c0e58029003a10b4105808e9d571bd44824ea78b8216f447b8b3b12013a6e37b89a49d2f1abc3588005102e002274ac6f5140635844d1461f8c3e23a25a5cb4b149d3a4e3718499149d39ee37184db89b603aa665c0c1100a02cc6654e3181662012710cba70dc136fe2f7801698c7318c4d24db391da23a406188ae9b0f2adc4704d2b872215aa664c27903c22b2263fc23f00ed28365068584960309cc5808b688adb19ac2b64a3784ba09646df47b380023aca375c9b719762b72153c8a911d20d0c13e8db3054d000675686eb000228dc2618c7f149e1eca63fc4c30a12361c33986a90d56304e767848b16570ebc59549e382ce2cca378c4bb149d00063788eab146e2cec51b816f0dde28dc26186eb16de38c400780011c420afc14482f910622f544648997135a26d428486870a8e348c227867313c627446d385f5066a1f1445387f9014239ea51bca371d651d7e020875e946f34ac60986eb18fe3ab425a8b3d0a122c146e58a3698ff31fc3d9c7b30dde3a4c0004c1398261bac66486f11185332625c8d611162003c0008cc911811d7e17e875e9d27003c4824c139d5a1bac71084b91ac2304c664c4571991304e3778eb112092b1e6098ac695a7120c5694dcb8ce61aa43558dca9d1f057c5bb4e8382ce16fc6478ad182ce2b423afc2530ebe258a73ec0a116ed39ee3bf828a9a570dd454f8d2a96ef2ddc1454e6f941e23fa638c0b910391d4e22b872318e2133c26c8b051d9e1d4a730c5b50b6e22ea72fcebb1199394605a81189c87122c7678392814b003c0528275160138f615482a10502343271cc6350b6a164a4f1c6a113c5379624585730cf9372e1dd848a9b87115c62342a79bca0a9a6dec2c3057e22c26d7c34714f5166e0b1859a9b2700140038ce89adb0e9c3018dbc813f0cd4199888c803f0ffc00f4019813e00621c6c2cb07191f5e16687d6912b00bc44a4b3f8de22cfa58bc687162d17862fd85e08f831a9c55141b98cbe06e2329c00f0f8113e632984f89a471a1c6d74019874a00621ecc68507b1278e00789e2814b0afc05241cb8662072a44ac07b1b250e461c88894959b1a1c5664b17857a2c5a65cc0c11a45178635185e098c709f46e14bbd8d0a318a5bac67f1cdd2c3e3448e5e93eb0c1c4fa4ab5869232e2559c6a70d9d263e2828e609023155458747c386ea2ad2393c5091779199619d8ab2884b1ab44c742e78d760b9a012c4250049177e3348474819b049c06644f98cca) (q (ReplayFast.packedGroup 6 0x24041bc85470f161e343c087fb13ae29bc2c985971ada2ef40d081e4837b24144da89ad001e28ac2a38358814b0154295816f09461a4434a82cf0766016c1f3853b09be0f2459d8a4f0b5a031c75586f5001e117454b80a3024e08043d9895510be26d446489ad17aa151c4f18afd0eea1dec4e786bd0bfa1fec4ef878f0b2615ac5de8379045618e422f80a5102905be02a81bd0e9e01540de82b11ae208bc063845d02de12e43488a4d02b23aac37a8eb0837b08bc02a826f07662cec3d984c30d2a1a44063805b0a560f241f3853b09be06f437a815900c234220dec45d152e20c40518127040224144da8bd5119226b4007823d1a5a151c3c687fd0b3206f41bc43b38b160152137ca9f00a908ce1d08792845f358402a41ad91b2188464040d1824e080406841a58c0a0de44f78a2081a30974068416f916e232202ac16f05760b0c15f88cb120e09f47098055094612a44ec89710a5601dc226804b153615040448bb5176d01563b9816f057e241c16182bb0f660dd402a8a031d7e0184026c8cb04fa06c40d28a81150e1cdc5b08bb31c2614ac1d98a511536013413786270b3a112c33e84970a75069631d89f9183e127436f405582de0b0c46582bb057e241c13e8e130f66280c75f806100aa31dc56c405582de0afc16188cb0a62031c483827d14063afc3d980611c122ecc03c836f1b4e1cdc6d989bd146e26dc4ac898510c2028c22e86cb09be143427e8c0b0bba015423781ad07362c7c58381890b110156051812704021f543e8874d045e03ec6a580db01be014c02a8a3f13a618dc0d241ad89fa143460584df08e2113c295867d0bd629420b7c7730f6626f45d48061046605bc25184a9196a25c45d983cf089a14ac56b853b0dbe1434346416f84661ecc06389bd17520184051812701de080429586df0c762a0429586df0c762adc5d9836f035a05bc60541ad950e17d42958ae91ba2112c4d788e90a76096425b837912e21e342dd83a1035908ce4ac898510c21ecc06389bd17520184051812701de08044db8415094612a465a897106e20dbc5d9844d0a56369c03c86df0a8214ec31686430bc617bc53a807f09be177436684cb06f21e343c88747139a352c11780fb1456036c06f8907068a23a402a8053147e274c0d2c1df034a08ca265c375146e09741a588cb043e060c0ba8404882b1ecc06389bd17520184051812701de080422e852b156e1b7c1b88643080e178c2f58eb50d96137c6c38907146e0d141bc84150f1a2c7c65d89d71681105647489db04b209f41bc84150cf905be22d816e883303ec20c86c082df03a426e40e599ee1f52068c37913ce356a063c0c7057e0b0c15d87b301a23afc03080e50186167c34a888b04fa32dc1a385190a0a1b346c98eb90bca1b7c24a867c81cb241c46588a904fa36ba068c0c70586034407280c30dee230a072ce9b01a3031c15d8a0f1405031e2658d17099605bc3d980d100c21aec32086a5174a0a6c37c80c711c20d2455a86cd0d9e14142b240c7840228ac4e7878f0df2216c4bd894b0ef62d9c3be89f30eea1e040548ccd04b20de4090812d01ca128c76380c70d222a442d681cd11851a9606887b300c21904265816f137a0a6c515877d161225144d14641866a166e1b782831d7913e64cf89691ac6230a265c0d1099613e4454859b0a1a13f444e816f0f6603440308201156e14ac507836f14a20b3c448863b111628ac330825d139e04746c5459b8f66018455b852b097230045d9808b0a7513e645384cb82de02a43d980d100c2396c2888e1506922a1c3208da7145609cc3ba877d139e1e044f9878f0b361a92072c2730d1213e416e82df03be0bcc3a287df01ca132c5cc46a58f66018410088e904b20de408e8959130a144429886bb156e14ac5d98a510a7a14fc2f184a30896302c27c8a2314b1190606887b300c226f42cdc511156e36f460044f98d461a9427c459191c225a44cf835782da2c820b7c59102de23fc37c8591120905be2c8888f01a2241c3d98e5b19be241412c8511040205bc1bc811d180105be3d98e5b19be241412c8511150e17d43c6879114de1f6c0b788b11d4e190461a89010b361f4c1ab46418a2214a46ef8a5106e218b432b8c550c9d05be6b88b4702de240c32089008b2316443ee8d17914233f637c88a699db30844d647dd81a216443ee4a85950a015a3eec27d068e1ecc0308cb70d9a39942828d931d72179436f867d092a293c3b945918f6603447578d61115110b6676888d1cce38aa068c591085a345c4848689015208044e189bf153e233412e80d1094612a434889730b92173c33089b1023a1f744f140d1937e02a44e18a9f119a0974344800f1312218c10080d112e62cec15889b1106226e42a389e302ce1dd43be877b139e1fec58489df0f1e33f42b383790e671924090873281a3270c54f88cd08ba03446c08201137e270c54f88cd04ba01047498e1906f13a4e054878f0e32033a216c42d0a412c0634f8b00885b16442168a03056235c4755845d0dea23246c08eb09c471acc711442d940611741ba86f5114e198409a8bb3085a2ada70cc11d0cc312e459e852b0cc2016a2c5c3cd00b7283c2c5805a9b7b04d45d947d38b6e1f4a2cdc6050b3516462c88d171ac228d2645c27d0d660dbc19682ef18ba35ec0a480b319d1) (ReplayFast.packedGroup 6 0x105412680a511e2009c0498153103605e449a868706b2243413982930ef6277c7168937123a24ea1acc42d127a18bc2858358885b145c1ac4415849a0294478841511aa1d04181831b121a39b44494415804e0c660ba881a849b0c6420a824d12761b3c36684850afa1a621f3c0a511e2009c1f34415849a0ecc18c43e7990e1d021d9c6a90d5630c4289861b0da509360528027032e066c0a6814b0176093418c86ab1356145c369424d927619f423d869482f70a4c3f9866b1d850296013809302a60a7c14b80b717ae0a7440d8893027e05fc0bd8149029a029423f83b3049a144c2808d731861093646a824d12190ece41c82f50d5a1acc1d6c3e91279029614f829d127202941ac890c86ef0ffc203862686b3326c18cc93d062e18ba052c153004e0a7c5eb829d103605fc0bd8939027e02dc449809306321b4c36785e70ce6045c31386ed084624cc052893a86ab15a41a1c39b065b12d4582431991aa093645a893510e221544968927127a093418b8932849b04a427883090cfe183c34f86c110821d343b88c3b13ca077c1268202862f20a449d42ff89622c12153c2571d2d09be25f850913a219cc2454201896a2a22088c6ad19e9043649a88d502c622d2012c0b705fe2e5c13e8201016e0a946a080b705fe1ddc05b827d04020a940128e6b075e09f410080b7054a115c1374025816e09f410082a500560a8c1a18347065a0bfc7448025078e0ffc088810d033208cc1b88657125d080615382c913863a2449d82011d350a9e17f827d0d4e0d1c3688317054e179450e42a78d4e09f41538d92862f0bfc35383470da202dc18ac45711710a9e13e8347140e02dc1ff8459054e2b8a0e0c49117da070433e42ff88ae0bfa180c27d19d10bfe28a85030a16145c74480b701de09f417f86af0cfa156c1cc892f1aa200ac6bf42ff94122e2c37b8c30855709f41638e4c854f39ac137c8171895043605b827d058e368c152810d030e05dc4154233828e052c15c422f84fa0b1415c422b832e009c011833d021d087e0b381cc8403115c2588d9083cb1acc710892883971a9c199859a837b01144cb41a586922ad439786cc82df19e456d840282771a0c34389b0821303ac49440e58c423042068ce4914ed013602680d114760b3c16480e5119a29541d640e5809a034451d82cf1d3d0346022804d11820b3c50785f6809b28d40228999137a013452a8ba4809b01144cc8a35137a0dd45d2827d11960b1c70986a70a5627440268c7714a10336258852b0a7614f4045813a818f109c31440c5896a2642052c4bf09150186307805b82da083202ac4b11ac901163d98055008a016c4858311115a0dd45c9806105f21eac5a2405b80aa01143d9805b124a0c044e380610211016e02a87b3168a1ecc02a8045014a22b418c89c7062a23b455782f900b61962052c7b300aa029403083551689029602a87b304fe011417c89c7062e332c476405989d613842358d2a80ab029402c87b300aa01840228da717ea0bf417f842d1a2d029602c87b300aa018402282f9018a1b3c733845d018e2b1c05240c78f660154030804505f209fc1b78ebc80b301543d98061008a0be436785050f561b3473380591b4e0bf42b286f919d5016602c8054818b015402280c50e623652062c7b300aa011417c8e5b0ee5029628e836f09a501663d980610c81015602280550f8601644df86f91c46269a02cc04500aa1f0c189890506de072c5864055808a01544e18c1d1792369a02ac0450602369c5e483011b4e0c5c18c82a6808b1ecc1ba8055008a1cac4e289c10df22d2a022c0550f6627043f880550f6627044e2898d10ca0804052890b001e02a434480c5119e097406389c7167a16b402283d316760ac44d989bb13c6151c3ba877b139e1fec5b389df0f1e2e243e28379007a1cca022c7b300c20154467845d12ea016464180d102be0112063c0551539031602a87b3153e2712052c05506ed016e3678b150c3213f44a6405580aa016c2cf80c3058635841d6405b80b6015406380a51ae203140668c2702dd0316063805b00aa02946b882c918a205bc29089eb02b2069437c896e814b015406380a5018a0394066c4a70146049c52584ef094e028c093820106f203346fc40e5859e2d946c684a701461be44b789ad01ca272a062c0a500b6015406380a3024e080447f8689018a05bc4618ded06f21e3462789cd13c6267a062c05b00aa031c1678b6512d23634119899e814b016c02a845d014a374c52784990189029602a82c900b6031c0528a4502dd029602d89a100aa0b243d980c7024e080422e8b650a42269c03080c51b1a14b405241a58df2028c093820111921cf463e8719135a1e3c2a885c306f22a4c12988e682df25a446180d1134502964b4899f1346029412c81a4814b23841a286cd1cca159202dc055018e028c093820102de128c254869100b60ac45268af512de25ac12e868506f21e344e689e3149e23da02dc05502de128c527845d0f661a5416783b316762a5c34885ad018e028c09380ef04020dd402d852b0cc20f241f3853b09be02940ac8061156e294428684fd06e20dbc5d982ab14ea18b475c8d9318ee369c03c807f069617bc10f8153037a079451582730ef6295c4ef825d0c9a23146f888c683cb117454b885311f223cc4818df91162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c68d87610e5d1d1e1a48a1a8e8b0cfc67040fd81fa0bfa134c389070609a455640dd859a037239ec2850cf91cce35683290d9d1cbe139830705191cae26a819c8e330ca46fa40ff93f60bfc0f580ff04411c2625580411cf91b4612b87be8d7b01d409e46a584fe21ca346ce251c51035e06b82de8cc302e4154463d97720e22097c9b7147a265431e8a3d059209f433082a10546009c67d866105921a54349827d054622944058a331b8a04ba330c2c90d2a198425c89a08cc328f44ca863d067626e437989b48caf018c728464186620bfc08a463d926e01144404639997a0f0457180048c6f20cc68f44d38c0a16f434381bb1bba21c40af863718f21fe43bf8af9121a1bb4421893f0d5a134c18d86411125134e34384d28c6f24ec4218547126e151412b81bb1bba21c40af86370ef62d9c62182a714c624aa31bc66b0d0e06ec6ee887102be0a4404980a501521ddc4984631825239f2315c28102ee281a314c551164d17de2dd893882c305540b089d28bcf1a840f186308b3f003c13986a1104116760af82570526297c10345998cfe1664619459b8d420b7c56480d701b61c222ccc60f0fe9165e3578e0d0dc10ede2958ab7160a1abc3dc43af876e2caa158c6af0c7903363158509097a045c0498597019a29544e0890b0562274436783af05f20ca419f858b124a23b430a827313661a1c0b682930ef6277c71689bb16de2712158c4bd022e165c0668a55127e242c4e080930a12274436782f9075e162c30c861511da26cc343816d138a0ac44dd88891c5a278459943af8a1212f45458b048383070446a40cd8a12045c05b83af15be03321d7c4bd0a1202e4402859708ae0a0408b848b075e290c2c545978a1212f422c89c91d9e101c1ff811713a21b3c3138345038602ea2c5c007000a0e4c1cb848a8827184410384130ad115de4e28ebb119d15ce0d483ab0f3e1d621e5c2530aca011434383590ef6277c5b387750ff60c0c0b68273001e151c2d98acd1c5a15ac69e8d1d038a10440d183ab0f321e5c3d18639079515960208e8289d719cc35586a9092222e400283c686ab0be4146828b04e6028448683351125025e34880970a12372c36583550c36159204bc09709d5159630a857b0d922b5461840978d2a0aec04b856489d71a442e185cf09d5159652788f08a43057c0e244eb879a1d4a243cddb13e111f6094853488f30b24478446598f6235216cc68713f9097e0618ddc838318646ab409790e21a9c5a388b504be0b641e08d67012e1a442b9857b0cfa11f45434097890e120c23c81c10aee2a1a02cc5bf1a621a1453789d708ca313404b805889c3029c5c144d3851a0a2c13980a1014a351c48644cb95da0104509449d859e22d223fc00f0a8e16cc4f487c488f70aec51d446b8d0e29e4149445f8f3a1f22216c4570cfa0a0472143b38d9e0eb6280886e86c70cec5ae435984e605b4181828c862f07cc41e822085ff0cc44fd81eb06c50b661aa82f905b224ac14482ff126612ac18b86cb014a203c28b865511260d2c0a98185025222d46ee804116ed0c5e36486150c3630c422c848b096a24ea17fc50905fd0b661da82d90ce219cc3548d15101e186c24880730b110b66144835505b20d2c28b8dfc85b31874365880f0aa6343c49d425f8d5a3b4463d83551126235417c80a102be0a2c3bd8b6704be24ac100893a84bf074449c42198a2e2c8a0e8c8d51a0632320cbc7b3133a011444440a5815202844988517112501ce49d8939032e24d40e888b500e60be405288f10126054c6ee8201051624ac3bd8b6708bd08062608b38832f074403980a5004e15740cb820100e602940e8855d032e0864013819b029a052c49f82d904be112c49c425f83a20294013855d0336052c0a68073032e086447882f90126054c2d68201127e0b6449e8ddd0516097c49c42d9822e363c23f86ca84031b5405d83490759074610081d1062e24cc10083e702ea23540bc893500e60be405288f10126054c1ac893f1a5e0b621acc359018624ea1acc201014a23c41f38179126a05d446a807305f2024c0a982d985161dec4ef893b0b960b62100c20112750b6649b8e2d1271093608b86cc80e724e4052824d00e624ac1d983e702f20d642e782d886b30ecc1ac893d063224ea1f3c02710350ece12683b3059e24ea1d9c935049a0aec05288f1004e024c0a9819703360ecc14580bb0ef6277c039892b049a02940a982d908d624f42258df3193d0ece05288f1004e02ec060846b17a501ce49d824d05760294478809302a601cc1d983e705161dec5b3842d116a117e013815310e2206c621817d1a0510b6013842c876701cc1acc3b306ab1b3c3668e650a021854618407387a60934052802702a624d41ac819703360d542ec858d00e602ea1a1c6d308be1b3a12fc77b13be180457e8b7509be0d0a039c13f03fe22d42dd88f10d0e0aec0498855125a0304438890d008209cc14887750ef61e045b389df18860724662825f04a206a43aa87590ece01cc0f3846b127a2f4c34f8d3288d7145c51786d308bf1aac4d54355916a16ec47886870576024c05d80c110e2243413982910ef62d9c4ef8c430896145c326835488970c6449e4359859e093218cc51b0c5d0936013824d06320d62216c17910350d6646a8359014a105601380ba86b3) (ReplayFast.packedGroup 6 0x23fc4d3833b0a3232dc36986ab0d522e2c2158c6306ce0444333477394622c8228cc9a70a3214145c589a5023623fc19d86a90d9a1794527827d1491046e08d89a48e330b2c194871906c20e0c1318ae68e4f1c9c60947599cd638ba3a2ccc905d11cf630d81791a3d1cae2ac873c851b09cc182828c86870d0c49942f1955a0bc2290c31b154913e630a8a868853095c290439d86862642091c30f0ee5046e08d899102460d0e022887c8247269c08d812313521d6449941fd89321fb2091c991073a21f40fe8969024629120fec0a9133e24cc34483d3074212a427c82d7123a151c2d8834309be11bc3e889df0f4215ac2fa815302da1094470833f04ca2e6c3668225043a1aac3548429047e07f21a1c5b10a8e0e843448733053609cc39586d30bea28841a187f911c21dfc0b68b0a8e570be419f895b08d5179e1828292873b24cc4c88745073a369c35684250652399430a872b17150e764c88933189e21f41ce833f0682238448188a0873b24cc4b68c4f1d8e25a43a284df1346263c26386ab0d9a296c2fa88e1199a02a4139868910b6252c4bd82930efa1dec4f9876f08e230dc270846f0cd20e742f389d3130e078446182570405263e4c786cd1cca18545c5498f926625b46278ec7015225a413987450d121aa44c38b8b11861464160804111422e1c481811d195e23824b6c2f906060c1447088a10c3a296c71a898f0d522e2a3a2c93310b6252c4bd8733053625b436786cb0e8a0d042fa86150c36268c47088a11716131c65085d11186095c653887c92db24cc33886ab0d522e2c1a1861b1c6a23844508903121f0ec42e78582920721f44b4890302461e3208dc90f02352516160887c86870cfc1a18c23104d24a630a85531a1d243e22e890e923b0b5c3dc490f8f6624744994903814224cc4c388c30582057c08180410b721dec5b381cd04ae268a08dc9a71352045c43e890f053624bc481811b128a24cc494804c928b0cfc3a78727156524a676e88a1060a02846398929133e18745438727147624de22b82ad17d924a64b4804104e61a1c5c6411b921e0a6c4d48edd11420c1443e80a103fe24bc139811710b625ec26089a30f861a4459c85ad0baa267c4618687159a059c14785f50c061df43bd89cf150e1b343a58b670f1e137c19f893318e637b472980fb06f2073468e81a300f6046a481c9a9134e24bc487829b10fa23844948933009a240c3e182010796267a481c15f04a60c0c4b489a31886240c3ae88a1139a145c72c828a925f21f416080c3118524a622e891d818a1fb2487c9a91da2243c48e83650652136a48ec9a9121e238476888a110fa24cc4d189030099243e1998659156618643934903857e02840af81030ef62d9c4ef8d8512d213043e18b391c5a267a2c8c87d1c5a07fc300855d0b2201142e4812316c523ce43e8aed0582379c46143918ade02c41c848c7947623160dd82d71272220c3d9804d1381016e343805a90270dd44738a5d067a37ea17ac383046e2b9a0f7c1ef01820bd2333c9fb0229135621384d51a15166e35687528a3f20f410d441d84fe331a175c2cd1be90ba6184859a85cb15442e1858682070c6c746401f866210742138063020620f410a822505ca07ac17582e9003e01da202c4c1091d100e0508b4e8603208c012c3fd08061014605804512920094412839707261ecc40283010cce145c05d8d7e86031ecc402802506022092012c7b3100a20740228949118a204c35d83fd0726100c16480251052147c19648c5808a252440e84b5008a2524144839707fa0e4c2018405091e162c05d850b0dee209a180c6a7060122de1978c9a8ccf1a9c1fe8403080a199c13e8d928ccf1aec1fe8403080a204c40e8ab305f21d6440d8de9008a01344a486670b1620ac26084a3097e02ec3f188271dba01040988e8f0fd51d6635387588ccf101404980a1141220aa314c6670cda299a2c6c58d18b109062c68240825f18a409748b38b1a31da458c96d025d2296630812e91032dbc097487396c204ba437cb5f025d053e2c6814e83af075c097485393f204ba114c229025d1e862c687a0900f201c09747c78f8e04ba41cca7f025d03d607a812e90672bd40974831957604ba40bc58d106120566db812e901739a409747f59b6a04ba3f8cd71025d1f7e2c688b28fbb2ffc09747db98b604ba3e9ca95025d1f26628812e8f87243c09747b9923a04ba3d5ccc1025d1e8e694812e8b4b1694097479f984e04ba3cbcadd025d1e4e578812e8f23293409741b7836e04ba0dac1b5025d0f3e1e7812e8b431684097463f8c7e04ba31dc63b025d15662ac812e836306c409745d98b1a17622e1c5c3025d171e2e3812e8b97172c09745c98b9204ba2e2c5c5025d190e2c686428b5716ac09745a78b4e04ba2d1c5a3025d191e2c686468aaf155c09745518aa204ba2ebc58d0bad0f362c683cc8f1b28a4097478b86ca2f7216cc2d913c238b20fec00703f91d9e341890689b71acc37086e30ece2e9c26d82ec8ecf0a1c26d82f08a670c7c27a823c825f26dc3c58937025e14cc4dc412f91021d9c4d0812f0f1624dc02287b3132a29544dd478b8ece35644d047738d0e0b640b6860517dd1d9e4da86ed0de626e408b89b713761be449b87599a9e1fb23a9c36105060bba3a7c33f1c91055e34187bd13a6)) (q (ReplayFast.packedGroup 6 0x128c255839b042200b2261c04512ee170c5b944b980aa21dc21a892d008a25dc3e1896504de22f438e87651bc200b428d847f8b86260476f897e886b0b341f2c3e50d250ffe261802c87cb09bc45e80550f1a25fc43b85c912ca358c51d8976876f168415c43179da2369a137c2cf00aa1ee2066c4b900590156066897f00aa2614007887705820afc45e892d0186379c4c0898d12ca1bb4016873f04de25da066c055130a21dc1608b47117901560668055005a0866379898080ab086402a426f89520ffa10cc4b9130901564c287ed10ee261449680450f6625dc4c68691105201541e683e504230abc1db40cd930a0a244c480cd0422259443b84ab095200b44bb8a0f14aa26343d982cd1259084606684a3130a262443b82190d22261421a8431001e16b42ea85cf117a26044bf86870a8e11fc0b382110bea181440187fd11b61dfc53786590ad6244c1cd827304de0a440548976843303344c28989086a10c4007802d094e25dc48d8b51189e22f42d6897f13021a1c2a3847f02ce08442fa86051006236c3bf82190cb2226c1468912819b26140668977062e22f428f85d510ee0114650892c8a3f03344bb8317117a2614007896507fe25fc43b8045130e24b21ffc435086210bc2a385b107422d6a18bc317045632a44c243178d122614218842f001e25942dc822b10ee02a402083df0f5a1edc3fd877f0e3a084459a866b023a0a44615815f05f232bc46d422b845624b2066c9851312033418b802c86871be44c04317896a260437c87ed125903364c28317131a03341e68054862f1ecc39f892c861b12d46e542e7808a25da14cc7610851090e4bb822b808a21da108c431086a164a104ce01132d055e25a845907fe2c1476783c70b921f241e788a48237168c3ed85e30fa5044606082431c85034e73286cf0c320a6205fc11100ee022408a409d800602ea016c9a3023618bc0168c491349016e0f986b50ea500b64c88343013a246418689a90d66016c19283650bda209c0ab809d12320c344d4836500b60c94359802d1cf60bb2016c8e10236055c45088ff063e084404e891900b6264427a830d1352268c10480d311862f1c08e887d017e04f4041807f005a054c0c88aed133e18042de8afc805b055c4508991015e046c18f821100b6027448c81f309ea0c94340820901a6230c35d802d044a108c2fa8623077225a476380410c522e1a108c83d00b5055e04e8919061a26a4359805b0422281404e891900b60c344d486b3064a0d942f6882700c6084417381eb03e608ac08d86bb0416055c46b8bca85cf0c9428f422b864a27ec41e8b2c8423027448c830d13521acc02d832506ca17b4413822b0422225a115c05b0322009c41e818d00c60c9406980ff023208ac00f831682af016c03183250232190400e80e700ee2fac5c5409d85ce046c4d189a50c5e016c04e8c75114102764c888e111fe046c183820910fa34144e7883b0efa27cc05489a3134a1a7c34080d3118625ec4a5885b09ea1af430086070bf21934325899f189e25a4763804109c23ab404e8156862f016c0878317173d0f0e0d087a51a41082606988c3134a08244a288fe873b2dfc35240d381a6046c35d89a50186375a069c39d1266269416b80d309461a52069c0d312d20e7449989a5130e267c10488ff05ae23cc48c83c31142046c51d899109ea02bc1d0846f14162da2069c9a5073a034c499496d84ca0cdc4f64181866e06044ad48f3873a24cc02d8325059609946fa43c380b60e741e18932873b0e7443e445f84fa35e202dc05b11e5111613e82c50549103620683ab08be11124adc2d114d524be2e98b0291e723fc470c209134916465e78752841b1d8414540618d060182062c5471c9e083202dc11b134a268c02d87ed0c5d016e47089a3134a25b402d89690b9e23cc4cf405b999a046c4d1887d063a016c4cf85d111860b0412b8c430eba2734062405b87a6268c02d8ccd023621f418e86e7135224bc062caed0189016e4d1896902da046c304887d0d761dec5b389df1bae164402d87f1125e26444ad88c291e705b408d831d098226442c889e111e525b64d2811b13463284317495b84ae310c3e189688feb154433e46bd8d062992352cafd05250826104887c8d3b1a041d085bf0ad21fdc3f989f31076367423a458d9cd6123a20ec0df01f1082651e8991008a24cc1698209133e1e344d18a3d1322046c022893305a61a5413e86e713520da42c6420984120c3636a82e684130c3435e8a3d13220114499811b1352052410482f906720cdc45088e109ea1662104ca3d1322011449989a906d2318a0a4c2d30d361a7c6d38323083a0d9435283810dc205241048ba6861b28f44c8804512660b4c08d830d0d361a7434f89a91b4e1fd4191836507022b9c1c1430d947a264402289330236268c300830d11420ce408d86bb0fae375a186ca3d1322028c08d84f5008a24cc16986950d26128c2e48969074211bc3e889df0b5a13d46ae82f9061a369c2b4815308391af635e82e785ce046a35ec8c3147a2644022893305a62eb22c6c499092e1b942cb858d0c860e1c1c083390d79240e2ac8a1703dd0e763d985191351046e4d2811b11fe28f41ce4519837601321cec519073a24ca3d0c163185114664d3811b11fe269428c866785a628ec21d45198236) (ReplayFast.packedGroup 6 0xcfc05788e907ee2212097c30d0d5a369c0c481170d5619c41d689871b9235244de8589165e04bc205839b083610841df8e350da622a419f88e9133202bc17c863512e20a2454c886112b2003c34d82cb110a12a437683f1108a10cc36c85230a520dec6f74433869e37ba1f8c05504e627344eb82930ade2c940b5815b0cd211444e981e30bf61cd21d6c1170f661aac3548671127630c42e88b12861b045c3d9830d06c624ec08b87b303121aac354867118ba3544362833b068e162461883bf01790c3608b87b311e2241c166890506031bb4737429f98a621b214ec6ab0d521ab43388007000a24541c983030b12187446e41898d561aa433883bb03120a742c4861b0d8a001c002830118620eb45ae8c34853b0fc4289829d0afa1b4c18686a90d560eec33983f10a26124414f8189022e241c3d983ad12750c361f8851306190fc635486ab077610cc14e857d031219d4003830110360eb447d833b0da63b344af82d3090a1a5214ec1890d521aac1dd86730ce2160c2c383f10d86124414e86931b9110ce35586a90ce6009c0028513092110be3768d0a87f3001c002830083131aa435583bb0ce619c421785830b0e2b6c30d86c312a206242488c3506020fe4039442f8d521aac1dd86730ce210bc2c4861b0d8a1b0c003800509220c0440d8a1f07f230d2217c5d10cb90fe621780bb81de02ea1d6c42f0d521aac1dd828907e20eb41fc442f8d521aac1dd8671051211341f883ad085e37242c4442f885e0d0435486ab07763a64144844d08660fc226bc257086315fc145442f8512113421881170dda10ba226c6a90d560eec3398e99092219c460a8e330c361cf42c48027101110ce2be86d288631aa4355855d1a260eec3388583075a26f21fcc0ef051210bc1fc89bc885f1aa435583bb0ce619c423f84911b32027430d85890da6009c19f819487f31bb408b43ad885e1aa435583bb0ba20eb41fc88bf0a260cb2217cc490d521aac1dd8673085e3b34248442f8ce21aa435583bb051210bc0778431082a1622218c6a90d560eec339861b0d86001405d8490885f10bc4b886a91d3237f2217c6a90d560eec3398e990922173c44c80b506821f8c3ab86d287f30b0421786ad05361aa435583bb022e01041fc84311d320cb2218c4ab00820b04182863102be1bb4473442f88fe10d46e543f98d5a0a6c35486ab077619c430e8b310b123a6423f8153060a12ac31843f587ea1aac35486ad0ce225e448b88c10c360b044cc85cf132e38d44b3889f0082373c18283f711be2cc421084bf0b1212ac0a9863087ef0b0412b815f0afe040a1fac87b075b1aac35483bb110a0eb419643f18d561aa433885830b0e186c30e83e1800e2dea1efc44d07e1016602a88e30b7a214462f88d90082110402c87af07c10b1e41e838884c721ac02288d484570b4419d8ae107020e0c1318c0911661b9202ac055130908662268139005905de163817703562c445e08bb90096074a108c5090a3d015602a82110455015602a89890d2a086406643d9896a31921a1c5c90d2d090e26784d70915022e22b8d6a80e317142a88abc80d7149c045851e80ab01ac02a88f900e2293c4c24071868624b403884b104850d0e035805511f201c44c282e785a609be0668694830f12fc369407180d6015447c807104de24b4332878900d6015447c826f125a0cec038818716b909be03887b3131a146443b407180d6015447c8985130209bc1a1892d06761a4c52285d90dda263408b8ae115be399c038426f80aa08ae16488f880e318543ef83de80d721dc13788f900d60cec496804512ee26144c086f900df10d4527406b930a17e44c686a705ce259413788f907f20fdc1fa807100de01ac55984df10161b3445e85f5086625dc4c085c1085e0f6442e878d05a608aa217c4a910ed0f6634283a1086210bc1ec8669190910ce26f83f907ee0fd4038806f00d610cc218847f0a2e21dc42687b1130117e613788f9130a1ecc49682d30d2a26042d1c6ed019916865e08380885b22c421642e78b4224b44c285c90d2221dc26082e68b4309bc47c89850b922d622c9c5090dbd0f6e1ed856588fe1b3a184c3090e89150e160870883a30b040e843cb857a0f2a161c2c30ebd15063438da8834f00c40d3453f857e159229ec00f160114ee1608a2686af18141ab41e586de079229cc68b1c7114de341872e8a630b2c31e43598d0e0d62297c2bd15a10f6e1f283da881311fc20444c58a62131209ec53102791476298851c8a5714c4297402d8a8200b2294c53f0059149e29e802c8a3f14ec016451b8a8600b209cc13900591446293802c89ff13fc01644fd89fa00b227dc4fb0059143e29c802c896312c401644b7896e00b2226c44d0059143629b802c8a1714a401645098a5600b2283c5070059130e287802c897f14340164449889200b225ec50b005904d609a802c89731444016447f8a1200b221ac4bf005904de09b802c87cb12f401643df800e00143c443db8ce61aa4355872684df2614108c05504de22f443b8435125a01144bb87c312ca0104108809307be0f6c3db876508fe21dc21a892d008a2dcc4bb43df8b5a2dca1edc431085e0f7c1ed84a31471084643b826f117a015421a892d008a25dc3e1896500821ecc4c683e5086210bc25c87b7098625fc2df83df07b6))) (q (q (ReplayFast.packedGroup 6 0xcc30a861d0002224c69c8aab0d9e0a6c17c849d11e209cc46a89391a06057c43883c51add00ce00086cb006602944384033859e22d449c8033023e1e442db80010d9a24c434482bb025e224c1a4833511aa340c14d815f15f21dec5b38691039a173c6348870825f00cc08f879100021b2c26f89310d120b3c45a82bb01de04bc3be8b0913e61a442e7892b079a13440c484bf1862154c0c88471095221c20c8c44f055a19f208fc00100661b3417c86cb09be24c416788b50576128c347811f1a72224c057823d0e7612ec066892b03131c4c438412f9126040c23289f0823f10042a98c4f141900ce00080970d1e1b2c569880e8003047c5a3811f022e0004097803302fe31b4097803302fe064c08f829d0312045c35586a90cea257c19d86d307fa342c05e86ed097100ce08f81170002062401988fd118224c41fa8189053a047c08b800112621aa435589791c6a227c30389670ce2160c2108c0f10f6373c46f83f7132d00ce01982e9025e064408f81170002321a174c12f006605f4180829d022e1aac3548b3105d222fc09f88c88603047c14e812f0ce2173c18642e985d2047c019812f032205f40a988230d121ab414d827301520b04148877d161232cc3f142e980660a7459881171a0e241409fc6ed097d00ce08f81170066241400088f1059a0c02019c6a90d5604bc1f086070d5a047c14d811700020a74338813f1cd6160c01988b511aa0c0c31140338c0e047c2e185ad022e1ab414d829d025e054c34d86751c6a18f4166862f0d1209cc05482c105221dd43be877b0f022c245b3803311b222644b78429033e0684174403381521a2413982c105221dec5b3877d161201040e4819f034200cc314413f823e045c000813f116a18f616686950b46232209fc12f0d12047c08b80010d5a0a6c13986a90d560f84303829d02a604fc46a8e35111a0c1405782930efa2c243148631858221aa314c88d015e2364659886a827f04bc0a3813f0d12047c08b86ad053609cc35486ab07c2181c14e81530cea0c0c3118e350c52226405782930eea1df43bd878116122d9c3188875059a0ba64a088570d2a1a4c4b784a30b5a095c68882b90f7e0ba2318c2c110e918a608f81170c520aec160862f8f521a52314c29d023e045c71a812f028e04fc356829b02a61a6c33a8033059a1e32019c68915f21dec5b3877d161209cc007877519b21e0401988a7110614ec01dc0cd0fd900ce2dc8273001e095c621863500660734433803f00760b3415c82e9869e0ba2311c11f022e0004356829b04e604bc0a989391a0624ac1e288708c0f047c14e8671121d047e08b811f06131ecc49d405580aa0c221c8c0550721163e02a858e8bf701545a142e980aa0ba2223c055088d058602a8160899b015426645f980aa274a2c3c055112906e602a81b88b0b01545fb457f80aa329a2b7c055147d158e02a8cb0890f015464843fb80aa0fea226c0550e0510ce02a87ba87e3015438743bf80aa1c421bec0550e350d7e02a87bc82f3015438b412580aa0d7a08fcd49023e05e40c4829d025e054c0c381251c6a0df46e788670152227a1bec999110a22a416084a709de0dee09482f3951a2f9214ace85133104961bd8906823f06241bd8907025e0d044548999015e0cfc47486a90d5605e40dd83e1053a047c3d58971110a0fdc4de411f83120dec54c89070d5a369c139812f02a60be41a088a9133202bc149877b16ce1df458487750f020cfc47486a90d5605e40dd83e10d8e0dd414e81170cea19c435d888505820efc1be811f0762160c4de85ad04ae1bb40e68449006a0a54294411f80aa0b04057886112e232641fb8b3500821c4c37f811f024a072442581a305e50efe16080af197e0154160827310c225641d88583137a16b412b84290f7e07340cf81a1007a0ae41a782e882f3232c6a4812f031605e41fe43ad82722f021bdccbb025d0c367358582853b1aa4355855d1a26045c097857d0c36001400386ef10360a7461a8b5919750a7609786ab0d52186c0028007022e157468986ef103618741448195130e3722097c6ab0d521ab4338855d1b4e0c34139812f06f60efc1d6861b1a2618740038005053a22fc46e839302be095c2c385cf0fc6306c1e2c68901520b042bf8292875b06241bd83ad0d561aa433885890b0a1b4c2e7842107890efe1d681890d561aa43388a4712f10eb6097830d022e1ecc0c486710d8a16141d683f512610eb602a837b0ce21b142c285cf0b5a0be409786ad1b4e0c3413981170f6619d434483ad10ae250449588bb12de0d0419f889911b202bc0af825710ea0a4c16087750ef62f143c08b67033e07343df803d059a2c7418443ad86f619c436285890d8e04bc08b87b30d561aa41d688bf116a232420d86ed019a1a541be851a875b0c341bd86710d8a16241cd86c70d5a369c08b87b30d561aa41d682f9077e24e46ed88711126158c1a4875d03a10efe17c8341067e219c44688a70582158c0af82570eba310a1d6c68907360be413980ef015e0eb41df87d50efe0a3c14984870582057c70d43bf894602bc23784ef01990eb6057868905f209cc34a82bb051e1df458487ed015e30c4438841b0a762cd408e851a86f7045c6a486710d5637242c483b112e2108409788cb0f6624ec0c48999061a26f471a86d31152) (ReplayFast.packedGroup 6 0x26f40ba88e901fa369c16581b1110a054c133822f10de2c4448382710cf623bc735802709220e944e2849f1386201c766449f89be0c0c2dd860515fa34d405088a90de612f21d2ce710daa190423f426782a6232c04289bd02ea23a44428a9b045303f46d38369138a1a841a789af0b7618144308959120e09cc34383030d1e08a43ba877b0f02277c66482df198a15a460a839f074a036c4544229920e0c0c343827305261bb40508aa90429021616581b10452171c5e0865d010907c646589bd02ea23a407e8da703e2241c13e887306d22714483827d05961b9c4e1833b14f507c64cc868504e605b4181829516e20d5a0bac2cb02ea2f04437867503e2270c37980e30dce27120f8c2cb173505d613282cb036201d45f488ef05720da440e826702ea15640f8808300fa021c0a886450b56127c24d872f04261ae2397c225067e270c379802c8e4f1ecc02689c4843f19e410f88ee8d6f1a1c35b471b8a1613f429446638cd6198c16f47179806242a35bc2730d6d179e13985e68e07151c2d888788d8b27044858925136623b435bc3031c4d1a3e73889c48c8326f4314c6ed1389177e1e685418962115c314434b83fe0d2a035c06b17661b8a17fc045110506f60de888285e3151c4d642ed8d5a1024367425b817218e210fc18b125d00fe01f825b043d085616586c50d1d083e4e3811707a6157407f41eb939a29bc2a040ff886a1c0a07ec2cb036238ea056c6bb060e0c7c4a98925003e22b2047cdc51c6220140c98b8080bf02b41d485df1779016e6548974803f0c9402d8325003e20f407f80fd011e253435b80e70c82017c03188f505e1023e0608065100a009c10a801d044a07ac20f808f00ed03fe00f883d064a32e417f813701fe039c4a6862113821bcc4e3401f803e109c46b894c803f007c192883d0e2d007e1b0801f064a0bb4107871a803f039c00f894c8e370c9441e80ff0e35007e060801f10091c6e060810f004e201238bc0c119e208920a1c8cf02861c4e16b869281a7045c06986cc82d305a461e4711832e24fa23bc50515f510ee444843b008a26744e28b3f00dd10ee49f843b067228ca21dc43b0e22271a21dc93f08ee10ea388c93f0e120b9c4e2470f97822f0c03b47098de6270223bc2d1067629b423b866110091c0e23f8dc28dff11fc36546ef8a121a9606684a08c97381466d8e908c0f0abc07145858f16267209ac13500ed136e2848526865f0dbc071423b8a0a32da044c999047624c404482c9065e265c6aa833b13360ede37982e6865f0ce46ff8dc51a1908ee4cc8997149e1be4066423789fa12fc4bc4199843201da096c4fd098a1342090c4bf0d9502263038999024224c4169812d13360cec197808904fa331c4af80270332051c0a68695017a08dc5538bc10936125c09985ab10a608ec1c44237865e0484498899905a61a4c52285d8811304b44cd8999024224c4169833b0702181c1978383011209b411b822e865f0cbc0908931133209644cb432f824224c4096899b0676266416986a5133a192c6cb812f1a76143c1c442fd8baa0b0e1ff869884b31bb4173412d932e1bcc4cc812105ce24c2090c9970d8e21ec3d9899d133214644608993132e16f430388df02c60cbc48b82fd04b2181442c86f909b6259c6c2875d0ed629bc1018207082615a40ef83a5076e0b0c0968127024216121dbc99713321ecc4ce887b0a321be426d834f04d609f44f582c90bb20eda26dc3ff149d0cbe4cb84db065e1b1e37a899a89b71ecc4ce89990c0e136c645889e89b703bc1b784da8d8b2f0409c85308d4b2eec71e469b8f02015206dc0db01be17e2347cbb90701192e4ce86071336045c0978ae11cca18f631384070a3918be09c883d15420e02314c5090941188e03f838885ab0cdc16a407f844a087403f8c7e8c0f188c4cd899905922a3c4a48999068a181a311cbf312620cdc4cc82d3184a2524303c18d18b90cae1b0832b058a20f41c04587827201da27cc1171d65037619e80dc89770b0443d449d8d3e27da232c2c11181038e28486e28023059c15e875b0a5e09cc3ba877b0f022d9c3b789df043e080c1038d27082600440ef858700f60d4c2b180e305bd110e49887b3133a1f9c187831117b2237c0d2889e84d30c94134838102722ab2218c08300ed10a622c84fb13910fde3f6893e87eb02841fb430184fa19f2174c07d03a5090e1d5879d06bd04be3538ade812b310c43d40138066004c2fa80010d961be423f4013857600cc09780450f660ba4121899d10b2251c46f804d061e057c6278967087e11042218c430eba1dac4e68aef040e0a2c00980a1012a102444f805715561c9472a829a84871ecc180843d000208044ba844108fe10d428f86cb0d22186c30a857b04862532180c4b5087a1be458c847f09f2147c285858a85d30aec019800105d20c04214881f0eca0fd458c8201079a1c8c2968937055a364a1fac12f008a237c0af86f918860fd2214c2bb060204bc000864f0c5a1be42c943f592ce0c361ff8b3886030ba409780450f662674476830f02be1be414e820108fe10d44ab8975012610c2174c0450f6601344ce88cf0ba20a7637c8191886a1a42097c7b304ba096402688ec806700cc498811f896a025a019c8f1023e21c4627892b0066187446a8bd112720fdc24e411f91e2)) (q (ReplayFast.packedGroup 6 0x27140058e8102ed002e00c817500160e944e1400b854a000e00c88cb000606bc0ba8399010a0da411582cb157e002a00cc8cb000605d41cc8085110a00644cc801b05960da41c082cb06d226f400e833f13862f84010c6f30a1100760d581af11d20b2c1b48def137a241c5f083870a5a27ec07588a903ca02846d3834d0d6e1a9c4d78a7d03160f046e486430bd6162200dc8cb010a0e640ba8003059607c44e1801b067e085422f8b9a803706bc00c81f11386191c4de8999120e0b2c44288e90036117c00e834113f60dfa00ec8e90032266448381ab110a22a405080211b4e007435b867708b226bc40e865d1b922892010c2830d5a0ca42c8401d91d2241c4548885014206ac0d78da703ee1adc4d78001003226640d581af05962ec400e80210d9617cc7664021800237240b7867d0af210c40ed401d8002073c6f783c10caa3b3436585710569006e0d782cb042a11fc005858706820ca41598bc11152369c05086b703aa26bc00086cb1b92116433e85710af2076a00cc019137a1a3c00c89c3035e0da44de82cb070e1bcc2c3401988ba06bc165801906d21a9c53e800b182a22cc3218401080e14745434019835e0adc16586410017123c03b400382ea02144658003120e006414a800b00960da41b08da7003600744d7802112e2174c114402191960e640ba82cb010a000c00c8999120e0a5454c800b00962f04442801b069e0da41b08da7003a26bc01088e900f2012401c4021830a0ba40104039920e09cc4e2886112b20c0c3208293042a1dd43be83410f0222a402a8053074600e43864049919602141cc81750006241c00c8999052a2a64005804b110a006c4de85b509520d3c1b483611b4e00744d789c50c6a1a841398bc100f2003c165886112b2054c0e9808300fa021c01088e902d6056c3208215068222a402a87850f061f3c42286d90a4614a402484df0cd22c3a024c7ff0cde165422884530e0e069c3f0806d0a49008619f8e40803b26f448386b711d20cfc320821480370da473c400b8006006454c8907052a2664465817505960e6404286790cea19ec141828511de383c3ac85ad009225c40968bc10042175c32e8589137a002c0ff801b1b9200745538629042900761a08387027a03a428884dc803726f40c089c28017232c1cc817505960a144778759010a000c483801913320a541418da71c1e0124442897109522a642d6812d178200842eb86790cba16242fa81d30036007401a855d0016003c430895911d218744e1869f060e07644fa86c114ce20fc41a866908a62c243fd8173019601dc0a0811d0b2a0dfc31682130491076627684f5115204dc19e811883070c0c0b6846a825b0a0c6d388ef04e20b2c24f8be917f226bc47481530a8e0e84181846a8043137c442899905960a54024897109520a1447787591c1e0a0c6d386790042270c34f83070bae19740e98589006a17d436088410e3a366c065402185960a5402483cd12e223bc70785ad050a1d641418da70cf609c44cc83870042131409684a10a560e3460a813d093e2fe44d781530a8e0e84235404991de0a0c6d3821f009226bc0e989bd03061adc4744021842a143c28684fd097e0cfc36484a1181623a41e68e37135e1adc4de40198006232c0ba82cb0732021444280211386076400c804b050a23bc3ac8267070e145c09e847e80970b2c15c4019859622140ec89070032012c0e982b90cf60a144778e6b004e334a00cc2cb138601e422e888510c225644b8855b135e151c34385b11c760ae46d382710cf623bc5f48bf9004e00ac47481531872099c181849909be0e1c7668e9d157204742ee80a1138a0a4c23580190efa0e7c1ad835d0e9610742b7455b85960ae424fc2cb11de19745fc448f82720e1a0ecc9c3120e117c0ec4019814209cc2a3868702da16c414980190d361dd222fc3690c8107661b08da717820b2c10a813906820cfc45488e9014207540e981d9137a1adc4d780010afa1bfa0eac47f010e117a010c003119605d41cc81d50041117e258851a854b1ba44e241d586d207c2010c1d511d20b2c15c86750cf623bc0c181d3003a0084133848f054a126437486e313890a96287838683e33a044e241d583fe0b2c71d89bd03031aec379868f06d20e1c1c081370699000e54d800282ef270c19d8214800705d413e88cb05960e640e98003054a07c46168daa800705d44658399010a000c16581d504fa05dc71d822f06ce06044ad83390bae2fc40fd82a5085a115c05e442d8ab63a1c33e43a595360d8a1ccc8cb177205d20f8cc7108bd05d649d87271109021644280850e4e24ea0b2c47f096210b2042c9bd119606c41658175102a25c40428165135e18940f88bb908ae0e947668627084622e4133848b05721c3c24d836906ce19142d585590732009c5fc43a597720b2c0d8885311de0e94133802b1c5d0e9616586c9074a2a9c4e2426791de20bc0138e0284530b2c5e08bb91745059646589bd02ea03f40d88085135e07c4133822904fa21cc22f836306d20d9c05c816508ae15640a8872b0be207ea114c17511d202144d780fd1b4e0b2c0d88885120e09cc0b6822910de2c4433a867b11de171c4e1849f1ce2271476984911c7e0d343e645c7859626bc483816d045221bc33a86cb074a3b3440389c484cf232c04289af03e2) (q (ReplayFast.packedGroup 6 0x1bcc455408791520dd4679808715c21b4c36688ad027e38ca043c2e706ea33cc0438ab30dda22b2043c1bb05ae19941ba8cf303e2109c28e873706ed008645482d71146223c13980211156247411488ad022e1a540668a3b018608c451686cf1cca021c30c87df113908c617c833f05b200e2115c33f007108a616b821f8dda09ba010c6e7004107de21a8694804322b416b87f1004202120f8cde30cc220220a1c6cf0e9e3a6200dc1bb0036261c001401b85962a9c21d890b03e222b44e08215037626cc2a386870b5e006c0a18a3b16ca045c4ce89d50d9a0e845be41f185962a9c10a8a710c810796050852083b71c5c4d941d988a611442fc4175846235a2036c175012a01b449d89710682076c1ed406d83ca07640ba8095007207dc0f8892b127201b42608097126a38b43fc877f06b23b4448641f18a2e00e41a0873303e2056c14d830304e61a54260896b05b225ba0fbc039059a087a0f8caa30d561aa428b83410da61f0c0fb80b503e21f8a10fc289125624e40198935043e0be419a890d04e60b643e1421f851200cc49a816d1256130449c85171da228bc3e1890d0ce6151c2d783031a4507960ba8095043e07941668478843f05d449d8e89120d07660ba8517012a0aec0ec81e51276241c1a08b551c7a353405b8df683cb1a54260892b068207920ecc175012a07640dd847b03a50766144801903b224ac53888ba83b30aec2608694839f1bb41ed4175812a259c0ba8999011223f443d8de708c905d64cb8095007205d44b3879f133105d64988341043e264c04488fd1c5a1fe43bf876506b2245c0e788c1054e067c7488998812b05d40e788c103b224c41a08999012a087e000815b1a8a084c1f740958072265c0448a9711fa0d0404a877b15f20a6c3568733084a399425c86270bc61bb42c2409584ae057c5b3809484271aa460c41d9839e230404484bb11f9073e4cc8a71126105d60e782bb03b205d451d8c1503a70a240d8cc53110905d61a081b10f82145c0e9817512161bb448241d38682079428b821303a62e5a109c0b7053d074e1a081e50576074c5aa829e83a70f4c1a081e5057619d450d8315053e074c4c58e3c83b3073c15d8a3b1275073e0e7834110e200e40e781d906820d1c4788335121a09cc17c8213127210d404b893505b20d64418877b116a2d9c0e84213868224ea0ecc341068e0cd448682f9127623c40ec811f1269076649c827305b2134c3f888b4839f07640e781e58a2e056c3698aa30d52079431341d38002286c28b8d45016e096c1098581140e0a04415417582ea074a109c5170c7232f45718e63092107de28b815b0da613ac55141f1800e0796211832c839f07640e781db8f8219020ecc1cf0a2e24e43768dac83ab05b42b441cf8362073c51741d3816e12444178e17140d073e28b800102e610d449d41b18a2e03bc09b856505da1aa435581b1000e162c0028435103906c628b86d316ae10ac0d5cbfd0a51069e66185f8831719c42ab86cd1cca189a0c2c4bd0a35060622b84b1091905de1f2842882eb02dc3158e6b172905ce2b286d30ce61aa4692848a82df118c410416b896e146a0adc0010d9d055e00087f482830bd41c0413d88ae1632096c5130d9502ce0cf8c05036101b6260834280970b342e18a188073239c01c804b0de623aa025c04b11aa00e437c88e680b30cec71487d113be1c0c51081530bea294c663404b80b2012c468866711d1016602588d1067623a4169812d007221ac09e88af00da23642558141016e02cc46f87eb05020a840a9805911cd0506435803911d2012c468813d115e01b446c84ab06760b4c09682a3170219d40a98aa30d9a08ec46f805919d504f619d8665173a1faa036c8e900962bcc468404b91d20b3464a88e9009622bc3f6812d11c621ac6b184b511bd012e47487ed09460b341ba8ca5025a238c343803910d606ec60a87190baa239c44688d311b2110409480a104e60c1403688ed1b66045c55c8aa7051e148c025877d0d961fa426f8534825b23a400080390fda239c6a786ed11d903ae000833b19120d8a01cc8e90072354c16688e8809310d43f6403991ce00e446a86f511d500e6075855d11d223543d9886b04c6237c21a8695009222bc08b85650dfe00e416488d081d723a446a87b311da098c46f843511c603a610080cb8f220f3404fc4570ddd021e5598e670c7a28b2042c3690dc61b9433a86af0c86091415c40838a021aac22c8c4680fb140456a404b807222bc02588e30d0e23a42fa82f910d6012446a832906820b5c469888d04e602840368db30d260a3c2ea877b11b2277c5108ebb11bd01b616b86950b46239a025c8e9123a235443580498f661464476403991c623a436485f505f2012403680390ef62d9c4ef804b06ea01f41cd8ca50b92317c19688de80fb0dd43bd89df11ca3292025c8e9179a238c343804a80db01245e688e30d0e23a4364809f111a234c1a088d50a5e1dec5b389df0097235447185f510d6098c46f87c311b216fc6c2856719d615140ab404991c61b242fa82f90f8a1fe43bf8039013e22344698341162e235201ccbcd0072369c39988d5057a0a2c050886a8073238c5e686870c620a3200ec3ff1101002e185869f0cfe159c3f787f90fe61e043b8883b05c2081407986c08007232c0ba80190006) (ReplayFast.packedGroup 6 0xdde0ff837680db07fc036418b83fe062a04ac1ff0129021e043803883b707fc0ed4143828600e225dc62f0071007e00f8038802707fc00944ad83fe1b1216ac2d50071127e5f38038891f13e401c426984d200e2246c7510071034e069803886570cac01c4489920600e20f7c1ef0071121e3a38038841307fc10442c7858e00e21f0c1ff07c111ee612803888f31d3c01c44658cae00e2063c1ff018d07460ff81d0821b07fc08640d181a200e2072c0e50071072e0e58038834b069401c446183fe36fa22fcab50071070e0e1803888b707fc3a040c1818200e2220c811007110e663a8038802f07fc00b4429995e00e21b6ccad0071063e0c78038869307fc681433f907a00e219ecc0f00710cde5ed803886672cc401c433186da00e20f6c1ed007107a60f480388417082c01c426184c200e217fc619007109b630b803884cb07fc313406380c600e212ac349007108a61328038832b07fc0ca422583fe09b20fdc1ff03f50886110803880cb019401c421d8c4200e20dec21d007106761128038831b187401c4183866600e20b8c18d0071054e19e803882930cc401c40fd866e00e206ec9bf01ba018437489c080c3265c4df80dd137a018416986931b2e128c0a484ed06d234640a082f9066e00e407e89ad01fe1e3207ec5ad001223242cc8dc71d6d03761a689bc818b0d8471d83230281030e01e8254801300244de407f848e190a030c1bd1271016625884da8013002449c82f50a32220a004c88300122d1c4d6400980c224141738059137e1574030890504520024453880b06ea231403f896f1c521f444ef87031442054c2fa8bab007229744b683370c4501fe4628a4480b3018448282290012229c40588c505ce0164522896e80c308a406e8b47135a018406189bf00fe10a2061cb47135a018411480dd0152231406189cb16ca25ba061c0dd063e2d1c4d68061045202a41ba895510be1f543bf86e913821fc406185470a422bb452e817080c303146d3822901ba231417e896f095202a41d08183137e13d423787d113be067401c806101f9060e054807f16a61cca062c22901ba231417e896f095202a44aa885f018a00e44c389ad074205744df833f04290576344869f09ea11bc3ea87cf0efe20ec0ae85e6818b037418282730452231417e896f030626fc06680c4830708a406e80a9088224740c189ac81bb08a405488c5114e0bfc17e88c50872369c4b78229168e1fc406e89ad0072060e2a383a10b62060a17fc2ff018629c44e086e9137d0bfe17f8a71137d0c9635584ac85ff35f46d3822901521a2446284ed060e127437489c1130e2eac4094229918e265a062c69f0d06003c46282290d3226b45d585ad0b9605b41d08547018a060c23084631b8d0026462833914da2e7400442a3854600e20aec15d0ac21af2175c2ff127226f4441898705fe232416088c9137a24e417589bf0882220a175c0af1106313c4b784a9008207662998d36833b2314132832504d21ba470e89c082e305b401c815d1b4e0c94175415d8f9e20ec3e5815d02e21a24007869f04e61af441085fd0c1a076203fc045127201fc17c831b060a122401c8da70d5a19643a784d5033901fe0228939088226b44de87d113be1f543bf868901420b34650845b0e3224742ea8da712de179c510815302da17d401c8a5d067e2e6c03f8cae88b70a244648bd505820a2a220c9bd086200e418d84410252313c4c3896f15962322220c03b137910c60008920885338a4654896e87df0d0471a86cd0d521aac68543e38252150a1e0c4b5132d086e10d803887470e5444340ad8d7602b45c94111822200e214cc33f07460a6401c4111897a04421d9c08911f90e9631b803887470be419f8a0100710e660518d1108e21c2c2738486872b0d6c4428395059a1a54441865107310e7e19f874f07650e56438839511050e663768888868b0d1401c43958df20d6a1c6c3cf0b550dfe288852686b72214066803b10e21ecc08b88890c0e1a521abc2c90f190d360668a4e86870d5c4f0835885b30c0c16c418384e6060a19ac1930b8a2c0a18ac55106010c2e22b883885eb27043d9893885d313f425f8c0a856f265c2e08966856b03343c8417d82fa00e2159c007000a0e52156c7c31ce90a96022887e8547000452d429f809a21a2149c54d0bc10a3e23f8b050a1228541f1851e850b027c483426786520f6a131c54f034236ea04fc09f1209096e066869084530b5c6c4409f8452033404f405d80ba00e2124cc670071027e04f890b0f661fb44784229813e1bb4485413f81ba00e208dc5510235027e436813f0fda027a09fc0cd120a027c32886f3121103fe24c8084813f23c409f822907a623c402288fd120a1a4407f85c3079a1be404f40ff91e2360c11488f11202241437a80fe827f12d409f88fc8477142c27d806a81ff157448483d3007623c43d9811710da011407f88fc84630c9401c42298452220447b42298fda23c448282290dea2422114c695055e08a43f688f10f6621b402288fd0d2a242c22b82ad0b2d08a63f688f10f66045c436804511fa23dc48582290c86091c371852d075e23ec2898b0484531fb447887b30d2a242c157826a83e717d430281f18cb200e209fc04510d9021e33d867308b60bbc2f68ce903e63b040024021915200841738021010e))))) (q (q (q (ReplayFast.packedGroup 6 0x371462b86611001065e00987b31b3e22d20aec15d116a1ecc14f801282bb232c0b8833b076e23320a9c5410025053622b84b31c950526122822e827f00244664137916a011443441118efe179a069c3fb0ed102de61784bf09fa34540e086cc815b0fbc1a0832519d900ae5e9802b1d4901f6348857b00f900ae25e80c1029204447218397016a018c2328493026a00ac10d408f85fe0fe2046c153004101b627e837e803f0c3c18d806d0041004e00989c70e12007a00cc6f302e1004e4448013011e006446782cf0f72242c05b8021014202340698197127e08ac00d408d815a26cc009808f0032233c16787b902e2007c48586f90d6e0232069c0130aed02de009808f0032233c0b8801f14e202da056c013119e2d1c320801e811b10dc49f405b897a008200fc013119e023c485896110ca007c492805b138e02b400c8b47059e07dc17e817107d226cc4ce89750fe216bc1d08889086202a4254813f02ba008202dc9c50026233c02d893f1112023c4858c150042028410a822b0596007c4928273168e07dc3f88a970959016e00988cf011e016a00fc013119e023c00f8719127e016e00c82cf073d007e4e383e9138e004c467808f12160b2c44481710d1e2d1c11481f705fa26cc4ce822312e9004e4e2805b1382004c4e386f5019a0fda009c9c100b6007c047890b022e023449f8197053a10d42b286ff0026060c2fa821d05fe26cc492894d162e1724041408d859a08ac34a82490a1e1b3a02dc01f0c8200244e089c70df224fc115803901a611e200fc01f057a0084107893f13821bcc4e38341022e053436686cf00b611dc30a89b2803f083c49f801f059a271200fc08f1216222410782bd00420bd44ce80a9127e04dc00f8341071e0e0c1c483611782020404681aa803f270412b808f12160b040af89c70e861a3c00f877b16ce277c62181db12e90bd64e0893f029a012434742bd9112083c15e893e83b70ffc59c869903b6172215ec4711389083e047890b06ea0af44e282f507d21be44e38889032e10d400989b3041e25d43e181db07961fe4492877f1da22ca4050802088f3016c4d944719382023c4858ca907ea25d2009c0011382023c48586ff0d2a1a443c8818d111216b4009446d859a1f2221dc31f0d0613d4057839c80b726744e28711011e242c4448d6300b5109e12b815f0c1507e609b8020811f023c5a589c4816f1be449f408f9692271404780ef0e12199c4e3408f938a0b4c05e843b119e27040108339011e26cc0b18605084e02dc4ce81f90012271a0fcc0931b5a32a426f81f912e90a366d3816705190b0e19f838484a309440d442698502247a0e5c0b9004a387a074c55100020d8c4be8300804322a401081cb113e03a44558269115a1a5443380450ca2224a134c021043e229a0e5c0211475048e2e482c281d3008434a80090199008643382cd1126011444f826905760b2423884350d2216b404f802101d2228c416846d02460a3c44c4123914e0084445825d0a7e3614448875d03962734537812281d3219c1668893008a227c1348471086a03a2238ccfd112511b644988a70dea22aa134c8ad0f660b34449402180420b5c236402188da00841374229845209a2010c471114e008444884790e3222aa23cc6f3114d11c64c3846d91261ecc456851910cd111e2b38ec3074b16ec45d417d82fa0e9221cc39b08d910de38c8924803f0a2c5b4815f003e2492111c60f07421a04054816d086e088c336866917c634d221bc16d0c1e1f543e8877f13be15b469a44318152151c1d0816d0c1e11ac3368778884f37fc456434582be0d121bdc16705820dea1f6c73b08050d16094831b0a8503fe0228394810b221c022899a80c30184157826e80c30f34377867301c5002637486f70de624e44e08345059a00243c680ff0d29002649c82cd132e1aec0308905001226b45ea83ed102e021429188830a8e003c276868912aa05c425380a90582358c5bc8a8d074e1ff439d87e50c9631146d38307093a10dc5d085fd08a210e4223847d114d0fb635d806112720b34482817111061f2475843458de61bdc57542f1910208041784171801223220a6c45d00da070a04dc453013611c205ec0bd069a220c1ca8dc0817b02f4169869302e20d3451e808901fa11ec1f6814d084e0b5637380dc829b1bb40a64171817a0b4c07e847b147a02241f6834d0d2605c41a289b3091e2704379842682e30d3451e81710d761bcc06e4171817a0b4c522834d07da28f404480fd08f61a4c16a8171012602fc1a288cf12ea010464b4345817a03f43eb42d589be13b46d6842682e30b5405ec171017a24e20b8ca3d0862022205ec3ed147a0d345b5834518ba05c405e43ed87da0b4c07e8e44854b0a944c943ed87da28f404443ed87da10c602285cd06990fb61a68939068a35ea053c3a9014e0fb21a2c345108508fe35785e5143a19ec6bf423985fe203a10dc23f0472086a152c2a51269109e44381591b61108e3548478873f07dc0cb43678846109c24540bf937a26fc14480bf1382220c0228939169a0cec55340bf937a02fc4df414d937a02fe36a82f505121ecc5a6839f114e0cec1f7827d1bfe1fb462e8da5046605345e083670266125c1c4867d01021b0c05f439f88ba1b5467282f4807310c401c41ff873e00e20b9c1ff02e5) (ReplayFast.packedGroup 6 0x1a0c0508b850ef62d9c139801507361ecc009804d03760114030808505120eec1d789ad17aa25bc235803f0a92032a06bc0ef0f66004c37a84070bba092403b80790196369c70285ef0211032e09380a10d060afc3d98013009a0214139869f170a1dd43be89cf0f021d2c3c7883b0196035c06f8af709d2107206fc4f70831035e1a980d68197093c1a88378802b01140308015171e011403086f7096102763d9806b834a004a00ac6f70f66004c00a81a51b4d00563d980131406011403084350d2216b437a895501261a0c15f804d037602141448b850efa1dec3a589df00d625bc100801d05e226b45ea87c50a7a15ac30685fd089e122c26f84bd0042049c07c80fb01be0054121406b8f66004c022806100d6060419684fb0a0e0fe2035c3d3008a177c0304025857e1ecc009804d008a018404289c310c625744df825d004a04ec4d886f902ce16f421a806b013a024c599877d0ef62d9c4ef8cab1b0a073468e8cc512e600f43e185471be2068c0d0856b0c060eac6af82430f3209dc22a837d01c21ca204ec045171e0182035c9c30f6626fc04282bf0026013401289b10df2011403084350b7a059c09d839b00d602744b981ab1b0902761cd87b3002601340228061086a1a440b380850f860ebc1f58547049215ac3fc877f166602840108135030900964e189bf0f66011403080250df20ed40098435019500964e189bf008a018401286f9086a2e3a012c1c3138601140308025040225ca012c04500c226fc3d98013009a0a2437c84bd0a0e13ec010809d181a0fd42a9826d0049070e4e18045065a01820c1c50b002504b633b84810b11023e02280610d4e023c3d98d75011e14040968da70306326a096c5f5072a0afc3d98013009a023c280808504e6070c010812d0d0e2b3429781670eea1df43bd87811612277c11d853b0df225bc3e189bc84771164285812b09ba1b8c4de80d5069e198c761412d831a1ecc0098c17135e1be4095c4350475023e04783f9043a04b2047c29d011e008404282ff0f66004c37f812b0df21b2c26f8883057e01344de81bb110602844aa8da704e6177435d8289096a28ec34885ad05ea0f4c3e1820105e20ad45ea846b0d0e0a34566877d08221d2c30980f9101a037c22642f583760a244b78543126e2f5215ac9bd135a24a44b7429d830603041fc82ff03e10306289849e811f121c22f808e810b0a74042830f05f20c4401082fb0626248c36682ff043a0fe42828ab2810b0c44010837517a60c4c187808505ea030415a877713850bd61898085062200846e984bc856b02d4412429f81f203ec02980da82830b140a0822e84131aac56f410b92760114442404b809626f417a85b7076a15443cb810b08b21ac40bb867d02962b8c2f4410b85ea26f42db87970216051c2ae85c11d4506561168cce821706ec08582f5137a16dc03887970c3e0654013814c821726f417a85b70dd503fe07f806180c22662071c52d0025018608580e3056a038c3d9801302160c3403041a58d660cba071c3b30216038c4cc8997053e264c71687f90efe05b45418375088616bc3028209128e0dbc4b383ff034a2a4443d88c105fa097a1b7c0e3132e0a7c4c98e2d0ff21d940b689970f66004c43d8d8500990a7e07189931332265c302837504121ecc0098947034a0ecc221810b003a259c2dd887b009a0fd412fc021002210245558da6834b1b1c4cb40e390f6264c3d9801306ea266428c80bd013e097c4cb829f152e110c12e81670dea1be44cd86a7034a008409382fd139e1e3c1bc834f01c50db61b7801285fb0a24188821b166509e6341800f0d3e09cc66c4095814202a404a8020837f0284081414582c6152c0f082791a0205140df8202823726f4501893b01fa1aec379868f09760db208cc1190041012e025811b05c626ba175c5ff1c21046e0258e750376205c236811a856f00244df41d787fe3b1208dc04b053a24e42de89348097012c14e85ad02360bac16f81d705fa096c15b809f05a6126c34b42b785d60024025811b05d60adc14e85ad073e1704651439f815a26fa1c7ccbb08890bae17a811b85d616b41e7811b01ea350a1bfc289069300cc34942eb853a16dc49c8349059a3342056c55d015a0bac01043258efa2c2444281d3094e100a025c32500960d262db89bc852f0a1462981e480970c9402585ad137a16f44d783b5079e046a0a5c14b1c7e0a5c20a432386462bfa192c5ad0096130434842fd92721704495404b85be0bd473a829d05fa012c49c42fd9cea0b7c17a829d0b82012c495426d84da123217ac9710b8226f216fc1bb0b7239844b742dd99da26fa15ec50500410ac62818020853b1ecc00942598a0e2b920c0c6af0c76164a02ec3b900b9016e04980a100b60602124c3710561079e042893c830b10d40c240d385ba0b7c0f380df01a508fe284801280d713ec28586b100d508de33f84f30c1a1b02114c8d70041086e05180a111f9083e0f081e30bf107de157838483d715242ff856683b711fc11b41ab83d61d720aec4fd097e30c209bc253069224e2097c2c9025e230409b815d0356004c0ed8aa71199076e1db8170835709640b841978dce05c2097c197025e0a7c45a412f832e02f40ae82d31b2e06ac0ed88cd025e2b847338485090608fc13241db9b2e002421a41ab82ba)) (q (ReplayFast.packedGroup 6 0x24d42e7810d11e20dfc49e8035126a051c49c41c3806a24d42e1810d11e20dfc49e89390de6096a01ac03510e103660e680a7847e004a01ac0cd116a04344788167127216f4344892710aa02a46b182c1125600d43008603127a07cc0e1890d04e60a443ba80a707fe007434a8547177a087c3fd86890b3e03640ba421f847e045c1578200814f033445a810d11e2059c34480a9058200d449c8601127a07cc486827305221df44f981c31ac616f44938855094e330c5bc80a70bf6157c66b86490ca500d608688f1019a22d46b1892b02ce00d449e81c30f8a1e7a0e1c2c101521a243fc87f70efe27cc148813504e6243464d84df1582129c05b810304d500d60e1839b021a033447888b51ac624ac49c86f307fe0b0405481670b7a1a2410f87c51d8617241e785450cd60fcc2d38291006a324a10fc10d019a22d449c88f102ce1bcc35d82c101521fe43bf828b17a61b9c03541c3821a033445a89390b7a23c40b382c101521a2469387f90fee1dfc4f98291051619b435f8474819b21c4167810d11e202a4066821f1271033616780cd126a24e411686f3127a1a543dc849908ba0434478811712720804009807f06da070c4598401080e243436586cd01de1adc12a422d859e09ba066c22d0ba20334544422d909e174410bc10d0691069649e81478de60c32086c28706ae0a1c43880bd127224d4302880b116a043409b8147042e24ac34681a4842f0a1c3cf4147850e335c49c8935017a0a1c40588b5028e33cc49e8137021a181443886f3034b09b43b94147850e21c405e89391af6024c1648c5d04ee24d41f382170ab208cc0a388b50f9216f449584a900821e841d087f70f6a27cc1ee80c50792113c2d58301048e0694745822c850f1bc41a6828d050e11744278c6f1aa2293c000828f19f600a432a849900ff004c03f8200853b08fc352428f800233cc0ad8e6504260af4618428d850e21c449584a9017a24e449a86050d0a0e8451087f90fee1dfc4f9828f05920a3413780c508de272c379866d09be24f47058dac851f06ec2ec89ea851b21c40518093127222d4164826f0de624f46798bd705510a1e5278dd5019909de6378c5c84db0aec137410f824e377422d815f14e503be077851c80cf03bc0334021821e008208ac1150041044e089802084ab0954010426b89720082131c4c30041097e27f802080c7018c0104107820e008205ac0b5004104ce099802084bb145c0104253864e0082127c347004109261a0802084870ce4010406580ca008211dc5150041039e073802082030404010422d8daa0dca108c6d50a55082636a864480271b7c00942018dc6004a0f7c6e1002507463728012839b18ec00941c586d6004a0e1c371002506fe31f801283730d9400941ab86d2004a0d2c6db002506563588012830b1abc00941818d66004a0bac6690371002e307800a82e7056c0b941438d0e33fa09dc6870739017e342805e826b00441aa402b88b600aa098c287091104ae183849c824f00440e8412584e60b62084c6a305d5041618d842681c30e2c12140df8d0e0a3206cc68b04c5035e11581428197117417640c58d0a11ca05cceb102e1029619e8024813b0b040df408f858a0312042c28703dd01f62a8833480b712a4270405980220292026c4fd0411012e2ae82dc807f02e4155402580c224c200ac0110b520e54008c045057e01843d98013009a005404786a704a6009437f8011163218541fc80cb0a160f440bb84590d4e159423f815f137a012c4b8804107ea310c0108763020204143da85270e361244251843880231ecc0098015008a018435380250dfe17d4026808f04a6021401f805912b226bc2de805b0042004418b405b807e1ecc009804d00b2009400a804500c2023c1fa897107ca0a3a02cc03f002a00943d98013008a0184047804d02be10d402c805b0ef62d9c6c2828f12d5016e15f87b3002601340128015008a0184047805b1651016600a87b30026023c15f804d008a018402c877b037e14bc18b802080b31a1c15f87b3002601340128015008a018421a86910b5a1a9c37f85f5011e094c0af808516ce1dbc4ef8d1d038a361457784131bb2349c680822d0ae500fe3d98013002a011403086a7004a1bfc2fa82bf009a023c129815f0d7602144aa89ad137a1a1c21a86910b5a097c0df877b0df62d9c3b789df109207145778dd91a020652012c04500c2005401285170f66004c37c8a87007e30844de84b500f900fe012804500c200547688da70a2e1ecc0098a870df203bc3d98013002a023c1bb85f512aa1ecc009804d002a023c129804500c20214676801107960ab44de402582620afc3d98013009a005404782530d4e0114030808505120dd40108345037e1be44e7878f06f20d3c4b7803f004a0b6c1a586cf0d9a399437085010bc60fe201fc2011379009615f87b300260054047804d04a60114030896f069e06fc3bd89df16ce1dd43fd885f12aa02840af8013001e26b44de86870f8609ac26082f10f8a16cc31681750c2217fc2ca8d1d018615ac09281a10486357c06c82771881005601286f7004a280c00a87b3002601140308435019600fc01084bd00b20fe420d821080b312f40098249026a016201fc04500c21ecc00980cb086a1a442d686f501ae027401f8da681971ac4095403f857e) (ReplayFast.packedGroup 6 0x47c03789c3022e1bfc0b280a70bc604da0b2c11702c907f60ca818507f1047e0fe811f041907f60fe8284843f026439641f580560094022835b03e9085e01581fd1d2a0a12106c35b110d07f60088e7283eb00ac22e80451ce6079a00ec013102e39d42de801d137906be12786ce816b004c73a83a502e1004e05a8012828f0b2c0a381ab0596161c0d78bdf0311004e4d7803b002507ce0fc81b904a60e0a0c1c1b904a60bba077c08d059a03ba05ac183016a26c20f8c2cd0701004e49a801303e224020c1c0131202060c49a81f1802221fa0e2c1ab022e01ac03982cb0a62006c0df81c398120e020e0c7ed093201ca0dec1b903dd069604a820c832308f41f6403384d600ca0c6c3ff0fd9062611f8072830706244d782cd030609ba0c4c11700e607f44d741838dda26b20b9c18300e5008616383ad0041057619d81428027004c4d741479772043a0a1c1ab028103be1638133067e1682010c381070609842c34013802626c401080b58de626b2040c37701dd019e2948bfb0229008603382e71269004e033893505ce050c0338935067626b416980bd0dda045c34a8adf0d9a39941bb865b01de02d42f285e3002607bc0458133071212540408bfb0cfa00841408e068287019c6cf893480cf26bc16489af06ea28ec1524023844206f4011806682770614100403f807e37aa09ac23f040104c613e811e824f26f44d785bb12e1047e0088284821f06ac1c340838962020a083c9cf020d0436420883b0efe041e3f9814280c3011403040d982da2efa066c3cd02a502d613f81b90645025e0dc82008117071403b407383560802035c1ab03dd01666d38303050900d653082a1004e33ea019c2490da500ae49d80298066009402c8029166e03344958029005600cc01280b500e60b9449a85f7127200d449e86010126022c03588f100b2025c09d40b5805201640198b8f0049022e0148059006600945c7803500d623c45e98dcd05f200a401580590066009404580b50916206c11d82b1020e07d4618408b8ce60be46e68bd308b604c405a8396805300cc012802900561f0a014c08b006a24f40198025127200a42108c310de613ea014c08b00b200cc01280d900520ef45348c3081b303641e3841b127200d449e80590de61b9c11f851e8203059c5628d2681b300ac02c87908117022c0158035127a24e437386f301b1033601580330f86009204bc167012d022e01a893d011624e204bc8311169022e3738184805700ac49a8035127a00cc0128939012e173c1e686f30dce022a05bc62d0c6a06041b681ee812f24e40198025006a112a015c059012e2a4449c8035127a1b9c49c8035127a180403588f1116a1f143fc877f02ce025c2d780590066009418c86f30d2a00ac15d8acd0a6e0a2c1388b7f121a024c1b6887109be06040f780a1092609041f582ef05ee040428d4097927200d449e855d0066009406685d90631022e22b829c80b300cc25a8024806b00cc01284b5006a01ac4788033004a025c02c8934806b00cc0128035021a0642041c45706ce022a01ac083126a01ac47880350066009449c85cb0b9222d46ee892b02ce21c408780b70382087428084591ad610d461782f907c60952087c68707ea1bb4093825d086a05ca05bc033004a21c403588f1010624d42e588b502ce17244958ddd0b5a1a1c49c810d086a11fc37f80b70ce604d4245877b07362d9c4ef8c430c9a349a086cdd50069020e03588f10b860dfa035c033147a009201ac033004a28f4019802511e2047c0198025019a377401a892b10e222d408b8939126a1a1c0b3806b05f2049c12a83e30dfe10d404181c080d700cc01280cd116a045c49c856509a601aa01ac0cd116a00cc01287c309822ce45278935006a23c2066c0331d760092035c1170066009461782390d99016601a8715116900d6019802510e2016425a803480b300cc01281bb1bba059c3438547127216bc21a847f00b238b40b987f90efe04d202cc033004a11fc21a806b016e070417c86cb0ce6348a01ac871037637740b38547127216bc26986ed022e01ac0e086cb00b200d2035c033004a140422c8c2f05f2348a01ac9390dda045c0198025037637740b3800f0a8e16bc49388550d9607c436684df04ba203c48680df05f204a42ee82730eea1df43bd846b159a1fec3a58b670c061934324859501f2339c0d080da806724e401a8935006606944954033819a04344788ddd00d619c401a8935019a22d408688f10d1224e40198871021e049c1bf85710d9900ce019893d0012070c1e983cd00d619dc49c86e7053904de11f807e806700d449a806b0aa619c406688b5021a23c401982a3031a1a5417c82550d96128c05784df03120572035c035126a04340358033026e09ba093c15f024e1d8409a4137821a23c40668ddd028e24ac49c810d019a22d447881f3026e057c10b8c4310e1085e06688b5021a23c40f9815f028e24ac252806b006a24d400086890eba27344eb8af9121a0a0c33e844f10e21a24587813509be056a0f9c1471256129408688f100d600d449a80cd116a0a8c17c8255015e13bc0c4c23d0e760622035c93d028e24ac49c80cd116a0434478884f10e23774054804109521b9c69b8871021a23c405480cd1bba27345b4806b121906960d28035126a173c10b4147806a))) (q (q (ReplayFast.packedGroup 6 0x414103834503ca014c4b9877d0ef61f0c4f989df1336340469e84a7013500c6058828500620b041ca403181b20a14035831b0162004c0b68687001e00fc00580e10c0a095c2de81070eb61db408282070406014c0868da701be09cc0f081e303be1dd43bd8cd916ce277c1538ec3006219a406d81a90eaa087c38240e191060d143cf896e81b301ac05881bb050a03844e181d3001613c4009860f06361a1c17180d881c321844ac828500d60c6c05881bb002605b4343800b137a18142de888503a604a41a280a1052e041c3be877b0e921db44f98b6713be04143688d011d86075469e8669021a31ac6d380e109c60a7a086c025022e0ca403d81bc80d70094005806b157e04346d382cd023d0436009800b007e0a14058806b157e0adc00485bd04ae1814181816d0d0e221c1608359020e1dd43bd876d16ce277c0a282070406104c15386d10186077c54240a98d7602a2058c0b10016043409f88ca821b00fc3f880028163004c142816d007e009400581710c0a01ac001891d10d202c434988330d1a28ec46040b1859a0092054ce9d0d9d00fe0058025015204bc01f81bb01620434379888713860b4c34986950bb205642608088821b009402180a881630a2408680dc807f05c409980b105a23704001869300120b440ac899b035600fa099c0b105a22ee412181238702048c1c4412f815204960ae8024824704cc045410d804a0dd44de8b4d0d261a54059c4c10bb1026e27780a30136069a054c0250016004c14280a901662afc15b8e2d0ff21d9407b82c1024a0a9c4c18da681ef002444340b381520a14012800b0026045c03580b31c5a1fe43bf809d072902ce142831b0b661a1c2a3888312aa217c04e812901421dd43be877b0e96277c69e8c790bea184421286cb1b4e137c61f829e80d7045c012824900f601aa054c00b0152232c059813e816f094c0a740b3850a004c0548171004a21a408b806b00f60924194810c8153004c142800f004a002c07b80a9000605c42d78e2d0fde1fec379888701421adc6d38e91016e02ca054c28500060b5c0b8811f1b4e002435b888701523aec4cd411f830206e41298da1037903de1428025002603dc0b883950e32043605086b71b4d03de0128249003503c610280f105c103ce05e8002816304bc46540a7843a047a022c0c10d9a244408f4025814e00ac0228025016226f40088a3d050902c601586f90015020673286cd01021b3a053c8710b9a002a048c1bf03dd019e13580668017002c08b8189014d023e46589bd050a0fd44b8407b8d9a39942f182648017029c0a3800a80d307e41298384801b06140e681ee8017029c1ba8013001a01ec03488cb12b221844e1812302c6183c19080b103560434047822f1b4e067c34f813d0a8e30cc2d985990fde1fe43f984e909ee1fec61f877101221bf442488470866078c005820504f6014c38340918eca1dc412b8293040e071c1af805301ee03cc02087a70e0e09ec048865f1a4104f605381ab045e06d46388445096204f2086c069001a01ec4e181230162004c30788cb08ba0a1414b877b13be0432091c069138601ec22e800d016239fc46580a7016a2b0c142831f18a60284145877b13be004c086c7c5137a232c00985bd0cfe25641428ac318a60c7c0508bbf051613a427b877b16ce277c6938d01198a10cc3aa810d01c205a41288d1c821b01046218251039102c6442806980d201ee00680a7002601ec46589c3133213d40588885014604340b1860f06421a744b881ab011e08bc6d3869f0b3206dc11f84b703310436006807b1386266405880a7016b03f40a140b19196004c04bc285007a26f203dc03b014d015e441803d82ce16f4300843a806f060404b400d814e010c006845d0442004c142807b1196256443089c3110a074c4de860f063a05b434385bd04ae03640838cdd0eda00f40208037040e105c02b87250f3a09d41d5810080f70034034c049014d0036053800d0087090c0a1400d814e004c142800d119626644428d63005a25c2006c2850442029c009800d0086233446081710152088c16688bb03e60ffc6d386990d6e20ca021c00d050a088405380130582010c4cd8997063a095c1668cdd03e601046d38967024a048a021c285001a0b0454b8221014e004c6b18043137e25cc16683ff03e61a646d381250b91010e160801302da0c74576877b13be30cc02183ff0b923b12021c0130c1e05b405c81eb0cd6111a006c285001e2a5c11080a70026220c106831d10f621a42de8043001a0ffc15d869903e617246d38547159e1adc139869f0fde05bc2cc4043816a029c009800d057607cc6d388750d3e09cc12b860f063a05b400783a10f421fbc3fc87f70fe609e43bf877113e620ec72b82370d8202c4231846909ca158c41080690721003612b860f063a05b40868cdd020e1d6c11b876d040e080c03d800d03ba015c392871f00860e841a18101045b369c1388181030507ae009860f02da27fc3bd89df129e2d9c05a80b903d623043ca896683d705b44ff877b13be183c18e80d9081e07ac0ea8b670152088c27283a91176113406187210b390886053821783f202340d582c283eb03bc4e1416581de232c6b18970805b08fc0fc84b7043200b4293808b0892097c1008137830a302a08fc2ff117d029e015821703ea) (ReplayFast.packedGroup 6 0x19a00ecda7007e06ec00386a100261a143d9802b002e083403f800f02ce037c18282730eea1df43bd878119b22c243a589f313be008c040822b003a04042b38d010cd21524027801307520e9c05180070d421a143d9802b002e04742c3822701a60d741cc846701f2036c01780c88103005c00387b3005601fc0098d630101008e00b80070f6600ac03f80131ac60c1414480a3037617d4041822b0da6061c26f84fd0046013e00387b30056005c010833f03ed008e00387b30056005c08e8587027203ec19f8023009e07a40f6819d000a066a041c0070f6600ac040c9c312e605640eb407f850a02f407e89c308460ba4520403f80261a1401f84f500fe0a14057812b0c0205c203fc01701e500fe00387b30056083403f8017000e1ecc01f802a80ff23344e182d700f7056466a8698807f08ac01f802080e71ab419840538bf210cc1e14031800e01540188049137900c601880170092270c115805280d31ad4042406781fa0b1401040558f6600aa029c47f148101461158214808b35dc7548b048087134401ac2110941005e00387b30056005c021803a802f005c012c02500631b9c00340178062005c00387b30056270c021847f006a0cec04186d2806b001c3d9802b0062270c0218035000606ec00b808f041900d622e824903f200cc05480cb1a922d5c0224031804a001c3738017000e1ecc01589c30062000c0dd85db006a0a1419d8b5d19de050401380510b4a207201ac01712e2009400989990006001c3768d63041900c64e18013002e25c44cc83a1004a049c4ac80070f6600ac30286350a8e28843f787f90fee1fcc3fd876513e6206429c8c070dda067c00182570c9e10fc1eb83d512c60aec71d8da7021200c419d8cef04fa024c062846f006a11442664031802e25c40098999004a181451087f90eca095c00385470fde1fec29c81270fe6206431a864f07ae258c0dd81b0802f005c00387b30056010c0c64017804a001c3738007004a1ecc01589c300620cec0e7801680a3001c03d82470d52082200bc007002e1ecc01589c319ca00c600189c310c2256400b83d3000e1ecc01582850062117402182671b4e0144050820c80a309cc18d80130d0e00942de825702c6181400380670bce16743c288190ef6014c028805513be349c36b840d0c9d00c600b82850636009400182570026058c4e180070f6600ac3028999015e019c3b6820303ba010c018806907a6005c4ac8861015e004c012860502c60c6c12b80670eda081c0298203187604143c28687000e09cc2f381df03c6078402a87750efa1dec1ae89f316ce163c2b783f1195613243ec82c1095d00c601282570026058c30282850636266405780670eda080c0ee886112b2001c3d9802b006201a2035c6ed000d01a66d383290b35019e34389cf02f5005e00380250dce001c3d9802b0086005c1f280670fda270a033c24907b5005e021801707fe001c3d987ed0055005e00387b30056010c0fc89c3049209ac0198003002e06bc45b8d49089201162158066802f009400980070f6600ac019837704d6092458f81f90c0a0a140228295002e369c02c82730b3a013c0768114802f09240c58033000e1ab41b082830ea601a457f8235002e08241c64045804a004c2de8257000e181431a87c50fe62064327843d02d5010e00386ed004b009402180070f6600ac17389bc8087001c37480070f6624e404d80248063004c0b686870f8a00c408887f8806302640558273000e1a8418d801302da1f143f787f90f0230fc3b880f10e0e30ec0ef805506ba05e2012c0070f6624e401289bd059a01aa012c9bd08ba001c3d98939050a006e1668883148a02e200cc195026d002e0ca80e30401001e0128007006202d2003c2850036010c0508007063e002c278812900260094018801902ce0b04145877d0e9603e406a81ab008a002c003801309e219fc35d812b001239fa022cda7030208c469f404380620094021800700161bcc01282cd137900fe16680028037001c00586f31105001e0188025016a004c00d80071212009400589c3137e221c01f8167008a04a405080730f8625cc255804107c62c6c17c83050496369c0dc81f080e706ec65080b30fd9011600d8007004a00c40fa403f9cbe270a003c031004a002c00981170456108c06b80c1122200140ff80bb01a2045c06b84230456244406088fb0142001c0028393072e1a1c36684051b2606b4138803f008a059c1608a10807f08ac0e2401b807e006c484899b0016221c25384ef015e0094009807306f62332039c88713860564389401b806200941158117007e0a1400d807f049a087417f80a512f2133c039407f8026059c6e7800b09de0e541608129094e0bca00dc01b0456045c0d58003085201cc04882cd0385006e115801b022e093417f80a70d9e133c03f4043811a0cfc091403f806200940fa811700620094077808d08461b7436740318162002c3798031004a010c01f8d9f1385010e02180250062022404089c3110e0b4c0ac8692810300c4012800b022e0cec04040b18062009405886bb137a367c06e4043804a010c01840b18062009404dc9bd017e0b4c035c3c10d2900fe0928031807e002c0098285016201ac06c8031056e026c16080f6813716f412b8605063605b434381070de61db4431895d110e)) (q (ReplayFast.packedGroup 6 0xe4142831b0436000c1608190801f002c012800108ae01b40658ecd00e6052c02f400b802e002c010825a8017270c003800b001e005c25b823f0432022c09a81d1030a0524321400f8dce008c06e800b8046005c0078e81110a0a144cc821b09ea26f400582c10005002e142876700150036009818104620cc2005c4b7047e00dc10c8da7011604ac00581350bea1824338801900ba00bc0064023802e3a041f2845701ae02bc0a9823f04320acc045813a802f32a455f400f99522afc4e189bd0dce00b2006c0851039001e00680bd000d0036003802901063282003c0071332008c00680d10215003600389990216003c4b88abf1386008c13e80030376001c4cc895910c20b1401e80bf007e369c73b81ab002e08bc00689bd033e06dc60585870816043c1128079110a1a7c190868109ea1824360883b0f9e21043b2874d106a170412b80a3095201046a5805b14ce397426481c7041e19a40aa81610c661ce201fc023058a1e1c0298023058a0d843e3400f804601f41e9800f036a207201ec24300f62d72011c03d007e008c0238003037601940478884807b0a1406c8071007e000c01189bd04ae0a14003899912b221840358da7007a17d403384c70afe221201ec09b014e029401e8e6b079e03d203bc0010d9a02e427e806680d70004141832900d501c6023802300cb0a1400f80d8808f011c027c0d90509011e01f8003050a001c0dd8999110a011c192809c808f008c00dc249003602e201fc28501b200e4011c9c3050a008c023831d0006057c4b881bb000e2664442829503a612a42654023850a0364001804712e222140208007133212a414281bb03a60a544e1802306c2369c1838e468047000c0238971110a0104003899909520a140dd81d3052a270c0ec89c3000e26640238971110a0a1400181bb03a60a5455f80231b4e0c1c64e402383f202341148337018a302c1318065067e00fc011404793862ac41e9800f079e12dc0db81b5103a01dc027804707bd01ae1b080a70cfa026c3a987dd01221184043403f8e020672013c001007e048200fc00104d60924367401d80a60aa2009c5870025006e05886dc802706e411882c2800f001c00d802901062eba008c0090039001e22e801300020e5406980070512004401580390166023c05440078026001c1424013803e004c1448ce31386000c44280d903760b040d5806b063a057c5588017001a01c42fa89bd004e095c4b8808f012a01d2038c00302be0c7416081bb051201c44b8808f137a01d43048257012b1d743b589cd0406280457c81dd045901ae00f80d90356029c5588017018a00340608c0b00d60ff2013c09907ca0f840638097083e009c05d81f90a35007e22e8e7700020e5406980030f660c2405980d112e20a1462989bd0072025400f815f09ad001e0008457000d02a60008249015102ce01280710132019c22c8ae3029602ca02bc0570b1500a60148015802a027a06cc885002224ea03ac15f0f29004e009809f0037020c1ec401396da0a1413e82c5017e029c22b801b00a206d40a8842d00261e1c03a81fa800f0c5400340d784b2001a02ec05d000d035609680068097012c00340ad815a001a069c30b000d034607480068197053400340c984d2001a01cc039000d031630f80068183123400340bf831e001a05ec357000d01f603e80068173056c00340b581d6001a043c087000d02ce0ab800680e301c400340b18426001a000c001000d02be0bb80068157261c00340a78aa2001a052c7a3000d026e2e2800681331e5c00340979d42001a048c793000d02160be80068107170c00340818f36001a03fcde5000d01ee65d800680e71954003406d9bfa001a007c00f1d4501ae220800680d3371400340679b92001a031cc21000d017e4a1800680af185400340538326001a028c17f000d013e1dc8006807f186c003403d8b06001a019c575000d00c62aa8006805f0ec40034025876a001a010c5cf000d006e0038c71071d005e0ca8172801f1574003c01b002e001c00786ed132d005e00b800700aa003c010822b004a2444211842e804b001c02a8017043a144c1994021804a001c007801d8dda26fa00dc00708ba1ecc00b802b003a02f404f801b00d6003a00ec00f1722001a009cbc100ee06cc117400f802e001c01887b30056003c009899b014a108c0ed4013801e00c400386e7132d003e00387b30056005c00782bb003a004c10680ef004208ac03d4013800e065c00b801d017a027c00387b30056003c00982c100ae03ba00ec00f000e1ecc0158017003a01fc4e1805103a500760018885001e0aec00b81bb0236314a007c0070f6600ac00b800f01de0074740800680470464089806500c6039c60580691039007600b80070f6600ac007820d01de005c00387b3005601fc0fc80130006270c0dd803302ca039425b806c801f001c3d9802b002e003c1188021003a003c0098003012e001c3d9802b002e0caa00ec0070f6600ac00b800f04620074010c2cd0041007611889c30d5a01cc1b087530b0e0e1419b820b05d21b4a007c0130d0a001c3d9802b1b4e00fc00e84f500460a1400780af007a037c095895510be220c3ba877d0ef617f43068d630ff627cc4ef896f137a0ffc16686990b5a172402f85470b3e114422980528047001c3d9802b002e) (q (ReplayFast.packedGroup 5 0xc03788848007001c0008005019a00240988001015e0f94007400180060004008800b03cd004600480ff000300242e6800902620034005801103961be40288031137e00040648a1700960352008c0110016002409886f9001a26fc0008d5113d601440298033072e19f2008c7310011003e004800508ae054c06b82b303fa017a006c00300120054027400b8dee0026001802a800b0154001c009000a000c173800f13850026002800304fa0b1400481ab0572001c11f813503a2061412286428013001400182e71d0100160028003058a002c3498143016a090c004800d110d0026004800b800a000c558815d1385001600182c50022001465080b5110e002c006ca3b02b20222005c003058a090c0054005800e00440018013000a0f34162800c80271aec16a80028023000c37480131385003e001836300a60b1419d806904fa0004674400b80d220946d8801c8007000c01d800319420b3400c800b1476003c0008db9110d003e00180110381002e005803b0005002e00c8017003e006c0058003002202ac04f8375059a003c51d829b00b209cc1d1815f04ae0b041e28075034a266a00bc005002e25ca00fc0030156233400082490d9e02c473282bd117d006600480028017001c0088003013e00140b8896f05be002c0fc801b02be0b3402481f3021e220c4cb824b0582010464780188017000c004800b137d004600180110075006e077800280231bb40084019813e0a6c02c8d04802f000400282490d9e02c473282bd13b9004600b8003013e265c0568010802f001c0018005079a0b34006c72308ae12d450c803500861364022807e8007001c00b801b000a25c414283cd110a26f400182c10082007c05083f50072270c0068da716d21df45848153133212a400c401f80060b040028971003e085c4e18ce300ea095c0af831d0c121d743b589cd106e080c57c8a0115da0a2c26f81dd1b4e09c44cc80930102060a00dc00512e20a1400b888500063a044e18039003e0fd44de401982a6086c0674017937a00144b88285110a2afc01c801b07ea000a007c0070356060405b400599520012005c00104921b3c36682bd00c50016005800f003e009c00b801906760134058800519f633e200cc007001e005c005801f00720d6c00083d31532086c4308959050a26f403b899906360ca46d3827300060b040af85b704ae040c14c87750efa1dec4e781a303421fec3a58b670ede0a4c36880c3020a05d406d80191a96137c27386cb0bea15fa00cc3bf0e5a1c1200bc00b004e000405783e508fe015c37f400f801e002c009c07b06c5003e005801b001e26642778885094e) (ReplayFast.packedGroup 0 0x10012000c0308885069a0032001c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h75 h91 h107 h120 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1086,(R u101 Z1892 101),Z2764⟩,⟨⟨(R u71 Z363 71),(R Z3955 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1270 121),Z2152,(R u57 Z2952 57)⟩,⟨⟨Z681,Z4028,Z681,Z681⟩,Z1504,Z2361,Z3317⟩,⟨⟨Z901,(R Z4124 u120 120),Z901,Z901⟩,(R Z1654 u128 128),Z2586,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1126,(R u101 Z1936 101),Z2799⟩,⟨⟨Z452,Z3973,Z452,Z452⟩,(R Z1336 u122 122),(R (R u107 Z2217 107) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z764,(R Z4062 u60 60),Z764,Z764⟩,Z1520,Z2380,Z3372⟩,⟨⟨Z921,Z4148,Z921,Z921⟩,Z1726,Z2627,Z3641⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,(R u71 Z1171 71),Z2028,(R Z2853 u120 120)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z3990,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1408,Z2263,Z3183⟩,⟨⟨(R u1 Z814 1),Z4079,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1542,(R Z2486 u128 128),Z3437⟩,⟨⟨Z989,(R Z4164 u120 120),Z989,Z989⟩,Z1758,Z2666,Z3668⟩⟩,⟨⟨⟨Z289,(R Z3933 u60 60),Z289,Z289⟩,Z1210,Z2121,(R u57 Z2922 57)⟩,⟨⟨Z612,Z4010,Z612,Z612⟩,Z1472,Z2330,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z876,Z4101,Z876,Z876⟩,(R u91 Z1580 91),Z2548,Z3512⟩,⟨Z1028,Z1844,Z2722,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3805,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1103,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨(R u71 Z368 71),(R Z3959 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,Z2161,(R u57 Z2956 57)⟩,⟨⟨Z690,Z4032,Z690,Z690⟩,Z1508,Z2367,Z3322⟩,⟨⟨Z905,Z4128,Z905,Z905⟩,(R Z1658 u128 128),(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1132 7),(R u101 Z1940 101),(R Z2803 u120 120)⟩,⟨⟨Z456,(R Z3977 u60 60),Z456,Z456⟩,(R Z1340 u122 122),Z2238,(R u121 Z3136 121)⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,Z1530,Z2411,Z3382⟩,⟨⟨(R Z943 u27 27),Z4152,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1732,(R Z2645 u123 123),Z3647⟩⟩,⟨⟨⟨Z183,Z3889,Z183,Z183⟩,Z1177,Z2048,(R u64 Z2861 64)⟩,⟨⟨(R Z567 u11 11),(R Z3995 u120 120),(R Z567 u11 11),(R Z567 u11 11)⟩,(R u91 Z1424 91),(R u37 Z2278 37),Z3204⟩,⟨⟨(R u65 Z843 65),Z4086,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1546,(R u57 Z2493 57),Z3454⟩,⟨Z994,Z1765,Z2681,Z3691⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z3940 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1222,Z2130,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z4014 u60 60),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1490,Z2339,(R u64 Z3267 64)⟩,⟨⟨Z880,Z4107,Z880,Z880⟩,(R u91 Z1586 91),Z2564,Z3524⟩,⟨Z1050,Z1854,(R u101 Z2736 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1109,(R u37 Z1911 37),Z2772⟩,⟨⟨(R Z410 u11 11),Z3964,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1312,(R Z2168 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z700,Z4053,Z700,Z700⟩,Z1512,Z2371,Z3331⟩,⟨⟨Z909,Z4133,Z909,Z909⟩,(R u37 (R u1 Z1678 1) 37),Z2614,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1971 7) 37),Z2808⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,(R u91 (R u75 Z1375 75) 91),(R u107 Z2250 107),(R u121 Z3143 121)⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,Z1534,Z2435,Z3388⟩,⟨⟨(R u91 Z952 91),Z4156,(R u91 Z952 91),(R u91 Z952 91)⟩,Z1750,Z2650,Z3654⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,Z1189,(R u57 Z2070 57),(R u57 Z2914 57)⟩,⟨⟨(R Z571 u11 11),Z3999,(R Z571 u11 11),(R Z571 u11 11)⟩,Z1431,(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨⟨Z859,Z4092,Z859,Z859⟩,Z1555,(R u121 Z2516 121),Z3483⟩,⟨Z1011,(R Z1814 u67 67),Z2688,Z3712⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3945 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,Z2140,(R u121 Z2939 121)⟩,⟨⟨Z657,Z4019,Z657,Z657⟩,Z1496,Z2345,(R u64 Z3274 64)⟩,⟨⟨Z884,(R Z4111 u60 60),Z884,Z884⟩,(R u91 Z1597 91),Z2568,Z3534⟩,⟨Z1056,Z1866,(R u101 Z2746 101),Z3776⟩⟩⟩,⟨⟨⟨⟨Z61,Z3828,Z61,Z61⟩,Z1120,(R u37 Z1915 37),Z2788⟩,⟨⟨Z446,Z3968,Z446,Z446⟩,Z1325,(R u107 (R u75 Z2203 75) 107),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z704,Z4058,Z704,Z704⟩,Z1516,Z2375,Z3337⟩,⟨⟨Z913,(R Z4137 u60 60),Z913,Z913⟩,(R u101 (R u65 Z1704 65) 101),Z2618,Z3632⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,(R (R u91 Z1389 91) u123 123),(R u107 Z2255 107),Z3155⟩,⟨⟨Z804,(R Z4075 u120 120),Z804,Z804⟩,Z1538,Z2474,Z3410⟩,⟨⟨(R Z966 u67 67),Z4160,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1754,Z2657,Z3661⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3921,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,(R u121 Z2096 121),(R u57 Z2918 57)⟩,⟨⟨Z603,Z4005,Z603,Z603⟩,(R Z1446 u76 76),(R u101 Z2316 101),Z3237⟩,⟨⟨Z868,(R Z4097 u60 60),Z868,Z868⟩,Z1563,(R u121 Z2529 121),Z3505⟩,⟨Z1021,Z1839,(R Z2696 u120 120),Z3732⟩⟩,⟨⟨⟨Z334,(R Z3950 u76 76),Z334,Z334⟩,(R u57 Z1253 57),Z2145,(R u121 Z2943 121)⟩,⟨⟨Z675,Z4023,Z675,Z675⟩,Z1500,Z2353,(R u64 Z3284 64)⟩,⟨⟨Z894,Z4115,Z894,Z894⟩,Z1627,Z2574,Z3566⟩,⟨(R Z1072 u69 69),(R u37 Z1880 37),Z2755,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1098,(R u101 Z1898 101),Z2765⟩,⟨⟨(R u71 Z365 71),(R (R Z3956 u76 76) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u91 Z1274 91) 121),Z2154,(R u57 Z2953 57)⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,Z1505,Z2362,Z3318⟩,⟨⟨Z902,(R Z4125 u120 120),Z902,Z902⟩,(R Z1655 u128 128),(R Z2588 u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,(R u101 Z1937 101),(R Z2800 u120 120)⟩,⟨⟨Z453,Z3974,Z453,Z453⟩,(R Z1337 u122 122),Z2223,(R u57 Z3123 57)⟩,⟨⟨Z765,Z4063,Z765,Z765⟩,Z1527,Z2382,Z3373⟩,⟨⟨Z924,(R Z4149 u120 120),Z924,Z924⟩,Z1727,(R Z2641 u123 123),Z3642⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,(R u71 Z1172 71),Z2030,(R Z2855 u120 120)⟩,⟨⟨Z560,Z3992,Z560,Z560⟩,Z1411,Z2266,Z3192⟩,⟨⟨(R u1 Z823 1),Z4080,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1543,(R Z2487 u128 128),Z3439⟩,⟨⟨Z991,(R Z4165 u60 60),Z991,Z991⟩,Z1759,Z2675,Z3670⟩⟩,⟨⟨⟨Z290,Z3935,Z290,Z290⟩,Z1213,Z2124,(R u57 Z2923 57)⟩,⟨⟨Z615,Z4011,Z615,Z615⟩,Z1476,Z2333,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z877,Z4102,Z877,Z877⟩,Z1581,Z2560,Z3514⟩,⟨Z1032,Z1845,(R u101 Z2729 101),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3806,Z35,Z35⟩,Z1106,Z1905,Z2769⟩,⟨⟨(R u71 Z369 71),Z3960,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1309,(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z693,Z4033,Z693,Z693⟩,Z1509,Z2368,Z3324⟩,⟨⟨Z906,Z4129,Z906,Z906⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),(R u101 Z1941 101),(R Z2805 u120 120)⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,(R u91 Z1368 91),Z2241,(R u121 Z3137 121)⟩,⟨⟨Z774,Z4067,Z774,Z774⟩,Z1531,(R u107 Z2414 107),Z3384⟩,⟨⟨(R u91 Z945 91),Z4153,(R u91 Z945 91),(R u91 Z945 91)⟩,Z1734,(R Z2646 u123 123),Z3651⟩⟩,⟨⟨⟨Z186,Z3890,Z186,Z186⟩,Z1182,Z2052,(R u64 Z2870 64)⟩,⟨⟨(R Z568 u11 11),(R Z3996 u60 60),(R Z568 u11 11),(R Z568 u11 11)⟩,(R u91 Z1425 91),(R u37 Z2285 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z845 65),Z4089,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1547,(R u57 Z2497 57),Z3456⟩,⟨Z995,(R Z1787 u43 43),Z2682,Z3707⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3941 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1225,Z2135,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4015,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1493,Z2340,(R u64 Z3268 64)⟩,⟨⟨Z881,Z4108,Z881,Z881⟩,Z1588,Z2565,Z3528⟩,⟨Z1051,Z1856,(R u101 Z2738 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1111,(R u37 Z1912 37),Z2777⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,Z1313,(R Z2169 u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z701,Z4054,Z701,Z701⟩,Z1513,Z2372,Z3333⟩,⟨⟨Z910,Z4134,Z910,Z910⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1151,(R u37 (R u7 Z1973 7) 37),Z2810⟩,⟨⟨Z483,Z3983,Z483,Z483⟩,(R u91 Z1378 91),(R u107 Z2251 107),(R u121 Z3144 121)⟩,⟨⟨Z798,Z4072,Z798,Z798⟩,Z1535,(R u64 Z2451 64),Z3390⟩,⟨⟨(R u91 Z954 91),Z4157,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1751,Z2651,Z3656⟩⟩,⟨⟨⟨Z264,Z3903,Z264,Z264⟩,Z1193,(R u57 Z2074 57),(R u57 Z2915 57)⟩,⟨⟨Z572,Z4001,Z572,Z572⟩,Z1433,(R u101 Z2310 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z864,Z4094,Z864,Z864⟩,Z1556,(R u121 Z2519 121),Z3488⟩,⟨Z1017,Z1818,Z2689,Z3713⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3947 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),Z2141,(R u121 Z2940 121)⟩,⟨⟨Z661,Z4020,Z661,Z661⟩,Z1497,Z2346,(R u64 Z3278 64)⟩,⟨⟨Z887,Z4112,Z887,Z887⟩,(R Z1603 u79 79),Z2570,Z3540⟩,⟨Z1058,Z1868,Z2748,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1123,(R u101 Z1932 101),Z2796⟩,⟨⟨Z447,Z3969,Z447,Z447⟩,Z1326,(R u107 (R u75 Z2205 75) 107),Z3105⟩,⟨⟨(R u7 Z719 7),Z4059,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1517,Z2376,Z3338⟩,⟨⟨Z914,Z4138,Z914,Z914⟩,Z1712,Z2619,Z3633⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,(R u71 Z1165 71),(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z3987,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,Z1394,(R u107 Z2257 107),Z3158⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4076 u60 60),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z1539,(R Z2482 u128 128),Z3433⟩,⟨⟨Z970,Z4161,Z970,Z970⟩,Z1755,Z2659,Z3663⟩⟩,⟨⟨⟨Z285,Z3925,Z285,Z285⟩,Z1199,(R u121 (R u107 Z2102 107) 121),(R u57 Z2919 57)⟩,⟨⟨Z605,Z4006,Z605,Z605⟩,Z1447,(R u101 Z2317 101),Z3252⟩,⟨⟨Z869,(R Z4098 u60 60),Z869,Z869⟩,Z1568,(R u121 Z2532 121),Z3508⟩,⟨Z1022,Z1841,(R Z2699 u120 120),Z3733⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z3951 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2147,(R u121 Z2944 121)⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,Z1501,Z2356,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨Z895,Z4118,Z895,Z895⟩,Z1635,Z2579,Z3568⟩,⟨(R Z1073 u69 69),(R u37 (R Z1888 u5 5) 37),Z2757,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1101,(R u101 Z1899 101),Z2766⟩,⟨⟨(R u71 Z366 71),(R (R Z3957 u60 60) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u91 Z1276 91) 121),Z2156,(R u57 Z2954 57)⟩,⟨⟨Z684,(R Z4030 u120 120),Z684,Z684⟩,Z1506,Z2365,Z3319⟩,⟨⟨Z903,(R Z4126 u60 60),Z903,Z903⟩,(R Z1656 u128 128),(R Z2589 u122 122),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u101 Z1938 101),(R Z2801 u120 120)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,(R Z1338 u122 122),Z2234,(R u57 Z3124 57)⟩,⟨⟨Z769,Z4064,Z769,Z769⟩,Z1528,(R Z2404 u43 43),Z3375⟩,⟨⟨Z930,(R Z4150 u60 60),Z930,Z930⟩,Z1728,(R Z2642 u123 123),Z3644⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,(R u71 Z1174 71),Z2033,(R Z2856 u120 120)⟩,⟨⟨Z563,Z3993,Z563,Z563⟩,(R u91 Z1421 91),(R Z2275 u76 76),Z3193⟩,⟨⟨Z833,Z4083,Z833,Z833⟩,Z1544,Z2488,Z3446⟩,⟨⟨Z992,(R Z4166 u60 60),Z992,Z992⟩,Z1760,Z2676,Z3689⟩⟩,⟨⟨⟨Z293,Z3937,Z293,Z293⟩,Z1219,Z2126,(R u57 Z2924 57)⟩,⟨⟨(R Z621 u5 5),Z4012,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1487,Z2335,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z878,Z4103,Z878,Z878⟩,Z1583,Z2562,Z3515⟩,⟨Z1038,Z1847,(R u101 Z2732 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1107,(R u37 Z1906 37),Z2770⟩,⟨⟨(R u71 Z370 71),Z3961,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1310,(R Z2166 u122 122),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨Z694,Z4050,Z694,Z694⟩,Z1510,Z2369,Z3327⟩,⟨⟨Z907,Z4130,Z907,Z907⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3615⟩⟩,⟨⟨⟨Z87,Z3857,Z87,Z87⟩,(R u7 Z1141 7),Z1957,Z2806⟩,⟨⟨Z458,Z3979,Z458,Z458⟩,(R u91 (R u75 Z1370 75) 91),(R (R Z2244 u43 43) u60 60),(R u121 Z3138 121)⟩,⟨⟨Z775,Z4068,Z775,Z775⟩,Z1532,(R u107 Z2420 107),Z3385⟩,⟨⟨Z947,(R Z4154 u120 120),Z947,Z947⟩,Z1735,Z2647,Z3652⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3897,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1183,Z2055,(R u64 Z2874 64)⟩,⟨⟨(R Z569 u11 11),Z3997,(R Z569 u11 11),(R Z569 u11 11)⟩,(R u91 Z1427 91),Z2299,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z847 65),Z4090,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1551,(R u57 Z2499 57),Z3458⟩,⟨Z996,(R Z1791 u43 43),Z2683,Z3708⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3942 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1231 u120 120),Z2138,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4016,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1494,Z2341,(R u64 Z3272 64)⟩,⟨⟨Z882,Z4109,Z882,Z882⟩,(R u91 Z1590 91),Z2566,Z3530⟩,⟨Z1053,Z1861,(R u101 Z2740 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1112,(R u37 Z1913 37),Z2784⟩,⟨⟨Z443,Z3966,Z443,Z443⟩,Z1314,(R u107 Z2197 107),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,Z1514,Z2373,Z3335⟩,⟨⟨Z911,Z4135,Z911,Z911⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3619⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),Z2811⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,(R u91 (R u75 Z1381 75) 91),(R u107 Z2252 107),(R u121 Z3149 121)⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,Z1536,Z2457,Z3401⟩,⟨⟨(R u91 Z958 91),(R Z4158 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,Z1752,Z2653,Z3658⟩⟩,⟨⟨⟨Z267,Z3909,Z267,Z267⟩,Z1194,(R u57 Z2083 57),(R u57 Z2916 57)⟩,⟨⟨Z599,Z4002,Z599,Z599⟩,Z1435,(R u101 Z2311 101),Z3211⟩,⟨⟨Z865,(R Z4095 u120 120),Z865,Z865⟩,Z1557,(R u121 Z2523 121),Z3500⟩,⟨Z1018,Z1823,Z2693,Z3715⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3948 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1244 57),Z2142,(R u121 Z2941 121)⟩,⟨⟨Z667,Z4021,Z667,Z667⟩,Z1498,Z2348,(R u64 Z3279 64)⟩,⟨⟨Z891,Z4113,Z891,Z891⟩,Z1606,Z2571,Z3563⟩,⟨Z1067,(R u37 Z1873 37),Z2753,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1124,(R u101 Z1933 101),Z2797⟩,⟨⟨Z450,Z3970,Z450,Z450⟩,Z1328,(R u107 Z2207 107),(R u57 Z3106 57)⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,Z1518,Z2377,Z3339⟩,⟨⟨Z916,Z4139,Z916,Z916⟩,Z1723,Z2621,Z3635⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,(R u71 Z1167 71),Z2011,Z2847⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z3988,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1405,Z2260,(R u64 Z3160 64)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4077,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1540,(R Z2484 u128 128),Z3434⟩,⟨⟨Z976,(R (R Z4162 u60 60) u120 120),Z976,Z976⟩,Z1756,Z2660,Z3665⟩⟩,⟨⟨⟨Z286,Z3927,Z286,Z286⟩,Z1200,Z2117,(R u57 Z2920 57)⟩,⟨⟨Z606,Z4007,Z606,Z606⟩,Z1469,Z2325,Z3253⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1569,Z2541,Z3509⟩,⟨Z1023,Z1842,Z2700,Z3745⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z3953 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 (R u91 Z1265 91) 121),Z2148,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z679,Z4025,Z679,Z679⟩,Z1502,Z2358,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z897,Z4119,Z897,Z897⟩,Z1644,Z2580,Z3569⟩,⟨(R Z1075 u69 69),(R u101 Z1890 101),Z2758,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,(R u101 Z1901 101),Z2767⟩,⟨⟨(R u71 Z367 71),(R Z3958 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1279 121),Z2158,(R u57 Z2955 57)⟩,⟨⟨Z685,(R Z4031 u60 60),Z685,Z685⟩,Z1507,Z2366,Z3321⟩,⟨⟨Z904,(R Z4127 u60 60),Z904,Z904⟩,(R Z1657 u128 128),(R Z2591 u122 122),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3853,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u101 Z1939 101),(R Z2802 u120 120)⟩,⟨⟨Z455,(R Z3976 u120 120),Z455,Z455⟩,(R Z1339 u122 122),Z2236,(R u121 Z3132 121)⟩,⟨⟨Z770,Z4065,Z770,Z770⟩,Z1529,(R u107 Z2409 107),Z3380⟩,⟨⟨(R Z938 u27 27),Z4151,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1729,(R Z2644 u123 123),Z3645⟩⟩,⟨⟨⟨Z180,Z3888,Z180,Z180⟩,(R u71 Z1175 71),Z2034,(R Z2857 u120 120)⟩,⟨⟨Z564,Z3994,Z564,Z564⟩,(R u91 Z1422 91),Z2276,Z3194⟩,⟨⟨(R u65 Z840 65),Z4085,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1545,(R u57 Z2490 57),Z3452⟩,⟨⟨Z993,Z4167,Z993,Z993⟩,Z1761,Z2677,Z3690⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3939 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1220,Z2128,(R u57 Z2925 57)⟩,⟨⟨Z635,(R Z4013 u120 120),Z635,Z635⟩,Z1489,Z2336,(R u64 Z3266 64)⟩,⟨⟨Z879,Z4105,Z879,Z879⟩,(R u91 Z1584 91),Z2563,Z3519⟩,⟨(R Z1046 u5 5),Z1850,(R u101 Z2734 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1108,(R u37 Z1910 37),Z2771⟩,⟨⟨Z386,Z3962,Z386,Z386⟩,Z1311,(R Z2167 u122 122),Z3098⟩,⟨⟨Z699,Z4052,Z699,Z699⟩,Z1511,Z2370,Z3328⟩,⟨⟨Z908,Z4131,Z908,Z908⟩,(R u37 (R u1 Z1677 1) 37),Z2612,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),Z2807⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,(R u91 (R u75 Z1373 75) 91),(R (R Z2248 u43 43) u60 60),(R u121 Z3142 121)⟩,⟨⟨Z776,Z4069,Z776,Z776⟩,Z1533,(R Z2432 u79 79),Z3386⟩,⟨⟨(R u91 Z948 91),(R Z4155 u60 60),(R u91 Z948 91),(R u91 Z948 91)⟩,Z1749,Z2648,Z3653⟩⟩,⟨⟨⟨Z247,Z3899,Z247,Z247⟩,Z1187,Z2064,Z2882⟩,⟨⟨(R Z570 u11 11),Z3998,(R Z570 u11 11),(R Z570 u11 11)⟩,(R u91 Z1429 91),(R u101 Z2304 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z849 65),Z4091,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1553,(R u57 Z2503 57),Z3477⟩,⟨Z1000,(R u107 Z1799 107),Z2687,Z3710⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3944 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1232 u120 120),Z2139,(R u57 Z2929 57)⟩,⟨⟨Z652,Z4018,Z652,Z652⟩,Z1495,Z2342,(R u64 Z3273 64)⟩,⟨⟨Z883,(R Z4110 u120 120),Z883,Z883⟩,(R u91 Z1592 91),Z2567,Z3531⟩,⟨Z1054,Z1865,(R u101 Z2742 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1115,(R u37 Z1914 37),Z2786⟩,⟨⟨Z444,Z3967,Z444,Z444⟩,Z1322,(R u107 (R u75 Z2200 75) 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z703,Z4056,Z703,Z703⟩,Z1515,Z2374,Z3336⟩,⟨⟨Z912,(R Z4136 u120 120),Z912,Z912⟩,(R u101 (R u65 Z1703 65) 101),Z2617,Z3620⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),Z2813⟩,⟨⟨Z485,Z3985,Z485,Z485⟩,(R u91 (R u75 Z1384 75) 91),(R u107 Z2254 107),(R u121 Z3150 121)⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,Z1537,Z2465,Z3408⟩,⟨⟨(R u91 Z961 91),(R Z4159 u60 60),(R u91 Z961 91),(R u91 Z961 91)⟩,Z1753,Z2654,Z3660⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3915,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1195,(R u121 (R u107 Z2093 107) 121),(R u57 Z2917 57)⟩,⟨⟨Z602,Z4004,Z602,Z602⟩,Z1438,(R u101 Z2313 101),(R u64 Z3220 64)⟩,⟨⟨Z866,(R Z4096 u120 120),Z866,Z866⟩,Z1562,(R u121 Z2525 121),Z3501⟩,⟨Z1020,Z1825,(R Z2694 u120 120),Z3726⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z3949 u76 76),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u57 Z1245 57),Z2143,(R u121 Z2942 121)⟩,⟨⟨Z670,Z4022,Z670,Z670⟩,Z1499,Z2349,(R u64 Z3280 64)⟩,⟨⟨Z892,Z4114,Z892,Z892⟩,(R u64 Z1616 64),Z2573,Z3564⟩,⟨(R Z1070 u69 69),(R u37 Z1879 37),Z2754,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1125,(R u101 Z1934 101),Z2798⟩,⟨⟨Z451,Z3971,Z451,Z451⟩,Z1331,(R u107 (R u75 Z2214 75) 107),(R u57 Z3112 57)⟩,⟨⟨Z759,(R Z4061 u120 120),Z759,Z759⟩,Z1519,Z2379,Z3353⟩,⟨⟨Z917,Z4147,Z917,Z917⟩,Z1724,Z2626,Z3639⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,(R u71 Z1169 71),Z2023,Z2850⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z3989,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1406,Z2261,(R u64 Z3174 64)⟩,⟨⟨Z811,Z4078,Z811,Z811⟩,Z1541,(R Z2485 u128 128),Z3436⟩,⟨⟨Z977,(R Z4163 u120 120),Z977,Z977⟩,Z1757,Z2663,Z3666⟩⟩,⟨⟨⟨Z287,(R Z3931 u120 120),Z287,Z287⟩,Z1201,Z2119,(R u57 Z2921 57)⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,Z1470,Z2329,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z875,Z4100,Z875,Z875⟩,(R Z1579 u27 27),Z2547,Z3510⟩,⟨Z1025,Z1843,(R u37 Z2710 37),Z3746⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z3954 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1268 121),Z2150,(R u57 Z2951 57)⟩,⟨⟨Z680,Z4027,Z680,Z680⟩,Z1503,Z2359,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨Z899,Z4120,Z899,Z899⟩,Z1653,Z2583,Z3570⟩,⟨Z1076,(R u101 Z1891 101),Z2760,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
