import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2401384 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (lf 12148056213) (lf 68725987057693) (lf 7852433461)) (node (node (lf 972865490711134356) (lf 13087604776) (lf 972865490711134356) (lf 972865490711134356)) (lf 811075) (lf 9445746397715736690848) (lf 2105473)) (node (node (lf 15100813457) (lf 1597519) (lf 15100813457) (lf 15100813457)) (lf 100344827939109294114897932) (lf 15638257833) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 9076798002144061472918) (lf 141303419363565)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 8265136760400524181660) (lf 974937)) (node (node (lf 1286173) (lf 11543371820) (lf 1286173) (lf 1286173)) (lf 15369543813) (lf 59930162520133) (lf 141304224686305)) (node (node (lf 99517145063587) (lf 17046683715) (lf 99517145063587) (lf 99517145063587)) (lf 1712335) (lf 9224444023324234498218) (lf 3277119))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 15101272279) (lf 958547)) (node (node (lf 117110136283283) (lf 10201194520) (lf 117110136283283) (lf 117110136283283)) (lf 2072733) (lf 123710025195679) (lf 16980599003)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (lf 14564335813) (lf 61029942616135) (lf 3547567)) (node (node (lf 30239321546787) (lf 17046683727) (lf 30239321546787) (lf 30239321546787)) (lf 15101206673) (lf 68726792233005) (lf 3342667))) (node (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (lf 3691421747) (lf 16846135515) (lf 2056419)) (node (node (lf 47832447000599) (lf 13087506460) (lf 47832447000599) (lf 47832447000599)) (lf 17114325167) (lf 106389051217826615441096736) (lf 115457138711704186634747998)) (node (node (lf 53328528793629) (lf 15301640246) (lf 53328528793629) (lf 53328528793629)) (lf 1679555) (lf 1908841) (lf 3522841)) (node (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (lf 14698569875) (lf 1957999) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 24741897609229) (lf 103367511432038939215151174) (lf 1974385)) (node (node (lf 14026940557) (lf 12483354682) (lf 14026940557) (lf 14026940557)) (lf 4228309031) (lf 68725718491165) (lf 974935)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 1859779) (lf 7181475939) (lf 8658083953)) (node (node (lf 12013838499) (lf 14362001475) (lf 12013838499) (lf 12013838499)) (lf 14027432077) (lf 16175145129) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 5973401685) (lf 141303419347177)) (node (node (lf 15944596496403) (lf 16912449543) (lf 15944596496403) (lf 15944596496403)) (lf 11585104749883086422042) (lf 9298167940976408625308) (lf 2056315)) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (lf 1630279) (lf 107598382910851810972958756) (lf 1157564759124345056)) (node (node (lf 99517413531813) (lf 14362001487) (lf 99517413531813) (lf 99517413531813)) (lf 1712209) (lf 62129722712109) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849705) (lf 123709622493337) (lf 974899)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (lf 1564735) (lf 140202699612375) (lf 2072701)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 1044953874766020804) (lf 108203214782563847118798886) (lf 3227913)) (node (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728595) (lf 132507057873069) (lf 3244369))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (lf 3959840803) (lf 14967070875) (lf 1859763)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (lf 1564849) (lf 106390194929469984315408416) (lf 115457138711701987074490430)) (node (node (lf 10625756950164884619280) (lf 17046683702) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1925327) (lf 7584161895) (lf 3326235)) (node (node (lf 128104984289417) (lf 126459138850916) (lf 128104984289417) (lf 128104984289417)) (lf 46734814781461) (lf 62129856897071) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 11068532859376786243596) (lf 103367511432038389123694614) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 14227767303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 450613) (lf 139103053766869) (lf 8523800631)) (node (node (lf 10404224882845128286226) (lf 131952670539816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55531042021381) (lf 15504023779) (lf 8658067553)) (node (node (lf 15235080355) (lf 15301640259) (lf 15235080355) (lf 15235080355)) (lf 15906611405) (lf 7449960491) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 5973401625) (lf 9445818464107210014896)) (node (node (lf 46731190542357) (lf 85772107743256) (lf 46731190542357) (lf 46731190542357)) (lf 1532061) (lf 53332690034719) (lf 8389615675)) (node (node (lf 121506572181645) (lf 138550008840236) (lf 121506572181645) (lf 121506572181645)) (lf 8486466157489704943750) (lf 1062977070778040516) (lf 3252619)) (node (node (lf 125906229469349) (lf 15301640271) (lf 125906229469349) (lf 125906229469349)) (lf 62128917192721) (lf 68727060930661) (lf 3211591))) (node (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (lf 132503030833321) (lf 1794139) (lf 811091)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705583) (lf 8265145767599913156766) (lf 14020102025499227553884)) (node (node (lf 10671579287) (lf 12482723894) (lf 10671579287) (lf 10671579287)) (lf 1044953874766020744) (lf 135805726941383) (lf 3260687)) (node (node (lf 127005338443943) (lf 139652204838996) (lf 127005338443943) (lf 127005338443943)) (lf 6107619411) (lf 132507057823917) (lf 3342675))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 12148170899) (lf 68725987057755) (lf 958565)) (node (node (lf 963853893275631750) (lf 131951865233436) (lf 963853893275631750) (lf 963853893275631750)) (lf 1450145) (lf 123710025113761) (lf 140204310388959)) (node (node (lf 123705863954585) (lf 116560715481146) (lf 123705863954585) (lf 123705863954585)) (lf 1053962173398220994) (lf 62129454227497) (lf 3326241)) (node (node (lf 1044931881915957384) (lf 131956831289446) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 102762974726248130400632852) (lf 110621361574202983892762670) (lf 3277151)))) (node (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 9076798002144061571270) (lf 111225898279995991998988336)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 434217) (lf 139103322218701) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 11543167020) (lf 837756402579759250) (lf 837756402579759250)) (lf 15369609413) (lf 15504007331) (lf 17249067261)) (node (node (lf 55528088969221) (lf 16107044931) (lf 55528088969221) (lf 55528088969221)) (lf 663631) (lf 16846266603) (lf 3178809))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 1450033) (lf 6510288921) (lf 9445818463007429755056)) (node (node (lf 46732801187861) (lf 10200989720) (lf 46732801187861) (lf 46732801187861)) (lf 1482909) (lf 105784551419033653416149022) (lf 8255266875)) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (lf 13356277897) (lf 1062977070777794724) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 16107044943) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16174948557) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 6107586587) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11732412989545260630046) (lf 1843297) (lf 16980484317)) (node (node (lf 14966579351) (lf 1695798) (lf 14966579351) (lf 14966579351)) (lf 745551) (lf 8781695141208057757862) (lf 3227927)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 14698586323) (lf 9298240007368016167084) (lf 3473749))) (node (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557072917) (lf 68725987057749) (lf 8389566549)) (node (node (lf 84628054144109948558278664) (lf 98967321215016) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 140750240481440) (lf 9445746397716005191888) (lf 9445881521099733975230)) (node (node (lf 15100813469) (lf 126456320278586) (lf 15100813469) (lf 15100813469)) (lf 7315529805) (lf 15638257893) (lf 3309863)) (node (node (lf 32438613270563) (lf 139654083887216) (lf 32438613270563) (lf 32438613270563)) (lf 121510330671253) (lf 132507192058031) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 1053944578930204834) (lf 990910679573102740) (lf 8855513644349823500462)) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (lf 99517749035156) (lf 68725718556749) (lf 2023543)) (node (node (lf 972861642219094152) (lf 11274936360) (lf 972861642219094152) (lf 972861642219094152)) (lf 1614019) (lf 9445746396616225063072) (lf 8658083965)) (node (node (lf 1335331) (lf 1695939) (lf 1335331) (lf 1335331)) (lf 14027432133) (lf 16175145189) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 9076798001593970114710) (lf 132507192107217)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (lf 34638576050203) (lf 9298167940976811344028) (lf 1056857)) (node (node (lf 18143888236565) (lf 13892943916) (lf 18143888236565) (lf 18143888236565)) (lf 125908377247941) (lf 59930430971973) (lf 17249050865)) (node (node (lf 125905424130211) (lf 17047249022) (lf 125905424130211) (lf 125905424130211)) (lf 1695943) (lf 1941613) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11216124826914795094032) (lf 123709622509721) (lf 1007735)) (node (node (lf 86321931657349) (lf 13892780056) (lf 86321931657349) (lf 86321931657349)) (lf 12148121757) (lf 140202833862871) (lf 17114816747)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 14027366537) (lf 61029942616103) (lf 3383707)) (node (node (lf 56628540137507) (lf 17047347326) (lf 56628540137507) (lf 56628540137507)) (lf 16174948497) (lf 110016382146554406048989228) (lf 3457357))) (node (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 14832853147) (lf 2056403)) (node (node (lf 47832446984211) (lf 10469629980) (lf 47832446984211) (lf 47832446984211)) (lf 17114325151) (lf 106390194929471084095537184) (lf 115457138711704186634747966)) (node (node (lf 53328528777241) (lf 15435874358) (lf 53328528777241) (lf 53328528777241)) (lf 1794253) (lf 62129454243941) (lf 3195163)) (node (node (lf 97318121824393) (lf 131956428636256) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 62129856929895) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 11068532859376786292772) (lf 103367511432038939215151126) (lf 62129856946281)) (node (node (lf 14026940553) (lf 1597575) (lf 14026940553) (lf 14026940553)) (lf 4228309015) (lf 123709890978005) (lf 974903)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 6778806307) (lf 8658083937)) (node (node (lf 15235063971) (lf 14362894422) (lf 15235063971) (lf 15235063971)) (lf 14832738501) (lf 7449976939) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 48934106603545) (lf 141303419347121)) (node (node (lf 29139004465171) (lf 16912539772) (lf 29139004465171) (lf 29139004465171)) (lf 9224227823600260169882) (lf 1826911) (lf 8523849851)) (node (node (lf 10478164982626875818004) (lf 125355869110316) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12027664488512300269574) (lf 107598678058756990325784612) (lf 3162371)) (node (node (lf 95119098552453) (lf 14362992726) (lf 95119098552453) (lf 95119098552453)) (lf 62128917192781) (lf 68726792478821) (lf 3227973))) (node (node (node (lf 10268778629) (lf 3473785) (lf 10268778629) (lf 10268778629)) (lf 16174686383) (lf 14564368537) (lf 1007715)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 34638576148527) (lf 122610245099679) (lf 114852675792889672658419804)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 972891882010476680) (lf 108203214755541699262988326) (lf 3162383)) (node (node (lf 88859811120685952352403462) (lf 126458065109076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5839167571) (lf 139104127639781) (lf 3260753))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 9224371956933029675162) (lf 1728691)) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (lf 1564833) (lf 123710025212113) (lf 141304358985951)) (node (node (lf 10805829789) (lf 13087752250) (lf 10805829789) (lf 10805829789)) (lf 1794243) (lf 62129454243881) (lf 3522845)) (node (node (lf 792726454291169416) (lf 131956697071716) (lf 792726454291169416) (lf 792726454291169416)) (lf 51133264076869) (lf 69826572574767) (lf 3490139)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 122610110881943) (lf 111225898279995991999184976)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 450601) (lf 123709890928845) (lf 7986798679)) (node (node (lf 10404368998033204142098) (lf 138549740404776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11953868503918561476612) (lf 15772459235) (lf 70926889525345)) (node (node (lf 1351717) (lf 15302418532) (lf 1351717) (lf 1351717)) (lf 14832738445) (lf 109412288176133265261609002) (lf 3522869))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (lf 16040452263) (lf 6510288981) (lf 8892402629997261095088)) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 2072763) (lf 69825498701911) (lf 8523833451)) (node (node (lf 14832345237) (lf 139649520484396) (lf 14832345237) (lf 14832345237)) (lf 14027382981) (lf 1062977070778040484) (lf 3285391)) (node (node (lf 125905424130181) (lf 15302516836) (lf 125905424130181) (lf 125905424130181)) (lf 12396644407632502292496) (lf 62129722662989) (lf 3227975))) (node (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (lf 16174686381) (lf 6376104027) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 69823216705567) (lf 9371954918371161129118) (lf 14020088513050675347548)) (node (node (lf 12819095707) (lf 548918) (lf 12819095707) (lf 12819095707)) (lf 1044953874766004360) (lf 131407143297191) (lf 3293455)) (node (node (lf 127005338427555) (lf 123159664394326) (lf 127005338427555) (lf 127005338427555)) (lf 6107586579) (lf 139104396091597) (lf 3375445))) (node (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 837768498751226002) (lf 53332555816989) (lf 958549)) (node (node (lf 963857191877664902) (lf 138548935098396) (lf 963857191877664902) (lf 963857191877664902)) (lf 2105521) (lf 123709890961617) (lf 140203773386943)) (node (node (lf 15100813471) (lf 117660227125306) (lf 15100813471) (lf 15100813471)) (lf 1679437) (lf 7047258153) (lf 3162407)) (node (node (lf 1044931881915941000) (lf 138553901154406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 102762974708232082422267924) (lf 132507192090855) (lf 3293535)))) (node (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 8191327264458147414166) (lf 111225898279995991730552880)) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (lf 434201) (lf 123709890863261) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 102266124582956) (lf 981871590655615122) (lf 981871590655615122)) (lf 13758931077) (lf 8634112179769926238370) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (lf 647239) (lf 15906726059) (lf 3359035))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 62125695688749) (lf 123709622509781) (lf 974965)) (node (node (lf 86321931657363) (lf 102264782405656) (lf 86321931657363) (lf 86321931657363)) (lf 2072757) (lf 105785658223678075989245982) (lf 8255135803)) (node (node (lf 2214846487) (lf 13087703092) (lf 2214846487) (lf 2214846487)) (lf 14564335815) (lf 1892455) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 16107823216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027432081) (lf 62129722466349) (lf 3244363))) (node (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (lf 16174686353) (lf 104576584825608357357961242) (lf 2023651)) (node (node (lf 7822230220957885309060) (lf 10469425180) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325103) (lf 53332690018385) (lf 1153060609606910172)) (node (node (lf 14966841503) (lf 14227767350) (lf 14966841503) (lf 14966841503)) (lf 876623) (lf 9076843046387410583718) (lf 3277079)) (node (node (lf 3288670247) (lf 138552827412566) (lf 3288670247) (lf 3288670247)) (lf 14295916691) (lf 9298240007368015970476) (lf 3490133))) (node (node (node (lf 1187857) (lf 11275395112) (lf 1187857) (lf 1187857)) (lf 11363716796102272647188) (lf 53332555767837) (lf 8389566517)) (node (node (lf 88520954929301) (lf 11274731560) (lf 88520954929301) (lf 88520954929301)) (lf 565315) (lf 8302034753247350751392) (lf 9445881521099197104318)) (node (node (lf 10805780625) (lf 131953878499386) (lf 10805780625) (lf 10805780625)) (lf 5436448781) (lf 128108608659625) (lf 3326247)) (node (node (lf 58827831877675) (lf 139654889193596) (lf 58827831877675) (lf 58827831877675)) (lf 990910679573217476) (lf 140203907735727) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1761367) (lf 9372026984762365821102)) (node (node (lf 9731940489) (lf 442375) (lf 9731940489) (lf 9731940489)) (lf 4228309043) (lf 51132995575837) (lf 1040503)) (node (node (lf 972865490711134344) (lf 13892911144) (lf 972865490711134344) (lf 972865490711134344)) (lf 1630403) (lf 1859683) (lf 70927023841393)) (node (node (lf 2886000675) (lf 14227767363) (lf 2886000675) (lf 2886000675)) (lf 14832771277) (lf 132506789388457) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 1777753) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 16107044871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11585104751532957909034) (lf 9298167940976811278492) (lf 860249)) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (lf 125908377182341) (lf 107598678076773038304280644) (lf 17249050849)) (node (node (lf 99517413499043) (lf 14227767375) (lf 99517413499043) (lf 99517413499043)) (lf 1827023) (lf 62129722712165) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524526761) (lf 14564384921) (lf 974947)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 16980025501) (lf 123710025162911) (lf 17114816731)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 14564237449) (lf 61029808365639) (lf 3178761)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353681) (lf 132507057873125) (lf 3490125))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 3959873587) (lf 14967070931) (lf 2056371)) (node (node (lf 84023517438318590189256710) (lf 13892812828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551866543) (lf 106390194929471084095471648) (lf 115457138711704186634616894)) (node (node (lf 53328528777233) (lf 16107044918) (lf 53328528777233) (lf 53328528777233)) (lf 1925325) (lf 7047274597) (lf 3244315)) (node (node (lf 128104984289447) (lf 138553498501216) (lf 128104984289447) (lf 128104984289447)) (lf 48933972369477) (lf 69826572574827) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 11068532859376786292748) (lf 103367511405016791359471638) (lf 62129856946257)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 93696104730988573316399126) (lf 139103322218715) (lf 8523800679)) (node (node (lf 32437539397651) (lf 125355600674856) (lf 32437539397651) (lf 32437539397651)) (lf 55531042086981) (lf 7181492323) (lf 70927023743073)) (node (node (lf 11476983971) (lf 15033172035) (lf 11476983971) (lf 11476983971)) (lf 15906480325) (lf 7315742763) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 6510288983) (lf 132507057660081)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 1532085) (lf 53332690034775) (lf 8389615723)) (node (node (lf 10478164980977407000588) (lf 126455380754476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12027736546106338197510) (lf 107598678076771388835266596) (lf 3195139)) (node (node (lf 125905692598437) (lf 15033172047) (lf 125905692598437) (lf 125905692598437)) (lf 53331750395921) (lf 59930565189677) (lf 3293509))) (node (node (node (lf 11342520453) (lf 3506553) (lf 11342520453) (lf 11342520453)) (lf 11879686313) (lf 15101272217) (lf 1007699)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 34638576148511) (lf 140202699612319) (lf 14020102025499227619436)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 1044949476048404616) (lf 108203214782563847118569510) (lf 3211535)) (node (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 6107603027) (lf 139104396091621) (lf 3342673))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (lf 12550840499) (lf 1810525) (lf 1126035161941164210)) (node (node (lf 118208171548823) (lf 125354795368476) (lf 118208171548823) (lf 118208171548823)) (lf 17248542897) (lf 123710025212065) (lf 141304358887647)) (node (node (lf 123705863954589) (lf 12482895930) (lf 123705863954589) (lf 123705863954589)) (lf 1925315) (lf 7047274537) (lf 3178785)) (node (node (lf 1044931881915957412) (lf 138553766936676) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 102762974726248130400632900) (lf 69826438324327) (lf 3211615)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 118211661586583) (lf 111225898279995991999184944)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 450585) (lf 139103322218709) (lf 7986798647)) (node (node (lf 10404369013426501148690) (lf 139649252048936) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11953940561512599404548) (lf 15369789603) (lf 8657969249)) (node (node (lf 55528357404707) (lf 15435874371) (lf 55528357404707) (lf 55528357404707)) (lf 15906480269) (lf 16040960235) (lf 3359031))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (lf 16040583343) (lf 53332287332377) (lf 9445818464107209818288)) (node (node (lf 29139004465157) (lf 94568200896536) (lf 29139004465157) (lf 29139004465157)) (lf 12550840477) (lf 53332690001951) (lf 8523833435)) (node (node (lf 14832345229) (lf 12080037940) (lf 14832345229) (lf 14832345229)) (lf 14564253893) (lf 1044961022799544484) (lf 3326211)) (node (node (lf 99517413499013) (lf 15435874383) (lf 99517413499013) (lf 99517413499013)) (lf 12396716465226540220432) (lf 62129722662957) (lf 3293511))) (node (node (node (lf 11342651529) (lf 3375485) (lf 11342651529) (lf 11342651529)) (lf 11879653521) (lf 6241869907) (lf 679987)) (node (node (lf 7822122132367603810436) (lf 92369446043676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823216672815) (lf 9371954918370892693662) (lf 14020102025498824900700)) (node (node (lf 14966579355) (lf 1597494) (lf 14966579355) (lf 14966579355)) (lf 647245) (lf 9076870068535266394310) (lf 3326223)) (node (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 102157552558725185994768402) (lf 139104127590605) (lf 3391829))) (node (node (node (lf 1433735) (lf 10469212167) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 68725718605909) (lf 958517)) (node (node (lf 963857191810515078) (lf 139648446742556) (lf 963857191810515078) (lf 963857191810515078)) (lf 2105505) (lf 141302345474257) (lf 9445881521099734106334)) (node (node (lf 10805813401) (lf 123157785346106) (lf 10805813401) (lf 10805813401)) (lf 5436448837) (lf 7584161833) (lf 3211559)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 102762974726246480931749908) (lf 140203907735787) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3441003) (lf 4630814725) (lf 4630814725)) (lf 7449468971) (lf 9076798002144061571222) (lf 111225898279994892218925104)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (lf 335897) (lf 139103053717709) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 11543273516) (lf 981886983952629915) (lf 981886983952629915)) (lf 15369674949) (lf 1876069) (lf 17249067249)) (node (node (lf 55528357404677) (lf 16912449603) (lf 55528357404677) (lf 55528357404677)) (lf 778319) (lf 16040943843) (lf 3440955))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (lf 62125695672361) (lf 14564384981) (lf 1007733)) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (lf 1417373) (lf 123710025195735) (lf 17114833147)) (node (node (lf 4228128799) (lf 12080242740) (lf 4228128799) (lf 4228128799)) (lf 14027382921) (lf 61029942616163) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 16912449615) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 132506252353741) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 24740957888517) (lf 3473789) (lf 24740957888517) (lf 24740957888517)) (lf 8855234388183685070992) (lf 14967087323) (lf 2023635)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 12819325087) (lf 53332690018337) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 14362001462) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175328519692063703106) (lf 9076870068535266164902) (lf 3326231)) (node (node (lf 89464347790445215167578120) (lf 139652339056726) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14698602707) (lf 9298226494919463764140) (lf 3539285))) (node (node (node (lf 5435957261) (lf 11543085063) (lf 5435957261) (lf 5435957261)) (lf 12148170917) (lf 68725987057741) (lf 7852564565)) (node (node (lf 119307280490633) (lf 102265856147496) (lf 119307280490633) (lf 119307280490633)) (lf 581699) (lf 9445746397716005191840) (lf 9445881518900173848766)) (node (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 7315497029) (lf 16175145191) (lf 3408169)) (node (lf 10994736874783114616866) (lf 990910679573217428) (lf 140203773485287) (lf 3440993))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 52232775720983) (lf 9372022478413690945710)) (node (node (lf 11879456909) (lf 1105974) (lf 11879456909) (lf 11879456909)) (lf 3691405335) (lf 68725718556701) (lf 974951)) (node (node (lf 972865490711117960) (lf 116559507521576) (lf 972865490711117960) (lf 972865490711117960)) (lf 1728707) (lf 6913040483) (lf 70927023841377)) (node (node (lf 11208532131) (lf 14228676692) (lf 11208532131) (lf 11208532131)) (lf 15906513101) (lf 15638241449) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3260783) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 53332287348821) (lf 132507191877809)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 11585104751532957909018) (lf 9298154428528259072156) (lf 13872528069060857757784)) (node (node (lf 51129505521691) (lf 117659287601196) (lf 51129505521691) (lf 51129505521691)) (lf 8412670172895966150788) (lf 107598678076773038304280612) (lf 17248952545)) (node (node (lf 125906229436579) (lf 14228774996) (lf 125906229436579) (lf 125906229436579)) (lf 1958095) (lf 68727060930667) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (lf 11879702697) (lf 15101272277) (lf 974931)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (lf 1135009372759752860) (lf 140202833862815) (lf 17114816699)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 15637979273) (lf 108203214782563847118798918) (lf 3211529)) (node (node (lf 88858040197222780681601030) (lf 123159530176596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8855446076609906966672) (lf 139104396091627) (lf 3178833))) (node (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (lf 3691405331) (lf 16846151899) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1144019321196232862) (lf 106390194929471083827036192) (lf 115457138711704186097745982)) (node (node (lf 10625473221738958618640) (lf 16912449590) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1794255) (lf 57731273498665) (lf 3277083)) (node (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (lf 51132995625029) (lf 69826572574823) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 11068532857727317475340) (lf 103367511432038939215052822) (lf 62129856913489)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 3691421721) (lf 123709890977949) (lf 8523800663)) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (lf 46734412128261) (lf 106993846205060452603936802) (lf 8658067569)) (node (node (lf 12013854883) (lf 15033983072) (lf 12013854883) (lf 12013854883)) (lf 13758931085) (lf 7449960547) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 53332287348761) (lf 9445818464107210014928)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 1532077) (lf 69825498701915) (lf 8389615707)) (node (node (lf 10478164982626875768844) (lf 131952938975276) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 15503909063) (lf 107598678076773038304034852) (lf 3227907)) (node (node (lf 99517145063557) (lf 15034081376) (lf 99517145063557) (lf 99517145063557)) (lf 62127843418129) (lf 68726792478765) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 1008925627905638552) (lf 1007667)) (node (node (lf 117110136348821) (lf 131951596797976) (lf 117110136348821) (lf 117110136348821)) (lf 69823216705591) (lf 140202699579551) (lf 14020102025499227619420)) (node (node (lf 14966595743) (lf 139650057355316) (lf 14966595743) (lf 14966595743)) (lf 1044953874094915720) (lf 131407143526599) (lf 3244303)) (node (node (lf 127004935774371) (lf 138552693194836) (lf 127004935774371) (lf 127004935774371)) (lf 5704933395) (lf 132507057823949) (lf 3277139))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 12148170915) (lf 53332555817045) (lf 1024117)) (node (node (lf 711652314142883974) (lf 126454307012636) (lf 711652314142883974) (lf 711652314142883974)) (lf 17248542881) (lf 123710025179297) (lf 140204578824415)) (node (node (lf 10805829785) (lf 13893058618) (lf 10805829785) (lf 10805829785)) (lf 1925339) (lf 7584161893) (lf 3277089)) (node (node (lf 1044928033423917192) (lf 139653278580836) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 102762089264516544363790356) (lf 110620845065368920025317422) (lf 3244383)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 122609976533143) (lf 111225344864161882050265136)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 3557105689) (lf 123709890928797) (lf 7986667575)) (node (node (lf 120407194820755) (lf 98967589650476) (lf 120407194820755) (lf 120407194820755)) (lf 14295867589) (lf 15772475619) (lf 141304359002353)) (node (node (lf 55528357437477) (lf 15436636262) (lf 55528357437477) (lf 55528357437477)) (lf 8707854109071898083468) (lf 15906726115) (lf 3522871))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 5973385241) (lf 9445818464106941382832)) (node (node (lf 46731190509573) (lf 98966247473176) (lf 46731190509573) (lf 46731190509573)) (lf 1482925) (lf 69825498701855) (lf 8523833403)) (node (node (lf 8117288054694580748428) (lf 102266661453876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15637995717) (lf 1062975421309026468) (lf 3350935)) (node (node (lf 125906229436549) (lf 15436734566) (lf 125906229436549) (lf 125906229436549)) (lf 15101206733) (lf 68727060930637) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16174686377) (lf 6241869851) (lf 111830139851395718072385586)) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 69823216672799) (lf 9371950412022486253726) (lf 16980599021)) (node (node (lf 12819095703) (lf 647222) (lf 12819095703) (lf 12819095703)) (lf 745549) (lf 9076870068535266394278) (lf 3211543)) (node (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14430150867) (lf 9298240007368016167116) (lf 3424597))) (node (node (node (lf 1433759) (lf 10470088732) (lf 1433759) (lf 1433759)) (lf 3557187605) (lf 53332555767885) (lf 8389566565)) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (lf 17248428193) (lf 123709890896033) (lf 9445881521099734106302)) (node (node (lf 10805813393) (lf 125356808634426) (lf 10805813393) (lf 10805813393)) (lf 6241787981) (lf 132506789404901) (lf 3227943)) (node (node (lf 32438747504683) (lf 138554572243056) (lf 32438747504683) (lf 32438747504683)) (lf 102762974726248130400518164) (lf 140203907735783) (lf 3342687)))) (node (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 9076770979996205891734) (lf 132507192107241)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 1405152774043533336) (lf 9298167940976811344076) (lf 974953)) (node (node (lf 981886983818403986) (lf 13087637548) (lf 981886983818403986) (lf 981886983818403986)) (lf 14295801989) (lf 57731139264581) (lf 17249067233)) (node (node (lf 95119098552483) (lf 16913031292) (lf 95119098552483) (lf 95119098552483)) (lf 909391) (lf 16040943787) (lf 3522875))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (lf 62125695672337) (lf 119311441764505) (lf 958563)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (lf 2072749) (lf 140202833862875) (lf 16980599019)) (node (node (lf 6375612447) (lf 13893009460) (lf 6375612447) (lf 6375612447)) (lf 14564253833) (lf 57731273482311) (lf 3514795)) (node (node (lf 1368103) (lf 16913129596) (lf 1368103) (lf 1368103)) (lf 16175079633) (lf 59930162339885) (lf 3293515))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (lf 1466419) (lf 14832853203) (lf 2023603)) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (lf 17114325179) (lf 106390194929471084095537232) (lf 69827243663423)) (node (node (lf 1318945) (lf 15033172022) (lf 1318945) (lf 1318945)) (lf 1695949) (lf 9076870067985174806694) (lf 3490073)) (node (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 14430134419) (lf 9298240007367613317292) (lf 3359063))) (node (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 12148170901) (lf 53332555702301) (lf 7852564533)) (node (node (lf 720660063086346376) (lf 11274838056) (lf 720660063086346376) (lf 720660063086346376)) (lf 680003) (lf 9445746397716005126304) (lf 9408965512754617893054)) (node (node (lf 15100813465) (lf 139650460008506) (lf 15100813465) (lf 15100813465)) (lf 7315628109) (lf 132506789404841) (lf 3195179)) (node (lf 129204361715875) (lf 972894631594852500) (lf 140203773485231) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2401384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14442aa4bab8b0614c2254c05501fd128e254836309452cfe0268b3e97530c2c1a94ba78a22144c3034ba584b2014c0f84ba384c609ea5d0c6ab0e0e1b925cfc6890e221a9a395c8510e5600023d5c8410f552e76344856f0d4d02ce05980b902cd2e6e0af84e897330414083809701e92e5e02a81f0972b211c42488328e9321043a44b938d3217dc2aa4b918d3214643364b8f8cb2174c36d4b8d8d622e2e24086ce8f831f041ae4b898cba0fea5c3c3d7087a0ff25c2c41d067e108a5c1cb7517032c2c3674b7f850619ac1ff4b7d80aa05d40838aeb018602ec00a4b7b8cee193c32986d316f3202c2934b7780aa0d3a5bac67908f20fc259ac32f166a155428b837096e719341f84b718cf21b4c5b7cb0b07e12db64b5852496d71b34563ca5d0c391e16120878500d5202e563880a8ebf2acc3af4b698cee16c43664761853224523a0c7410ec11d363a6806a929f2d344a74b678a0e151a511ca2304f52d963538a1116352d8e2bb853296b72d6c48a46bd85761af25b0c19305051eee3dd835c96bf234c14a896896bb1a2c4b44b5b852625a25acc5070a492d3e295865107e51af635e8b4f129d2d5e34389f496ab161c2994b538af614ca5a8c2570c712d3e35e8b4d852225a25a5c5890c711ef618d8027072d1cce1ae87330f791e360df854a8e7b0c8429a473b8f1a1e3c39d873d10b6202c369864b0a4d2cbe288857b165d2d26288869d065e15e42ad4af18d621c14167869115e21b32403c677100e215c5a3c5270c961b32567c677159d2d1643287de968705ec12a82f8968315bc2d886a714261b3259fc1b303dd2cf60a7808d00f12cee19183fa9673144418e85790a692cde0d983250a692cd625e8b3387ba1062521ca430f352cc61ec83fa965f068c2994b2d849201e2595c5c51653144c2984b2781960ffa592c04b063e0d3a591c6610ded2c8612d824b00f12c7e1e18078963b02341158078963719c4283852696330ec430e4b178b020cc258ac6ab0d9928b6131827b145a1b32589c15302311ba61e5840a8dcf1ba432186e696231adc15246498c92193c3724b0f8bf6092431b4b0d846608ac0f84b0b90b62c2642487d695ab093456a4b07898a01e2582c23103e12c0e18e85309603179c3094aff865e108a57ec5150a652aa63dc835c9307260c5544afb8ac21a9a57cc29112b92b560cf81ea95532aa42c38ad485bb0a4446d42db85b60b7257bc4b30dc92bd656488b695e70efc226850295e31b94577ca5910a92bb617082e300f12bae0f8818703e52ba6389847909d129b6536881095cf09240f84ae591f22b8e14888fa95c314442984adf835209440f94add871a0e2c36d4adb8d7a1b6a56cc6990df12b5e554834f06a20c641e34ad586be0e841d1832706951ce639c8ad3908a1a9a568c32f0d3a107a567c6ab0b7a1b32566c3db07fd2b2e35886ce95930a4445c4a31845a28c23c0c2110f021b32563c83710b92b1618e8534958707340f54ac18a0e15942954abf8522256255ec01515770c0c182834e95730a444a84ab78522257a16ec2dd00f12ad640588370fb12ace400885e95630a4448c414d8452053403c4aaf928e2ab6148896095572504148895a95530e841d183508ed71d043b54aa78faa2164418478190ba20dc3c04a119422201a552c24700f12a8e4188aa190b2201a54fc1f303e2061c0de4a9d8576273a54dc3d907f92a661a8834f07060c9a53fc6670a2a29fc1ff4a9788520f2c1f94a958ba2094c1df87270c712a4e1978350952311ec21983f6951f1d5c3b1c8530ec52a360608a7c9517093412b892e9513112c05f81028eff214c3bf4a87943e2112542c1a91255261e4c380149507199c1fd4a819126269c03c4a7f817e005253ec3db014925ae4248808911325ac444801494f711340bf810494f3095c3184a7782fe242a53ac0cd0896040a539c587036207ba538c2570c6d29be3708a590ff129b6432882e94d70b3c3724a698bd2178c533c06b06ba1d3442987b894cb0dbc2524a638cbe0a0a3ffc8010ffd29862718a5f90ae21643fd4a5d945620c252dca59105d205642488148f2f1d043cb4a5990ca218a52bc849108d2956288857b0aad294e514884294a3054404f80ee8e8712cc3a187df0815293e25984e2949b12ac3704a4b90d21f8e42487e294931d043c94a4787ae1062522c6570d9e20e4521c86510a9290605f83db07f928fe24386ce947b064c0f94a3b8e860f2451cc8390cad28de12b816f05f11d1603580450e9621443a24a3588da1b2a39bc06b0e6e1d52519c48109c528c60c681d694330b8c12b8079009e2862517c30b07e528b650b885a8e7f1cfc3ed4a2b90b2215a514c86510211e5643287948377001400781ba944f04bc095805d021a042c512c00100d61cb4429874c8e630004397c7310e5d288e3c78a21906e202a50fc8590fa92876000835d0e5e21043dd4a1b86de129a50cc1f103e6061c0eb4a178e761e3250ac6b10d99284e42b8a1190b221123c5c8590f151e163a588510f09283e36186c506e10db61b6801487df0fbc32083f6838b07142f48548941b0eac23f84e888e711cc25684e2941710b421c88c69413271421689c6940f258c502c56912c9280e4f0856913c5280618e83fa93ff27fc4f4856913d527fe2b7856513e127f64b0856f12c9) (q (ReplayFast.packedGroup 6 0x226c485858904ae2df2431c29905221b243ef85610fb6128c5dd883900aa095c0f8803f16fa11144ae47db889a1c9c1df8501074a11743ed86370c720e442ca8a2c8fb70e9412b824b04b621ec58389088e8719ec21486a7130610a41e582910d920f8c3ef846d0cf61d0c07f80a707e21f6c400885f0d9e1aac4b447df82ea05fc251474381ba1584214829908da0f8c33d86c904ea1f7c12b874303e6128c2268107012e00ac06c47df8796245435586cf10aa216c43288490fbe1f5c37483f10966029c485844d020d1d0e01e80dd0ac210a41e582910cf6095c4aa896916fa1aac22686cf12be1d0c42a42d985b21d561488964893f1a145ae42d988da19ec38785b90daa215c42c88450ff62154432886301660b6424f868908521a9c148895f12d21aac25986e10c1e137a24fc46d053602cc16c86c907c6128c3aa8a03086623244e9849f053216044854a0388da0a6c05982d90d920f8c25187550cf61c3c2dc86d510ae216442282991592280c4848915093e1a1457d4a0388da0a6c36483e305b202cc25187551592160457c849f888a1a741978a1b093e117e22f845d08311d5633d870f0b721b5442b8859106221544328863140629343aa8433140d1d562dc870f113226b44f389e10d561d52526c68516ad281e33d870f0b721b5442b8859108a1a9c1488a06940719ec38785b90daa216c42487d710ae2164422885510ca1f7c34483cb08520a6435383f1140615a405388cd13ea243c0ba84b300aa03fc06e840a85b30a6c16c8ac88eab1a142f385690dc21b8c30986150292020c11d806b0eaa1e8c3fb87cd09720d5c1d94a1b87160e141a44a0f8bc2293216cc46d0cf61c3c2dc86d510b621243eb817f089a0b6457c83cb08520fc405381071307015441c42d987c605fc226898314360b624c1c6c906be0d9c2538299120a01544c180c3020d1e8601e803b14f50b66236867b0e1e16e436a885710b220c442a886510c602cc13a8839052201540bf844d020e16e438786c912d222144ab86ab0d0a283c37086e302920b6430a86190ac2281c1d48a9285b3081411f823b00d604cc3a882c710520a843d082d8941f17842f389630d3a16041978b3507160d3a059c0b310730a44404c29911f51a7e18183050691126e12a8aa487ef0f0428040b381661c7c24d80b305360f8c34f8ac909d613cc27b82050d9209d441c82050d9209d440483f700de013c5cc43f787420fdc576824700aa041c0998a0e907313cc27b8839009e2d0c08382df02660b1a41cc4f707420fdc123805514f600f407680788d3f0a6c56480b3040a05fc34f8255048e113441c4aad968a210a516c37114370a444aa4a0f8df60b1c0b586c715b2180a41cc501074a131c03c8809807a00ec082469f8d9209d40bf82f905be0b1c09a86fd157e0fda24dc0b30536081436482750e36095c4048ac902fe0be416f82c7093604d437e83f7074e0da431a869f0bb91bf602780908df71bf432c86fa9013095c38d86c904ea0e841e284f715920fde17c82df05c20b8c1638079026620220b5c365143502ce14d80b307ee1b241f18299094605ac5648ae30d3f04cc09a869f101300f401d80fe8d3f1c7412b858502ee0be417182e100f2286402785111726041c19d809082ef0e9c1d0863682d71c745dd84a302ee05ac0ba88b310e6230c12b8079175e0b842fd85cf093e283c22e86fa87ef02cc55b829b15921c7423682990e221b241f184a30cf605d41fb88471092216c56586d50b7a24344bb825705be0be21fbc6c907c6128c0ba846d155a10cc14c87110cf6066c2de86d50522215442d8865109220e43eb880907ee1a9c516869f0ca2147c1f6469f8cf61a7c2964a2d8e3a23ec12b82f905be254234fc67b04c61ac451683e90cad0fde322869f0a4d02ce14d80b3159102ee2b785270c8a1a9a059c6c907c608145da846d156e02cc05d843305321c4433d83f705222eda1fbc0bb032614e41858711086619ec148827912ca0fdc2dc8ab38fb62acc36a47d5908e2114424885910b61f544fec6cf0c9a0fb205dc4330e2219ec25486d501760a444fe40bb90b621243eb885710b2211435382790c8e0fc2059cab708660f8c05980ba900f0ca439dc3cb081912a62de85b913d502ee236829105321c4433d896513fa25842dc873b16f61b54403827b10b621640538849108a202425440b388da2adc21982910d920f8c251817517760a64388867b110a254c4ab8959110e259447d8bb70b721b5442a885710b6219442c88490fbe1fec42287d710122ef429d86990a222ecc5dc81a30366005405d8bb1061612a434f805501fe037407480eb00f2257403d83cb0dd210345ba84b506520cb41a687af0752214405984e889531c445de86990a762e7c353864509512ef650389630d0e1a9a059c76d01652eee1b0836b093d2ee6236843305221b241f18205176a0a64388867b176e14ca5d8c88712ca23ec2dc86d510ae216c42c8849108a1f5c1f6864707961a9c4ae8a0717620154222832f15ad2ede2b0896511f616e42bd86d512c6215c3438738976b0e442ed836f093d12a636484a302ea25544ac888712ca258c4ae88fb0b72149c4b0857b0a222ec45d9807901da12a25d9c1d10c02155a5d8c255009e03fc0f98aeb01d606cc00a4baf80f217ec2c18630975b) (ReplayFast.packedGroup 6 0x240621689aa91c3144c33648bf80a20f0c04848af87220e3420048978a121d923a9c4af09661f0439987530002142c3b248938cc60ffa446c10701fe10fc07a488b8cd610022acc5590cb6157243fc01110a121de181840090cb0b8450c48598e1e2aea429c66f167900564538014907f226c41f483d915620f241dc873107520de4438836906b220c41a48519126261a414c8971051209e4518826903f21dc40f481d913e207240dc8af1035205e43d88168feb21fc3fa484987462a5a1b8c88f06e11e8e44687a2860b01041824841807e28c2198c3a306610cb61cd832c86570e6c195432d85fa0cb2195c2fd06550dc644583708027004c1b8400980120dc2008c01106e100564cd8014907f263c00a483d933e005241dc8bf002920de4aa8014906b24ec00a482993160052413c9970029207e4708014903b264c00a481b9346005240bc90100291fd648f80148f47260400a436b86d60052182c30500290c1e183801486c30d8400a430386060052184c309002900063d180008f131e8c3c4477b8f461dea3b8c7a30ee11da63d187688ebb1e8c3ae435d8fea0d72035c7f500d51eb63fa87ac8fe71fd43f947b58fea1ed2400c829104d1f2e41487ca8eef21043bb475990821d623d9c8410f651ebe4298aa88e5b214c39647a990a61ea23a5c8510e951dce42887728f4b21443d747838f4a1e0a3e8c8490fa11f3e42c87ce8f7f20043df474f90021d3a3f3c8010fcd1f0e41b87c2870320dc1c047eb906e20d23f4c837102d1f1643287c488b7219422d4657907e195a3e8c83d0cad1f3e41d86568b2720742c947c59036164a3e1c81f0b25116e3f4845a8f7f1fac22d43d58fa20f523a9c7cf07a90e063e183808e9f1f141c0435d8f7e0d72035c75300d51d2e3a5806a8e6b1d3c03540018e6a000205dc67101751a7e0bb869e957719dc5a04a998cfa2d3a3eac6790fa91ee61cf87b894ff0c2453f474595762a62019c0330e892cf62168b9e964b19c45ce4a918ce62a420e2c69503892c762c48ba496371a645d94af382fe2bca58bc44b16492b062b28b1a952f0c1458b4a958ce62a5a539c05514e529ee3388ac0839700dc0e541c7806e071a0e4c03703910f5617f83d4876b0e641da431585f60c522f7c39f0bdd17c61cf85f089770e7425d44b9873a12e2189c2fb062501160198044808700cc021432d80720cb2195c03906550ece1cc83b281cf00d407340e5806a0392528c3a7174d28f61d38b1c94130e9459e40578076015a1e3c3a1078d03d601e80f481df00f407740f3807a03ca301c3a70c05075601f81d483af00fc0eb4857952a2822269c3a509a518161d386048a370c2428d44d7874a135a268c3a509a113561d284d486630c141984607874e181a078c03d01e11d8601e8a508d430e941d08bb48cf702cc15e82af0ec2280c35286a1085210cc212867a90230f0403c467b85220f8c33d82751072236c4a8895f12ba121c565805515e628f442a8a7b020e25944b4886501d6204406c802b03e607ac2c38581037e25844b187d78bce141c2a4476185ba121c05c87608f272dcc3674761852219ec41c8a0312a22b2c42b886110b621643d28849108a1e4c3eb83f10c8e01543b04a3d8e3e130c27e47618d4e1d842b08a3d04f52ee634e832f0aa92ede1978b768ea31d440354af38e4e2bca11bc1d1046d1cb63968000808f011c0f54bb589f626ba5d8c5730aea27aa3cfc7a50f3d1e6e432879a829b02340a64a398ca6149a401c6270df51d964328a388a1f000428787350f46200a397c11300021cbc3b247b986ba17bc3dc885310452ebe52c88429733013c37e810707262df6013806296f710a421b88c6823f026408f4b5d88c2117437c4b578e1e1c0c4fc4b4d8bf618d259acb6f0d9d218e14d88629593015408347df8bea1bda3d0ca130d951db61c283910c69064634385690d4d063e0c8818f0cd91d0e16f86fa8baf1c742fb8630842f01ac0b3874b10a21db2059c0b31592280c10b8ab0845b17f437b42178d920f8c3a1844d0fbe09d441c87a1049a01540838a7b012e0af40b580d9000e06ac01381f303d6161c2c081d7045a085c1c885d696470e941d085008843284c367441b883619742104b078d561b3a57dc69d065e1082571c35f06ce129a56cc0dd02012b260598ac915611d46414875095931b241f182bd09452a962fb8b23172528b6219843711911d0e1f1874314592a56219842913a52a4e18583a906520d32526c6890d162572516c6c909460af4558474395621d0c41c47db8d561b9234fc69f0fb51d0e3a1805514070a4414d88b88e871b241f1872704a61d0c2c48a951406281e0d581f294070efc2c4863907220f8c5018441064e281c1a6432786060c9a503c637060a0104198855303e1280e34f832706a5260e2be85f70c6d1d0e1af83670e86234e09084a68e870af447245c98bea172431a42d981d61072059c29b01661d0c16c484787960fc23b0c65504ee0fc239cc73910ad1d0e3a187010e221c0c4f389c31346234c0bf844d077e140422e8761108e1f6a3b0c5890ec1211e12b87608e87127c3a1846d0cf6211c424885b0d9e1aac5a64863853222ca3a1c74315911f6e31b8639072216541b847438d920f8c3ef867b05321d0c43186a7084a10cc4c187db0b1220e24c1c4a31776))) (q (q (ReplayFast.packedGroup 6 0x339617085fb0ded338e33b85b119c114b6365885b12d614b41f48a4499c3141c2b1852699bf0a2455d4cdd88da057c2714cdb8d1e12cc5a28a590dd20a2c57b4b838cf22e0a3ebc68d0fad33665158a3f8cf228fa66ac68d19a91d7e3af80f899af28ac5674cd58bce21545148cd099a70994167828c99a3141c2b18548999f01540f94ccd80a607ca665c0c70896100a664c85d0fd6215452c85630bce036c26d86e0998f04040108104947328e413d4cc5804a0c9a661c791142e1cfc42d87929983121c21540af817202bc4624cbf890229825c5c6ab1715265e47289968abb1a742c0832f0ab92ff6362869b17f932ee0098cba81330f8404c846a997b0a7447c4cbb802200241b8827317bd32e655f893e996f2dcc3654cb58d5a16ac36643f387e619442924cb3837e07aa609c509182532c6053827a96f32de45674caf8d3232ba395c72b0f4e0c4a508ca110a4d32be30082e10ded052e083814b020532b602a8350995715dc5704ca98be6145c5dc4ca784ae07b20f0c1e10699329639383bf0c6d2d762888b490ed22ee258fc98319462c7a580c45d16ba2c0437a4ca38bee1a6437a815b0ded328614a88ba993f1ab42d786cc993b246c2de89769937202c58a4c9982b203ba20dc4c30832106c33183df01de055c37c46ed865e1bb25e0cbc10dc5325e4338aa10a49311e2d88c46992b144428a81d6992705d40638100992319741ff4ac7958e1b52647c64b0d9532363828b14991717ac2f28a6697070f2c23c8b8294c329843674c89804200ac0f74c87804a00bc0f74c8582c628ca641c1b10a6532062b1868d0bce2d9a3ebc5630fad31fe3d086a698fb03345bf4c7b869631e6185852498ef107c20c8159012e03ba63ac38b064d31ce083809701e931c61eb80cd07f92f461e584088b4b16945e84c6f87ae0fea54bc5e715761b9c3598a9698db2a8c2924c6b8a2e19b2634c0cb07fe00940814c6789220ff2632c6b50dc12c9e18f8b26944b0ec4512461b8472186a631c6510a59318631c862f0456181a62fc329081d29b6536854696030b8430140db8e1a2c0206bc0d7000a036a55ac525156a0fb262eca5915ed314e1418b7f04e209bc6294c5b8a22156a62cc675126e19bc15d897c98af10f41ff4c5588960ffa629c325060531464a886b112cd046e15582b10235313e3e8885a96df19e4058848716de28fa626c23104661bda625c64707960f3c2a5872d0f620caa624c3b9072d2cb612c8b2c988f2e9c2924c4586160d2a621c32b0f661eea620c14b01dd028605080f4902313f428184c7102124ee449838b12751d1e18987a90e8d30fe18e85350cce0ffa61ec2b911b930ee331841898731b8452dca5b0c2530de2ff86f6986b2c54619ca5d0c2930c661485bd185f288442e86cc985b1a3c25986e098571b3452e8612983b19e40588487183a28fa614c5bd17751da611981d48b1b149432883ec82270a9c04a82a5054e163408987690f81309e33c83cd08ea306c3674c258b7208f45b54a6f94de137a611c8d9057a245a610c1b70fe910ae215884694d3187430a83b1075629a260fc10f027d307642d8b0907dd306e42d8b0907d930662f086e0828f0cbc4e9413b8276051c2714823904617ba400c4b90bde20043f84c1784d2142c3e74a3f8d6228fa60ac5f50d861bd2609c7bb0a161cc2410c2530cf5170e16786e286bb170c1ae8820982317943714c0f85720adc46b4c0d82820a9a605c399073a137a604c271106d301e17f82fb07d9301628885790a65300e0538a2e980326c44c8889d14cd2ffe5f58bfa97fb0f743364bfb91662fe614a88fa95ff1a7457f4bd38bc6151a2d9cbcb17a616cc3d74bf7937e004c0048011107921fe4d3887e97eb173436d4bf3929617344a34bf18d121ba25f7c68b12692fb616b82d50e992fae14e8be9852622e25f3c16509d12f9623784e297c70e641cf861a97c30ddc1ba83ee97bf0c1c184866c86fb0df41f74bdd875611dc26f4bdb88a612e25a0c2ff05f60fca22dc69d0af22d02229c3cd08a60fc209fc3cd08de12bc22d413d827a04fc3724bd9873e0e743704bd785fe0c043b24bc78d6e12dc5e34bd58d6e0b442f586e297a72f2c297830d0f5d2f3e4828bce97a316cc3dd4bcf8012004c0088816979b179c34686e097971694284852697930f3423783f0978f0b4c3724bab86322eaa5e2c3190af214c25e1c109095611aa5e0ca5b0c2921fe004887e977f043415449978012265a5dec5d50b9628c649f8a309777065c2934bb58b2a180a5d9c959002600240088836974f2a8c30a4435886a02c423d83f08147028c3364ba58d6e2bda5cfc1b70e792e7635b8aba969f15542ad82330c092d06197851116921554119860503aa16540c3853294971b845258408967b08ac3014af78d1e2bda55dc68d0bce1b8a554c7350f660cb24cdc0091335054e0a9815b08d52a5e25784b714cd28660048a189463004c008800910691bb620d841f0dda28c2547c26f107928c63338554944b0eac5334a198022004c3fa49a3812a044c54780e4933f0cbc2aa86670831266e00980111111265e0098011103d21fe009887e932712ac271498f83ee28924c5c23d0c39261e037825c93031a642fe855492ab240c47f8a24813f054404f80f49277198c1fe4901920226ba48fc4391171) (ReplayFast.packedGroup 6 0x35bc4618abf019a2b2255fc4250d920ae4350436785ea07821afc1770d0a1aac42c41e18d0a05dc0f08abf127e35d41af89b31afe26bc2268b2286bf0f8c0bb870f0cde1b241b3835f055a25bc15c88e5147e216c52b8369094e1a9c6688433135d0da62b08369175935fe34286ab19fb1c3c33785b10ade350a668c3a1074a05fc27f41e1934e07844d58cd1136632e44ac888f1ace06c466f82951185337e21f8d7699a307844d583d70d0a1aac0bb870f0cde0e8c1d2856f157e24fc6bf885510b628a452c8a570d4e109420c869d136e25642f38cdf19a1078634286ab02ee35ec6c389b703c221145158cfd10b226ca67ec6ab02ee1c3c3378d6707460e9c288857b0aaa256467e8d1f0b461b3267ecd670362358a0f0c1770e1e19bc6b383a307421a9c5928561136633f418e81e11671361e6bd81770e1e19bc6c381909af710146bd4d8782ee179c355870f0cde0e841d28843108a29645158c2d135e111c27c846d160d0da66b381b10d9205dc304836906be347c15b85da975b05dc1d183a70ac215a45d689b69b0b0f2c59a4d838b6e1224368484986d20d9c1af8849074a0e9c68182df0dfd36062dc86cc9acb0f5c06683fe9203240434d8d649377069c0db890587b60c1a319cb4501ba103a0bbc3a7074205dc4dd89050c66095c6b34d65935e0e8c1d28425120210cc52389a6920b26ec6b28589120935fe15b8acf124535e621284371af135f621f8a46883726ac34d841a82ef35940bb4d7b884a10c44808d7991862c8e0bf8b2282ef05dc55f82b7127d18a6345895882ef24144dd862902ed35de0668c528c5318a4315836906be1c8c2ee8abf127e06c40f980551aeb230c6b7c29512b105de4dd836906be05dc6b785dc9ae716140d88ca69ae30c741a44d6f857632e20bbc58504ae05da6b6c17909fd35ae156893e9ad30a6c46140fd81fa008402b4743874a0e9c3a14d67920a359614989589ac70a4449f4ba78b6a34342b18ba69ac32ec44884d5f928e15cc47c4d499a9233826aec907016623e26adccbd1165356614989349aaf253414889669aab2b946a9c293053224d26a8c9490522258a6a7c6ab15ed35362d8852e94cb0d945324d4b892212745d94d498bce2e9a6a3c637070e18c26a2c5650d4d350e23c843318fd350623c83ee8f0319dc2de81970f0134fe52b86a6981309bc60442238dca088c3704d3d8cc21be23efc6c30fbd34ee50f8a2b196d34e62c185329a6f17142994d35853a23ea571c5c717650b661ef82d881cf1d443ad80e68d432b8c35041d58d3215642aa86610a3232bc0ea4bf78b9e17145fb4cc98986110c27e4c4b809e03fa3a9cbd70ea50bfe17f8c4a98871a346644b018d8a2c0217ec2fd1885340e36386c30d8a212267ec3a3074e15622efc4790cf21c1c35586cf10aa29646168427168a0f2c34784b30812216c58483ed10be1ffc57b82230dd205141cf803509c6137c04087350f660cb41ba874b0f8e179c1da45d98bb20d942ef4753873a1d4a296c6790a5933e633b8cfc941f1a745074a978e1a2a5a534cbe314d1312e3288c4a99931c346644cf18cf2340a2d9c67d0b6528be31f8a2e99b7109c66d43f38cfa0fca65bc679196d2c061b78b0099170e7c6454a2587322892408cb23102130c633b8c30986b1c1461a4a4b8d1e292a621c39d1885330e3828cf08dab19dc36a49fd8cf227f264dc67919852e0e2138b828e570bec39546ed8d321bb24aac87912a930a63828c9a954b1a645524b5d8af22d72613c6771851307e3578c268d771aec60f42138c4a084a65ac677196933de2c38cf899cb161c67b4cd38d22334a655c71d19c92d8e2888b62827f1ad409f4bc58a222f125d5c5cf17552fc62148bf0995315f46544c238b9a32aa50ccc0f1845260628b89809337248c50c484992de266a020c04110910cc6020833097a70f341e780010f6e1f041958bd299f7121c67d4d3383e6089c0eb4d318d761d92697c0c9035e0a0a634cc691a5b052c07a4d2b8116015a694c31d07fd349e38986d09a4b202c3694d2398f20fea690c06f009e03d4082411b8556054408d4413882e104c1a54619810201fc30c4d1f8cb614ca68ec2551999011e12a8046988712cc2578c42967f161c59f4d1b8b0e14c268cc5b504761852594c31d0b0e2ca268bc5b10b6a3446688894c98b715ec62d4d15853623e2689c81510d22e72517c5050ca228bc29a4aa38b6a343455180da9a230afc48b4d0f8cd61062686c67f033616d46704cbd85360a5e14a8934851f32f4147829711f5084e10985950bb5342e5778b9c9a1314640e7855699af335c4334d07861614d2682c6ab0e0e1b822c9c5e303f6164a511c5b50336288c6704d038da6216c584896b0b1929b653686129a030f6c67f866b050533fe0d081af060d27f650f8a2b13f933f61ff83fd061611b42928c2f90161b4252fc163090213a452f86d08dab16c46178ce28da31b5431e86d099f71ac45b84cf9809a0c841a64ce999d22cd2507c32f1772283c20c4cf7809a33d60d981f284f311e434082790daa2c2c5ba4cf3834206bc40d4ba5859e2e92678c6770b6230d264dc677193533be2f08618956719e4058848715660fc2676c0b1090e2cd633c8b3499d70e341934c9b8b62326c6714ce98caa1a04661827a99cf0ff41fd80c10605)) (q (ReplayFast.packedGroup 6 0x1c1c6a74c4b82f6312a516c4d91459270e24a89c297ef1a6c64c422d8d3208b2242c5cd17ed0fd632883f4825b121402f812c9bdb032405e883c992f2aec2838c969bd7037439d451b8b2e146a6f4c9a907960e6c1cf839d149506160c281c89bcf0bec18085249bcb2b741934ccd8b121a846668078933f1a744cf4d33854e04242354c879a66321a6f1c0ed02093786027810687ef11341fb4ddf95762ebc0c84ddd832606946e685b51581376e0d0883c9bb3196c2d04dd786521e326eac4750d9d330e2f385631985374e2dc8dd18bce30d26d6c1970b6a352257ecacf0b7a202c56041dd836236b20dac3cb08520fc2021c04303b9045622c83cf022906960d281a9034206bc3fa41a591ee06d40d2881681cf069c57e4035806a039a6e7caef0d9536ee6dd86ca9b9b06bc0d080149b9709c43fa4b738c7a2dca6e4c1a1035e20ea6e3c3cf0ec937163d58312945b10e451688c493770c7459c89bb07fd370e05e80c9103537060658a7e9b7f19a41414c6991360334680827104de20fc0248c689b7b09c405e828298cf0f6463343d580020f5267fc05519fd36ee42d8c6392d62c2463183ec9b73040c0d081af01d620f26dbc0b7061e2a425b3c56516cd2e9e2f38ba68a5f06cc297419f8356067c41b4db5817a03ac02a81028a5f068c41b45298a5218fc29743ad944a17bc3dc882d075a1cda6d9c66f12cd36c61e583cf01c936be3a2802f069d06660cc8dae9a1f197c68749c38922270a0f0c1e106591da62ad8555030e1da26d7c3110a5536b60db81a7102d33fe0668103050634bc01e81a119fe0c0c1ff4d919b221a9a6d5c0551b530c742c3834e9b4f00ec0814da38b12368a529ca530d4d3696529854a9b470f0c1a84145828a102a6d0c6730cea25026cfc5070ace309a6cec31d0b060d226cdc3a909d12f962578be4849f1ce43674245833e07ac122824f00f136662c489e29b2f06840d7883e9b2b159439c4d93834206bc4284d918ffe21326c7c66f0ce227b26c6c0c90505362e3378675129921de18388769b1306dc0d3883e9b0f00d401c840e975b00ec5d64d7f8ba628c26bdc6710ae61a9a6bcc4b317e135de47e8b8d11a9211e23d80b9108d35d642186a69ae31ed43bc4d6f89662f42554c39b1551303648485df120d044e60681129adb008c017834c9ad703040688bde96671a1c3458b3312c535a668383ec96670a6424f868b05361a0c52688b9166623ea693cd270df12cce222832f00aa16045db898106a20e0c5d984c91665306e00480131835359e36186c50025358e1e189829a7f029c59a455f8d8a157a116c6c30459349e267807899a3096c31c4cbb82f605bc03c4cb980a2041a64cc6c509921bd2376c0eb02050e962bd8445065e01545a486ed069e073c07583a498670c6429a4c1b802220ea5f3c101020e03b4027807897770024008801310392eb60288078965b30cc3664b23865a1e943d34b218d1a1a444b14b1f98362c1a432c8650d1a1a3c4eb455f89921be2020c55f0082155a576c6c311c12afe1fe83350801270e24e89aa937f1b141918534936f0f7c33649b3802200524d7c0090022004c41449ab80220024009883e86470c9419189a786e225be00880130605209e00880130012209a4acc71d065e17dc2be81d4927f096c1e1869e924717dc2be862e920315f45c948e5863e100a461c5d3077218ba432c86513e9223e2d18c2a90cb1a4c4ee48498bee155a34ac6950d262572273cc990831126e1eb84e682ef05dc24d47c382ee32ea3a1c177163d1a860bb8b2c801305dc004401182ee0042009c177002505360bb814c8cf705dc576464582ee2c8216dc17705b518ee0bb886480f305dc03c462987f600b41fe44e7887a28021d3c6450c760e9a20dc5710a4d0e9e2da857117750e96190830287470c74201437789c60ddc27343a18bca1f0a1b4c3b117cd078600087b682ef25640bb89bf05220aec49f41778c5207841b48845145605dc387866f07420da4158896e87431ac436685b9057a248a1b4c84514560da44d781770e1e19bc4728b8d12de25641568d6283c30e8c0f089c302ee1c3c33781910d4e26dc2b78699074226ca1b4c369134e07844e1871f1ade230c2248b22874707844e183a3084a240438f8b231af6106a1b4c1e113860da4480871f1af10da60f089c3074e21241b4885b14ae05dc387866f074a06444db43a783c2270c0bb870f0cde1a0c34c869b136e26ac2b483cb08521a9c4228a1f14560da44b787430e3e26bc5ba82b111ca02e46b543a583c2270c0bb870f0cde1a64424836910b6295c1d089b30ade18a435343a19ace0e8c1d38abe86d31ac40bb870f0cde28fc47286cf03c2270c1d083a508da11e44d7871f1ad90d7e23c8d2683c332e46b3867b06be05dc30486dd0d920784394888f03620da44d384491aed0da633d835f055a25bc15c88e506d205dc30486dd0d920784394817f09b21a14387866f07c628fc350885b084a34fa33dc67b134e33444228a2b175a121c4728d69057224fa668c8c30cf6269c21b835f0d0a05dc387866f0d4e0da465e4bad82ee1c3c3378b06957f14442bd85548cf70d7c33d8d6707460e842c38d708cf705dc30486dd0d920784223872886cf093433d435f997205dc4d986090dba1b240f0872909b2359c1af842506ce) (ReplayFast.packedGroup 6 0x192442f87ff10c21e0c24085b9049e13a43088165024a322c00e898e88c326d44ca88a10cde000638282cf0b721ac41328c8d15e2290c42a886110be042c086810f0f3629643c184b9162209a416887ed0fe21fdc0fd80010f5e1d4402e8489047e0ebc00ec74f003a0842104c2ad12f20aec4f986b112c6099415b892d057223bc45186091c8e233410489e102fe1a2c337846113ae110c3b689f5059e1c0c4008855147e1b3c4e5846d18e12006358879b14b22c440a182d1054e1f6c37181fb021e20023b6c4c31005118610489e11c8e233415b82b9114611844fa872702fe11345798803098e191417c82e10cf61bcc5d688bf0eda2df40834461880a0cc410489e10e4e391c466817f056e24b415d89f305720ab44bc896308c227a465283bf089a2bcc50d8d9d0a0211742534ca58b0a392a230c703059e1a2c3588acf052621544878a5904ae1b8c2f085891949082615d89f3057223bc24084d91c8e233430482b7125a0ab44bc8963132a228c3378711171a215442d885d0f3629644b58d9b084a10cc21689cb13ae03341eb83fd07fe2994185831d071625bc2ee89e908a2118422e820913ea1c7434d8a470df20cdc19982e90c7108262de87110d161ac413282cf16222e8416886e30d4a07ec26d85290f7208241c04d9b8cde1c445c6885f0ffe215452c879b0d16120430486b104ca26d44ca88a31142093c1498561121e366c4fa82cf0c922c445d082d10dc607ec25785ef075a20b427481650e6d366e12b863b0e3a28dc5a182f900f2057c6cd8b0e9a7b196c69e48038e4e14041e2867b10060be2728c18519a5393e34d86f69c9b05842714e4b8526243a724c8cd1c8f0a544b149a79612269a722c4870369312e0538c4a9c8715845624e418c86191c59a4e3f85a61922521c2a714861b3271ec70f16d1376e3558b071bb621526fac6cf1bea1b3271dca2b1542065c5a34dd580360c5264fc69918d52d4e02a858103dd1f2e2888b528743327c3e58dd50f750e3e35b81fb074100a6014838f064d38e659982630d6e1d926e2c3df01d6107a389c4810e2638a26dfc325036e36fc29b4d258cee34946cf498f8d6e0a9c588810b021a263a66bc70719ae3262692c5bd1a4903c604b80f0988300746e248118d861be461b84eb102103ee07d8097188125be18f831712dd30de3618c369c6f377c2c38dab166e068c1824e358cea19c44a34e33997a2bd2718c29512c90dc61b8801300120044181830707f5170e35b85c29c5f121c365885f01621cfc1f74e2d8d621d924d3c7fd134d38ae62786d29c5316e43684e278f561f223c9c679143e28ac3c94e25878618da711c69d07ae19b41378ce6920b144459c8a01166e068c482414385a60a9c0a186e4972b2e543534e218da211f43dd4df18bc637c270fc68b117138762b78d4c85a30b44152821d0dc5212634c88489c370d8c1b785dc9a93001400780e9037a02f407f41e18ce21c242da8d4881c710a41e58bf10812038c0f04e1989021c441274027800a009c07a8c4a990f00946434b478b7a2d1a696cd2d0205369e01e8da69c2f1a643b44bdf836e069c1834a138d4e284c64e4b938ac231ac0088bdf0012004c5dd8661060a15bc5c989b2993b1b3c36886b11939385659c81a7036e0c12709ca7b12ed31ae3618c6a9c231b142354e0f819a11240834e0d836216140f944218e1e10840c84531836210ec2984e0b966e20f2298c6290b0e19a45624323864614c2704c3910bb526fe33089be982f305c18a441d87ba132420e4cc1816219e46604b4b87862d2a703c30b0ac20d32130c26104c62542702c0530699133626686f89c07173c2c1862e8b3f15a42a4422f8b3e08bc3014bdf86e22f7a700c3cd07e12f7e0088bde9bff0e746fe4895935222524d9c6c30d8a00246b389b29bfb0e6c5e889a893131a846fe48959312225453347cb890637fa3b3c7cb0ecd37fe2e086d08f7f1abc23a87be9bab19e43578dd497b32f6435589bc84d309a40fc8b109bfb014c0484df7832629ea093c12702460fc261fc3191bed293e2c48a4e92932524197894295bf162431b483b8016000c41d4a4f80aa2b7a4d3c42f149d18a618e8587036214d461f865b0cc214546b5408b8c520fec18b89a680470c741a783490116015c0118021187d37ee333851919cd37e63558b68992f158c64b46498d6e042c25b8649054d1d86211876108d537de2e785389beb11c42d7c5c10b5e1f026f9c19b16f114c62e785309be314342a34def837e1f5a673c62919cd2de633b85bd16f134de2898d369bbf0c742c38dc1958a370461f4ddd8b121a8457548e5819623926edca5904452b8e2e98ae29b5b141c67c4da381a2030441d4141835e376a01cc039006e152a01ac141012a00d2180c2fb060226442b7852a97bf00240098bde8f7f0f343df4bd387962f4a2b3c23d0acd350e33c8d428b2716a42c94681884e1a02347c4270d1d2ede2c08bb697a7191c5e943ad873e0eb26b7c1d91bb935262b18d488acf159c6d64d438e22350a5a3c677168d318e3848dde982719f46314aa38602304a2c9c6b90b25211e2b18aa2833319f40cc46818d02211a5c5c70717151a3e3478d6e848b00341224bb7888a2eda6a6c6771a990fde0be83f6836b19cc0da4aa980722aa2593c44b164d353e0298da29933)))) (q (q (ReplayFast.packedGroup 6 0x194c4228a1f109e292413d8193145d2ede0668802976b12a45c9c2bb13ed023604680789723095437e4b7d840a1762446c3c90801000e001888c904f000c41347f780061fda00ec00300392dce0018bde95a3000c568496f800625ba5b1c0031c6d18a600186289313000c4c44a0f8006283a5aec0031bb92d4e0018ccc969f000c67349bb800626ea5a4c0031a0121de0018876874b000c1d24b3d800632ea59cc00317cd2cbe0018d6a9643000c66f4177800605da3a1c0030e851a8600186a09637000c629430380060c0a184c00306110dae001836a957b000c55e436d80060db2183c003060d0d860018360829b000c0a6467b800619ea51ec0031479191600186449413000c50442db80060b6a53fc00314fd15fe001857e80f3000c03c4b01852a233a57fc29112952bee3aa894a827b12dc09e84e295e710f420c44e78b120f0c702441f89ce107a50bc5fb05c21bea487c4870cf202e4487827b0f22285c39f885b16e61b4a487c64f0caa2dc229dc53b121d241629d8b3c845f14ec117401d920a0072570ce1700392b5e5c9801c8f971f2c00e4ad19c460072565cc9f00392a965a9801c951b385400e4a8198d60072424c849003929ae29d8c8694ab14ec5da4a0f9bf600724cfc99f003927fe684801c8a3714ec28d49bb937600723b4c76900390e961d2801c93eb295400e49f39ac60072432c53b10c908b6116801c9247248c00e4901920200724acc959003927c65db801c8083010400e49e995f600720eac1d50039275e57f801c936b283c00e455d8aba00724cacc5b0039262e657801c930714ec63047438e8600724c0cbb9003925e6552801c91572d3c00e48a795c2007244fcb5d0039226e654801c91132d8c00e488798460072441cca30039051e0a3801c90f72f1400e4873980a00722ebc5d7003921064c0801c88b7116c00e4237846e007241dcb1b00391a764c1801c8d332e4400e463b965e0072303cb390039180e5a4801c8c032b4400e41d383a600720e8c1d10039154e2a9801c839f073c00e432f865e00722fcc5f9003917f6300801c8bef17f400e45f38be600722a7c54f0039146628c801c8b8b1a6400e45818d3a00722bfc53b0c7515f62bf801c8af715ec00e45798b0200722bbc5790039156e2be801c8ab314ec42045578a76180a0ebc53b03ad15562ac801c8aa3155c00e45178ab60072288c555003911d629d89fe866317dc00e40758aa20072039c517003901b6288801c807b14ec198403b8a76181a006c5770039000e44382911106000c4bc88ab0e1e229c388889b110e00ec01e8295052621cc43d817f001a0a0407f403f8b8a18ba006c03f0076095c0f54003910e000c4da400b88ea3802001c06d00ea01cc0018a8113ae221c01d800d107605fc7074003801a000c005889f055a0aec15c8845111222ac66c881e913f26544c588870d16227c35349d7932a262c443868b001a000c005883f0522227c44186a7108a28ac4eb4979910e0a444bc489f910e0a4c43d8291110600fc01d800b0ac207c40f7825703ba227a4f0c32d1ae2072241dc2951075275e006800300160ab415d82b9111222ac5c6881e939716c430949b58522220a4cac425110e00ec0068003007a002c1488295110621cc082899502fe2144219883e913f227c2b788a6932b03346d3498b8cde22ac33a89798576220a4b1c487049d24b63588d80921f08d430348ef88f22b2a466c17500aa111408348a3889636aa450c47b1c9922362258dde904f1a6c33d8d26803b00746a84811809233d2401c3d7087e0ff23fbc31d089637023b6c79310891c5e0758a748c931c5c56d453184e22a3220ec6af08e21b2a1fbc5b91315082635b8a6a803b258c15682b905760adc4bc88ef13e624b4358820913e216e400e8e49083a05fc337870f0d9a216c58485310852272c1fb8e0e8a631014198869710b227a4149890f089a01546d58107139611860538e44883b392400e820913e20ab44bc82bb13e61ac44b18265056e24b415c88ef13c21c4c42a885b16121074230848112c61a5c33788591c32112c4f485610aea272c48783cb03621d941f685051a0d11864f0841d1c920074202833112c61a5c10489f1055a25e415d89f30d620ae4477866f10b238644f485610aea243c0d880551a3a2b5a20ec42d00390fde02a8e4a803b275c00e89f5041210744f08461084a391c46684c30e3e1a6c451817f07ee3324280867b16020e14408882688c3275c00e89f5083a2784261871f057627cc10489f1055a25e435889630d161a6c15c88a310b227a414a8293119a243c220817f199214c4280816b16020e14413441d857627cc10489f1055a25e4358870f0cde258c34589d7057223bc4518481083a216412789e90ac215d414a890f119a06c402a844503e60bc46f18176883b0ae415d820909b2275c00e89f50d36228c21284330872272c46683d7019a0ff41ff8a6512de1174580841d148e0b6417a80ed0672223200ec9d7056e24b415d89f3041227c42dc82ad12f21ac44b18265057223bc4da899511422c84167870508c21204389885510b61e6c52c896b0c922c4416882a70dc607ec08783ad0cde007421284330872272c46683d7019a0ffc185831d13d227fc6a68207158d007633786b10e2621543cd82a7021e1c1452c86e304d2) (q (ReplayFast.packedGroup 6 0x11340bf850281c71a5c07140878b06021a1b1c6b114850b4635b82d082871adc0a1425d8c7a0972191c363064526260378988938716244e14b91888a308a57ec17b1721170e34885c284131a441044ab78772380a556c7051bf1022e223808a942f1c7450b48e580e22cf2394c44b11c914063648d8a89b31364394444f89b2113a252c4d90949128626c84a0878f13641e344d389b2134a268c4d909a1135626c84d48947136425140018a02000227dc4fb000113fe27f800089fb13f400044f989f20002281c503000105f60be800083030604000416d82da00020b8c171000105ce0b98000897b12f4000448f891e0002246c48d0001122e245800082ff05fc00044ef89de000221dc43b0001110e221800088831104000444d889a000227ac4f5000113de27b800089e713cc00043c5878a0002278c4f100010f061e08000877f0efc00044ed89da0002275c4eb000113162628000898f131c00044c18982000225fc4bf0001130e2618000877b0ef400044938926000224cc49900010ede1db80008e371c6c0004497892e0002393c727000111262248000892b125400047218e42000238fc71f000105e60bc80008e4b1c940004447888e000243dc5d510f500762bc801c94ff004c00880090f45022e33186bf0d82022a28bc581065e145a532c4790e22302a508c39d073e0e643558705187127ce2838a6c93c72d1451484090ca226b24efc39d073610b44298aad0811274e1488956938f26f43818bd89387095c5cb49ad87360e7c2a3498d996a3882199c33b06660ffa4a2c31d089629fa000cab7128a0adc000495f9956209a266c6c5099924a62c0832f18ed242e11981d691d7162466748c98d8a19b23a1c71d0e8521062c18ac4907f06840e7857d194d200613781a105050f961ba83131c4e0eca12ec6430c96284435340019192270c55b89450cde24a44af825d014e031405e80cd11d6271c24383e513be3624000880113c616e438786d110b62c2452b8e450322274c2128293121601542c381f3028f0bc46f1817680032adc4a2825d019202f441f83e513be00040a389e3193e073c6294147956e251412e80c9017a20fc1f289df0a2a36244e180cd138e0314475848718c2029c00089290b721c3c368885b161239144e9814717fa15dc439884100260e3429a43e5956e251412e80c9017a20fc4af82931216365c1f28975839e2a921f2c9c3156e251412e80c511d603344e389290b7a121c40089e30e1e1b4442d895f14ae1a2c2b7866f0d4e25ac283852507ca0ab44ba82650d621f42400cab7128a097406480bd107e257c62d80550b12095c575425d9252270c40089df0b7a0972400cab7128a314c0d882830cd2318412fc5870e79097655b894518a6200412e846d13860ae44758487138e2d2412f83fc90032adc4a2800118a626344af868b138619bc42d8a57135a200435349ad90b625ac42a868b138619bc2128055020e052c59e8177135a141c560852503260c2c5bf82ad138e25d41f289e784ca38b24d6c1d100aa15e40f849ab82f637824c6c5610aca15bc4f180550e3a095c0f889f303a219ec51b80789003216c4b58c530002270c38789e310022b0444cc19310af162412b8cce9003270c38789e304ae1c042be89ab13e619ea12fc9c3057223ac243844b138d09764e1866f0da61ac41568974810f173c18c83b90a72312431c81b7010e0182101ccab110619143a14001956e251400082b911d5000655b894513ce270c000880118a6257c355866f00aa080c12f82ad1b7a25d41678d2d084a112c6318d9904b920064e989c30e061aac657425f93862adc4a287031252064c0d88afd13bd080e62980550002270c0908ab7128a257c4f386c90af209740668b49089631a41fe8cff020e299400782eb167a0bc41568203161a08da12ec9d313861c0c355868b0cde271c42b84870796093c59a8b1f014e0c2c12e866904be09c45228d970a3e14d44ef425d8d16270c3378283055a06c44ba89df04ca147c52240019386314c55b894513ce1c0c355895f0cde10145db86cf10aa09742c08ccd000234bc02a8445065e308c66c8cff0e89000649489c3156e2514381868b0cde26b44c6889904be09b44ba82cf00022002666c25d0af2314a12ec9c3156e25144f387030d5619bc5db86cf10aa29645148c5312be33342c3858913be09744f14ccd93862adc4a289e70e061aac494866f176e1b3c42d896b080a314c4af868b135a263444c8cd913be16f456081931999336649489c318a62adc4a2895f0d16279c33789ad131a22640d88ccd855a333c4ba82570002278a664c57913692ede4e1846d090e2edc4e34cbb9af638ec4224caf814e03344e38857090e3612654c7030aca141c6f94ca58d86393a651c703160d26ae1988701190e08b4362825713550c2628a83089357351c4d54c9f801a01b44244c878b8a0cc437b4c7180da19b212ecabb05121f5a115c22b04b931ae37d86c3120931861378271107d2a3654680c11375316e149890a98a7242c149895e98470cbc6e24c058b9a22225f3c3310de9279621e86009387279455b82bb128923264af82951191133633d84cd00f1022e4e1808a97bf1afc03985f30b412f162be872304ae171c2f98630931f09a44c74b6388962d8a00ec44b00392ee633d86f8945f) (ReplayFast.packedGroup 6 0x144a19ac9e3137a19bc2d88c6d03c50cce24d89b113c626f4070871106b60d641aa806900ce01941998335137216c42b7888d13a628444f9842d127a270444a831f067217145fe83d7150225ba19ac33301c20d6c1ac835500d2019c0328335084a10b421c889511820c7c409890318b61c5e02a83390e2e33fa409c35b00ca01a4033835506b2038419a842d112a0f5c199831f08722304212830b093626c44f189bd0cde15cc14c893d019a0ce41fe85130a0e14ae40a881315422d8429545138b020cbc44d845f12dd0cd662d8333093626c44f189bd01c21c441ce839f066a15842b9856512060c5c18f83390a261fdc60587f914b234144e085c511922b5a3fbc0e113c626f424088408a270c7c32e83db07b20c1c4b785f313fd0cd6199849b1362278c4de80e10e2219bc1ce839f07321a9c421884d145229643ff88151a0a137c4e0846d09020cc42ad890111c6260419a80cf13520ff41e489de8667144c19989b88a27126c4d889e3137a0384388851311190cce199851393a6119449e4333993e2304289844b0fee270424d89b113c626f4070871118161fe43fe8a2914ae20546bd855b1202240c4e98055127a0d4c0668b49066522364f189bd0cde15bc5ca81e28fef126c4d889e3137a0384388839d073e3414436886b0ffe1fa43f581e31372205465589e3137a0384388835b06b20d54034806700ca112c2898c0b085a22541eb87f6902b159440a47f78ab6145c4c0832f0c0208cc1a780ed1759144e07089e3137a11b42408ccb11c5126e62d89e3137a0384388831d08ca10442b0849b1382144c3348339036e14d2289c56108ca278c4de80e10e220e6428981b70a721fdc2d188c114be210615c88e2893703844f189bd073a0e7c1cd83990d5629bc23684810936238c4d480cf111a292a289c5610a2615a42b689b912062cac0d88841137e196c28a88a7965e0a0a289c5c500da229c30381a70f4603041ed88af159619b43628a7e88cb03841ad835906aa01a40338065084a10b421c88951aca2302208c9e3137a0384388866f073a0e6c1cc86a7108621345a287ff09be11b424088e3019e10041e483d7081226a219cc27104de1e8a070c9e3137a0e741cf839901c21c0438f8727138226e4355868513a626ec61c8ce71279078e4f189bd073e0e642d8856f0c25038662d8a6d136203842b089bb0ae615944dc8903077e078c2f98a7083c7078c1df84470822119431b86a10492130419c896f06a511960f183bf088e10442fc833906a625bc22e846509822d745a74339888e1044029833900f22b640a78a7f0926140a0f1c3bf088e10446a7834906a20c5c0f185f90be601e42608a7e83c718dc0f1855481c310442e48a6d1362278c4de80e10986270438189c710ce28ac15b8acf1241038628980e1135126b614e8902903305fc08048158a0e26b2070ca83137210442e489e314da26c41cf839b17b2141c2a38819102a1f9c43489c71382131c32280e1118203340bf8107195f0be4028867a81c30e741cd843101c12f6654189b90822156c5ec8caa905f10c41ce839b105d2f661df80cd02fe040428181590916191434f4a83882217244f189bd14da26c433b839f073216c43878a110c2627cc4e088311066130c2638a2b14ae26a4353842508622304066817f020e0adc5d68921131624b449d8d0294db104454189b913a626ec49e85c90d26337c4f189bd0e1e19bc1cf839b073216e4536864b18552a0e2088447063a160c5958ad914fe124c5418baa95b3117423283fa8b930d6c1ac835500d2019c03286850d1232bc4e044118b9210442898ad9077e0c742c184f91656122c53f45c993c62f6434389b10aca141c4d6881510d2271c4e08813154210442898ad9137a0efc27c8001091629fc2fa86fb029a172431b89210b12367c4814bd993c626f44d886770822144c56c855b077e13e4000846d091629fc34f889b0be605344d4862f0df61a242d189c10e061aac6e78bd899eb0cc45fb8a7e95b30ef424984f891c30f1433d4513889232aa208c9e3137a0e741cd89b90a2626a44dd866f0d121c3c208842508921a9c4608843105f2d14070c40f01c2255a208ccf513a624f420886938aee2382208c9e3137a26e4289870f13521a244dd89d3127a0e741cd8d01105e2d145148693135a10c432888c1082205fc0668ad89a0326e44f189bd073e0e64673861299eb26c44f189bd137216c44dd89d3127a144c4d4839f07321c3c3098831106628ac52b8b25084a10c4460817f056e13f4490846d1c5126ee4dd856f136126ee2b4856113a624f4470c447151a0c7430389bb069e0d240d881b7019a34aa341c57700da2c0a289c9d3127a26e44f189bd0a261a0c2c0869b0ad227046738a108a27278c4de89b90e1e274c49e843b07ae0d6c1ac835500d2019c0328a4719b20cbc34389f31802126c18e849309160ffc53f80d10182144c3d1826f034e23842cc853693e7278c4de839f07360e642d889f299cf16e466fc2b712412bce1978af299b315a4197408f89fa023c27c4ccd94e6240a4f1c9d3057624f2349c693073a0e6c4f14cb5877e18e2657c4c3112932ae4608c9f852a255a634c29312053186481829312ad316e4e9893c98a71a2c4ab4c2384be1e8a5dbc4f90a06053c0c08a4380f219142fc86368d2f))) (q (q (ReplayFast.packedGroup 6 0x2eca1f5c0b912b50e7603b898686b719841ad85d5063214da1adc6c10d7e1984008801300120c0c1ad439b834e03041b04399857628c2069c12101a50d6e36b853686b332f445b435587820d2a19cc4c109f5078e33786b11c31077e14a88d081c319ec170856101c206c468e40e18ac211d468e8b1d0342075a05dc1b1150901ce12a8177048e133c635882680d310cc339871108f21db43534067886619cc3888479142501961cc839d00ca019c034835506b20d6c4f189bd00e6269405d89d30d0e24f4070847908661c4429584df0ac215942b687fb1802240c50f8a2b0362077c18585350a7219a42d18283014e32da070cc610176274c49e835b00ca01a41aa835900ce1a1c1cd839d00e626940f189a908522f443f287e9102a30044f187e310d2271c4e080e1137a06c4156896d0b0e347433d83390e1e26e412b83bf05f22c3c1cfc17300f10ce61cd839d01761a1c03989a503c626a42148bd10fc228ac4e9893d13c60ce44de41e381761a1c4f189bd03c6130c4e08703138e219c51589d3127a01cc4d289e3137a0ab419c896c83c7255c22080bb13a624f434380e100e626944f189bd029a0a4c48181e30cf60b6c4e0896d0e06271c4338a2b067328fc42041e381c2255c0ed82951181076e220805502fe041417c80ed02ed05361e08181000102ee4f189bd03b626c40a689b90e1e02ec629888c817705344dc81db136215bc4f189bd0b62274c49e80bb01c201cc4d2835b06b20d54034806700ca10942148433112a160419781e313d2106468789570cc603ec345800114220f044e0898b104d03ee07d828283c70d6c032806900ce0d541ac8073134a10a444a843303b626c40a689b90ade278c4de85b10b92130c50889c0829b076c0708073134a0d6c1ac835500d2019c032814d084a10a42198895065e156c1df833906a233141c5838d09f2140c3178639098a28f20a6c14d01c201cc4d289e3137a0e741cf83b9077e29943fc8b4514b2314c6ff8d05113633d44e0414d83b626c403989a513c626f40a681e318a6126c2b9890307d6270438186ab138e37a443683a50ffe29921f5c0e104ae1a720f1c57d18c1053618581df0ab605320efc9e3137a01cc4d284790e2229944fe87fa829b0c2c0ed80e100e6077c66283eb03c618dc0a6844d1182095c4d6414d81c2278c4de8073134a19e41ce839b06a20cbc4d4868907962f443f087e3143e21a41f689c708da270427c8503097e05341168a7e83c701cc4d289e3137a0cc42ca81e287d7038403989a513c626f431789230be6078e4e08a7f0e061aac6f484bd07ba160419784410831077e0708073134a278c4de838b071a18bc31c83310bf2270438186ab1bd211040f140bb83b626c40708073134a278c4de839d073e064c05d89b903be156c017832719d60e2c1c189230c5e18e44e085f90e061aac34286e110da21a43ff8a5707d637a45328d7b065e110448181e71b5d0fae0708073134a109421981e38a06282427c40bb93c626f403989a50cf21c3c0f185b10ade20c44198aa11456295c6a6852701760fac64741df81c201cc4d289e3137a156c19c8c5303be0efc1e18a650ff22d1452c8dff138e0cbc4e0867b12f1077e0ed89b10672314c24d85731206156c0708073134a278c1ce86331bfa1f8c43489c713821a740ef86a110921984441463383b626c419c8c53093615cc48189f119550ce62ad8073134a0d6c1ac835500d2019c032842908660ce444a449b8a560efc24d452b93c626f403989a50cf21c446c88a648937156c07089e300e626941ce83a51bfa1f8c43489c713820cc434e84658c8a0b8c208c4c70df50e96197844106910ce61978441077e0d220edccab12ae076c63443338002131c32241db8666255c0ed8291127a0cd60d88dbc8667255c1488293199a24f20edc06d05220a4c49e890303ba073c61140e198b60d6c032806906aa0d64033870100e6269407084330e4e26e44f18c530e3e27044e3886b0fd6078c60087e9086e23041cf839b066615a42a68be3037e076c666433380e6269421b88c106b60194034806706aa0d6421488950b020cbc2bb806d172222ac4c0859501ce14cc0db87a281c31c044f189bd00e6269433c835b06b20d54034806700ca314c070872713722234600871f13821aac4e38de910d2295c35381910ac215d466c858100da240c455898113a61654641893c81c3278c6298073134a26f453287f914b2271c4e086790e021ff452b86a7168a37fc1ad835906aa01a403380650e3a26e444681910aea300448183a5195501ce62983330cd2126c4d889e3137a03843888335135210b4208831f0a5628a440a851900e61e8c4b78465067114ae4e9893d01c20cd44d4842d13c626f4388839d07321fe43fb84de88cb03841ce839b089602fc520846d08c6302c53e86330ff1104662d80e1066a26a421683330cd2199c330865b093626c44f189bd0e2210442b285190fee2cbc60583ff0ff2112c19cc82f11810cd619986690cce198432d849b136210f419a83ff13a624f42328411165e159428c433598b60ccc24d89b113c626f407087110cde0cd44608439111a26e419c856514a6205219cc43d0a26283a19ac31f061610f419986690cce141424d89b113c626f407087110cde033438b83fd120615cc19a89b90a56) (ReplayFast.packedGroup 6 0xadc49985b900aa29cc0f982b905e60ba447a8487135215a42108d430852076c4ee49a980da073c12f881a920b0aec4fd4901866a06c406682830cd209bc59b881a9107220c4008ce51035220e4f7888313a22d2440088af964e206a441ccf3057627ec15b89330b7a0ab44bf86b100aa333c222849f0ac2041c6a1817e8baf33cc47544f1892a1b6a1c1c677188d02561a88383069d023654e88af139a02342b48095056e2494387866f1106241c0d882ad12e224b442d8a57032210942788853145a27142c389ad199e0ba44e944f18cde22bc4e6808d0e1e0adc49282ad12e224b442d8a570322109442e87eb10aa296435885b90ad2175c48289d112020ea430e861304721784278808f0cf61bea278c4f105f20f0433d4901884a140c27c817f0986240446249058bce2f3430984ab075213e22ebc66f115e2734387808d056e24941568971125a215452c85d713a2179c2e1895a8baf19bc45789cd011a1c3c15b89251106241c1568971125a216c52b8191084a21543ca86870bae19ec4ad8265052a231402789c68baf0adc36488af012a0234441890703620ae40b58e0908220be42768d3d16a91046482841102ed023604a8883120e175c4c5402580da15ec0d88535004a00b44088a73020e052c113808c873f11041cf49878362095c17c82e105c62d4a4c2c66f085a3862457c957012a06c42c28257199e262a3a1c5330c6208cc52845d780da06c412f8aa51b7a166e0e788508b3305d408341f5897e22ba04ac957056e24944e481f50b362a744c386c903b215f412b82ad12b625c404a89d10662175c6a385dd0b2e166441d8742812b1ac4132868b0b7a19c43048703059e2b3c1b188550f2a1e6c52c82d104d20a9410485c3028607ec2f085ef0c6e20943ac87770392334c04a80e509660efa262c173098a00021cfc3bf0986053450b839f0001166e4c5895b1352278c4e8805503ea16244ef898513920adc492825713862a7457586c903ae17ec2cd49e383ea16244c289c90aca141c15b89250e16095c54e8ccf03262de24efc1f51106241c2c4805504ae270c5758637161a075a114caeb03ae07c2112c229044a376461b49ab819237924c2ca9d139207d422683bf02fe140c000845d0d3e241c23682b7124a0ab419c89708d3f162412b869e8f5b13f41c280008be3126436d427f8bce296c5ce41f583ea0ab44b8427d8be20c4c3d6882a83eb220c15089cd139215bc33882b7124a241c4c2871512b6099434589ab0d4e1094516842d05720aec54e89c5125a015442a87950f3629644e389d30cbe199413e827f020e0bc459e81eb03ea31344e849d380aa274c08180eb1b260a0a4e9c281017a032442880fb020a0bc45618b3c81f703b407d817705f1271e16482eb05d2041408380dd050232cc14649ab908a28ac4968a9c930b241c4e689c90ce20adc49285b5130a0aec4e7870f125a215452c895b0e1e1ac42b786710d160a5442c88c5084a05fc17c823902ee2dac1d480010956131c10489d0930b241c4e482c9139a19c415b892505720aec17582e911ce273c358870f125a215452c898513a21a145ce8859130e109446280550af2041c14081f2930b1c3c338892d10c21dac42a879b0d620b242da8891130a19ec4ad807b04ca1a2c14a8363054a2164462810b021e07e40fd81f7084a26ac3a8874d0f46029c3b7848902d218ca4e0c10d021e204a4dfc38b094d26f62fd80789377056427e49b98e061b8a4d8c4c3083126b6334827104de097c42849a98526241a4d2c581065e117a4c7c2951189263622084f8931723144c3c29512b525e60b9818100f125b65d786e092af241c441c29312b521fe1ad8bf4846f03fc083844301e907d64b882c704ca0b3c2e18b110bc207d46da82371b26179c47589cc8b370f0c1dc82050a3a273c2c48ccf0c62064c2ee85990b361c442d1888312ae141c2b28ac116f22a844e8884510fe214c4e24957913608dc4c589c50592335c4e848838b321c4433785a300f2255c4b886b10d9a215442d8a5912d62b0444d8883138a27445d2895a92af0ab4555487f97ee19ec652887e927b0efc1a84923878a0002490c5891969240e34d84c30df1240621889c4874b033408043398d6234920e9c55b089a0efc44d8581065e0e94301889f06a20c640e98013175a117c0b8833891c70efc2ad8441065e23241d2850306a2286c66248c98e4e06040b98a4291830f642458a008f6b1ed4415403f8be600fa457c5c517cd22ae34d8aec912b12ac446c58107ae2bca417c3130f561cd23a3c6750336343441c8a03101e01542258a49196220ba022c747008921265078ad09083124c2458bb2905f200c5208d2c80cb01944c6482780ca263a40ac0651be90e8603283a08b4b01942d245af80ca16ba409c065143900d603280348fef0194551421780ca085a3f2c06517a51e1603287848f83019454b411380ca044a3ddc06517d91ebe0328a6686bb01941ae45b380ca16ca399c0650e651e8e03287ae8edb01943e0473780ca1cda3a8c0650ea11d36032874c80d70194035474b80ca1d2a39ac0650f751c5e032873480670194019463380ca289a2e4c29914610d6e15d8d5305762b9415d835b0dae1984260c3191a350d6e1ad86c10d7e00445e784c1146114ae149896489830a44297449b8522)) (q (ReplayFast.packedGroup 6 0xa1c29f87ce88e319cc15d811381d20a541498291085a1c2c45b88f908e2044c42144718d161a9c0c885610aca252c5f9837584ae270c391863100aa2bac485411394b22e943bd40e985220dd414988f90d161c2c21682950c7a03a445b8471129a044c35b877b856624da089c29305220dd447c8295116e1a2c385842d0c7a03a4238894d079612cc57b8cdb10ce21b43e987f910861f9c3538bf10d1e0a1c3e7811308f60b0446c4471879612cc35587db08f2336c43687d30ff21f9c1f684df0d1e01542bc8a9286eb0dd415d81ee86eb03a41e5868b05220a4c14a863d096610b43858af719b6219c43687d30ff2210c3f386a717e21a3c14387cf02260aec1ba411387962c8c089437f8576244a1bac47908f621fc47941ef8d561adc320411387e20fb426f851f06ea3752074c29105260a540748941116e23e4089842d0e1610142bc8055089634b40658835039e146456a81ef13862d8c48b81931296251c59285b50ade210c12e8c5c82270a4414988f9052a22dc259842d0e160f6c05f8113129a0acc49b8ba510da1ffc225832719ba0ff2193c0550896041a089c291052a0a4c345863d09661c2c3ed886f10ce1e5c3cf8a2b0d5624e43858b8b162a328c50c88d906fe11c440a82b10ef624dc1328b11022607dc72840e98d160a4414982950c7a1c2c07482b9055a0aec46a88fd12262e2c5778ba481d321dc1388295115a030414181b1035203a446588b50576335c46840e984e2030414181b107b61a2c1488293052a18f4259842d0e160ae415682bb115e27b44be86b704ca2e9443788690f3e295c15386a7164a04242b089f7014a015422580e9064d22be3ed886714562e2c58a8a190b7a23b2456c8c5056e2a7419a892519ae272243bc68b05220a4c14a863d0e161ccc4338a2b0576226443b89cf05722e2c47348778e1621dc46882ad11762e3415c88b090ef03345a48b27115a0a0c137883d10ee11b465148ad83ba06940a081a1103a1aac43b85bd146922663858913055a0ae46bb4733974a326415d8641855a25f231ec4b3085a1c2c31e86410cde19c43398af710da1f9c20483291132244c46889cf13da2534399806d0af60cd40e78e0a91330aec445c947128222dc45188f890ff0ae44a648658e4621fa40dc1fb03ee1eba399c91311a2273c4f6894d132a03340d88a628c1b020426f45d78e4e05fc17c4599818203441b0458d8d160a5435388b10ac2333a24fc7330fe10fd649a83658572236a044c271136d021604480850699066605b831107ea0662193c883115d0c962c38ac4858b003c2238b4e858706c469b42b5844e075a018c03116bd04d61d4860d18f500c609a89d10062015415a8425085210cc4ee82c30e0222b42c48901077e0d4419782c5000e00bc53542c599d60c9c1b289828587241401889ef058604d44e88055056a10942cc88f5090e1b4409a89d1056a10a44ee8425111610cc02a849f006227bc33e885510b628a44b58325017a370c679817f020a03b40bb8ccf03d615e40df81cd0a0e152c03c852506520f0462242b5806227bc09a89d1056a1f645848a1f1442216c42282c5089a11144ee858d164a27e45278933057627ec2de886508f61b42162c49f006227bc09a89d10cfa222c3538701115a0b142c6c71112090b1652789331116015401889ef026a240418582c50b4616f449089fb0d421af44d5814a858b226429442b580aa04d44e8881b06160b1415a8901115a166447a858d0bad16660628598915b2d5c48245d780aa206c18582c5056a24044fc888b026a274401889ef06220c3424f867d134222b43538843145226a40538dc30bae06d41f881830a1227743f289f093530b1402a82b512ff05fc08349018b120efc1a942b5858a222c09a89d1006227bc24f867d056a23d423d82bb13f61c44353884514561b442de82b71265175e4d088ad014e370c70083f103060f3c40942c5889a11144ee85d7120a04d44e882b511ea11ec01889ef0e22214c4228a2b0da20b0e2de85b11266293c4fc42b5893e04d44e882c3058a27ec6a186b1056a25fa2ebc81b0616015401889ef0ac215bc2b2852313f2220c4328a4f026a274422289dd0796113402a849f006211ec0da80a7057627ec38886d110aa2d1412b8b3d199e175c07f8d4901ba01e4206832909cd222e02a8561006227bc2b2856f13f2220c44581cf1b8623960a588af820e239403c488b806227bc2b789f90aca158402a8aa503e233cc35080bd0295220e0e88ae69037206c432c2b911e9206e09a89d11036029c2c683ee903700c44f7813513a219f419289dd07960fb42c6c48712090c9602a84450206052c075817711050b0e01889ef058624cc2de82c513f509b650f8aa10b19078e1378282826b127c02a80cd169200c44f78135057627ec15c88f5055a25fc358844b07fe33cc520838b0ce206a453a80eb01d2041c4ee817702fe2cf417a842d094a386442c8e1b0ac227e45868630826b03345a48dbd050609bc457403183620cd44d489ad13a22c840668b1b12022194141842508921584136826f12fe206c6df83250092222c01886d9026a27ec0f188f4935b0aec4fd8857135a27e242bc1b110ad09260d88007009220440f7824903ad26a60d88335135229ca4d6c9ad055a25fa4d6c49f0cf2161c19a81b10d62) (ReplayFast.packedGroup 6 0x352407f807901ba03ac1e18989124e00a4403808490fb05dc0f38d488c83185448286128a47246429185ab8522245a291c523125e1c3c29081c10cde246434585ab090e1904368884510b61a9c0c88295161215842b788b5036a0fbc4958055089a29cc493830b00da0d3c2a989808b570ae446b45238a4624cc35587030a4219bc48c868b04ae1c9c1488917055a2864320891b090e219c2e1824f0bc215841df86368a472464291817f0abb0a5445a45238a42095c291892707961c6c0e0891905220be416f8a1919f6246a291c71b0986148448c8257142e25e414a82f9116a19ec22183c5026114862418918838324640e08483852623da1bec2ad0572246c51f88d6838307042d8892b0e1e168c33789190522245c24182b90322235c32088448383268445a85a3123224bc0e085ab12560a44149891711ee120c2c280e704920cd43fa435d8e3a15fc12b8b43146e26f4318426784ce371a0e0c92f0b46246414988f71516242c48c829311ee070438189a1116a19bc345891d10fa0074493855d00160df46a08b750e6a0d7418583110a420f3c3d985230e620cac35389f1038636922aec4790d561c0c3378b80838319bc48c89a90e220704584885b0522245c15688ef123507064d484790e2224cc49789a1116a19bc48c868b123a21f4005837d1a822dd40da873506ba0c2c18885230a420f3c49387b30d4e1cc41958843145207042a5829313e223da0e0c919037e07040e188f7066215724d4c92f0b46246414988f71516242a4d0c2951231120e05d87ca86fb120c1be499586b631c24c1c3cb089a01c402883551806041a49ec3310c8a056437d490b8e4e2482300c3d7087a1802482c0830f0922be38e8a1712f213fa21dc43b18dd22b638d869c8443151c2a58221038d228e0d38c208a3315e428c48998a2a0c92356c3bf088e1a4c01e8d9c842f12bc35a8be504460ddc09e82168c030cbc3008a4702b2134a2f1c6ad0bc62cb2413c49116612066224881888b31c14434445780ba0164132882688ab1154153845708b238aa22ac79d0f361f4442a84550da5222e2c381f290ef1c7c43b487f8e4e21de4bc82f890df0f0c4c4486d99aa2ab2434cd0b1259205617c8179058d1d7e0b1875f171505460a8846a8ff316243fc47978cfe1e5a128c25111d51e4e25f848d09fd0d5603c8bad02fa0d5408283291bd504c60be804f0122041c3c981310a051fe602a844d12791f9e273802f16a51f1e087810b0f5d1ed61948da48f430124503479f8d5633a23cbc26314451e4e5cc85028e6705fc224810686c30db41b58361094a0dc236fc055089a0412320c4870f2518f658588ee8c5f10ec1eb869b136105c60be817100f10c1e1ed83068c170f0403c458f82fa0f04000458d889a13f228cc519039e145a2c5c3c505b5150622383bf0a05102e205840f852a22c2205c29111b20aec14888d9003a23cc33786ab052623540bf82d511ce10a41e880a7019202f440f81a1089a015408280dd081629cc2c3847f039e333c167825718c623c2205c8e708521c0c337801d0d1623b4205858d164a095c478440b91da239c2148703108621144258b45143e1fac39d8a9506520c2c3a28901069615842bc88f10752179c4e543d182fe0de62268ac885ab05fc143c0cd064d07be1df862e82272964089832d185a1ec435987a282271b7c3b281ef050d007614880e9059e007408982ad18b1044e00e80e9059e044c23f42878b1e0cb4142c7b30e69044e00e829501d20a2c142811305aa0b5c167868b0c8212cc216870b0d56120414387f90ff61ff45a28a591456295c2078d050d961a9c2c5860b0a820cb43da85ee850f120435584b3085a1c2c1bb84df0c7a2d1452c8bd71b0e102c2078d050e960f4455487c7050e15041da86a706f21e8231ec8551945183614989128a8b0a4c46a447f855a30f200ec113129a1aac07482cf126e362c259842d0e161a2c2ef8941003a251c149829511f222dc02a88591296095c2c48ccf08fe0c9c157802b153d11fe0af8175167a23644418a330aca364200ec51d022625343558d8b01d212cc216870b0d160f8c23f806d0aee0074581846d0b461b2c149828b052a21544458b4518bd11fe202803d05260a54445401d88e2007414a88b688e30a4c47c425f852224da0d9c1b304bd0dde30684e2850f17946458a2506ee137c23f821683df29645a284b30ca2102432585451859044e14880e9059e0acc15d893681d310141488293052a03a401e81ef022619c444582bb0cde363c4e7891311462342089c1ef080a03a401e829505260a44216870b0d1611c435586b7050e1a9c4218a590e66044c4a642878aca222c1bf85690aca0a1c4f682b312ed0a1e1568561050e22ea238c1ef080a03a401e829505260a44216870b0d162bdc631886f10ce21a43cb8aa11456295c353856511160aec01e870b113215942b08471118a234446581b1063a0ab429c88bb0b462852238c5650ac2015414384751392095c4e180cd089629d447581bf16920ffc06e81930616334c1568e12850f01540d888a303e6095c4e641ef852210b4385868b0ce611c40f7894d0d56336c1438d7483df11c4339842d0e161a2c0f786a7108629645d28c990c8107be23881ef050f0f2c33980e909661c2c3458af710ce21b43f38bf10d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x244cc3bf0d2d10be355870702c612cc2178cbe8feb147c60947e1859e1b4442a88610f361e0c22b8210863311340b88319076e1f841a947e58026002400883048fc300042638bac8b431c7c36284bf0b411eee1a88095078d1bc611e8dd28dcf06b403846bf8aea1c3c7148a5d0b271c3c2dc861486671c7c1df83328a1b14342c945d98e3e21dc2ec86f88d271c0c3428d95159d19360bf871f05f1051625a8144893f05c40004113896629645a28c2d0a421b9c327864d02261022005c00b093e2f6a341c265059e2c42111c22306ee1d32303c4790cf21b2a129c25300e118062e38d7e855f0abc03845d9898e05da2ddc23907522b1a2d5c72d0f7516860a68bb8884f109c1f6459d8e1a30b226ec4dd025d166615f80708abb141c18687e480cf148c47986b10e1e23b42b7867105422da442a885b0f2a295c16e88d914320adc46d868b04ca0a5442c88b1084a15744738067085205fc474805506f21b7c4e380bd019203b40ed881f02ee1c7c57580310af20b3c434455d85ba236416a80cd10a620045a4805511d2034408180eb103d148e46d829105762362290c4af18c912b623783ec890717d42918c1488fb1adc153826913810f7e1ef88aa88d3213c4228a49154228e220ec23f163108ae2b7822a85fb198c35f86c112de100216bc1a31131020e2f3832b0f6e1ecc17e80db0c2a020c1d5873705ae1f0217ec5a90b760bf463287348807271400e895a87370a444a043878b6a184a17ac943058b007449a422b833614a2071c4ad01c507fe0bb8b9680e3246403885aa838307445cb41a58882130c481814d0cf501c60388925057624c40e089b7084a10dc21488b5124e05fc0d289330e3e0e7c261814d0cf6076c17c822b0df506960388925057624c44db81c1086e22d40bf8429124e109448c81a5125e1c9c1df8503000212f434f8482834b01c449282bb126226dc0e08437116a05fc214892712320a4c47b805506f21b7c05e80c901da06943fa817703d6222c0df81cf10da24aa08fc265059e1adc1538bc3041103c6226897e81770f6c1eb80f480e32ac448b891900e2268445a80cd023d01c655880f100e224bc0ff80bb124d089622f8b8681770f5c48b80bb1232286415d82ad1262246c3378711171a216c4b58295116a0334401828307fe064c185831d0a2629ec49541ff9562245c07880bb00e224bc48c868b085a0aec498866f14320ab448d86b11c320a5414988b511ee18a414389c312562cf42b281d081e303c448c407192321574558891712320334038811f82fe2622038c91900e224cc558891708960ab448d82cf057624c4355866f120a235c0668709003a2e2c49388551006296455d89a50c0101c65588917123201c44d088b505ea0a1c24140bb8cd603443f04071923201c433d82e101e22ac448b89190aba033402888e480e301c436286c31336246405d80f18896157205dcab1122e246449d80cd0ab901c65588917057624c4387866f12321a2c038869b07ae10f44818e4f13961be42ce84c9133625bc63783ff08da03342cc88b512520ab428a84390ad2284a038cab1122e0aec498866f124e02ec1c3844700e208b40ff846d044a17fc4bc80f10cba1be426382ad00f2246c1cd82c481e30e1c5588917017601c411285ff12f216740ff8497045a0dbc4d48447057624c406887e10cda1bc40a6807908060334078815d055a047a201c70f19220c7449585b11b59034618f80d107fd0896558891701760e1c03881ff088e246437d84c709da089403c855d0737148465c4225844a0be2162c6b1116a10c421041ff888e182c61b85ff0cb619742d081ff169d01c6223807107b212fc2458a9b058a13f470880cf02e60ab408c4071888e266c4b78493076e182c201839700e2033c0688060870f249c5588917057624c4387866f085a0e6c0c88845145624745c6838682ab11a40aa84d080cb16c42838ce30da21074292847d188201921cdc0bb1562245c15d89310e1e1a0c495856f0b6227421c3c2ad123502ee5588917057624c430485d90a3a274c70485db070e1a4c4ee85770c0e01b40db80bb11462b841cd83db157d27762d1870f1562245c2b489d08d270c74223869307f6182c201803d0cd601c406680d1069618a402b49d38c122ac448b82bb0bb2168c498870f1232165411686f70ad2197c4e884470c52120a4e8c9270cde214c42282ad1456285448d49cb8d360f5c33687e1063e034462b460b92f213f428184c70c1526f63048a8b0b1218c2300c5810c011e160b281610f0926de21981c09183111c46049b18ad229a24d6cdf1102526ae0d886069117015444549a98ade15a4349892a93130de4241491d95622862482c9190522048450c48078eee1c5a3f0c26f1b95148e37b815b09a1148648c80cd0b55070648c85ab1232070424143e9889a24020e0c1c1181d0df61f4876483830ab40e080b1116a121c290837d0cde2464345891b147e284c42a8b45100d14860e08711181e02c445a81c107df029c1e8437d8382029c0d88283100219a413881b30fe9070633789190d16070429085230e2211e469d87e1108a1a9c14a82910ac222d448b880703620cd41be885b16120fbc18585350cd214546c687f4900f15840ec83e312321a2c495856f0aca24bc545805511d6220c0d28b3d017a) (q (ReplayFast.packedGroup 6 0x27ac4bd86b10cde0994345824511e226644528447169e0ffc236848b12de1b4c42a886110b61e6c52c876b12d62b0456589f9124e0b3c07d84570fc2050c1688295025e01fc0b441fd808e0a444a5880104e2005458080490e6503a6148894b008e07f40748449160107f6148894b008e05760668b0081f7011c0538295119e015439940e983622c6a023c965008e2bfa039c44309f9011e4b28b0100e6011c1e880bd019237344ba801480e7011c4bd896504ca1a2c4e6824511e201cc4fc82bb13ee1ac43888a3f10b60a5446789cd0e220914478847b0ce610cc1278b0901d2029c15b80710ac203ec4f58bb502ba064c1ab415d80aa171455282831a3a333c0e886650cf601e417982f10df2056407f40fb90020cd403683b681d309144788e4515222764040c30b13e101ce4b2897b0e162734219824511e2011c34586731332229402d8b8d1725016e23d826510aa217c3cd8a590d761ffc34182d10286170c2c885ef075a20b427481650e6d011e4bd896504ca1a2c4e68673048a23c402389f90d6e0b3c02d847b08661c2c07489d9052a233c148894b057627dc5c58411049e21542b0847500aa11143ca879b14b206c40f982a71742271c0bb82f1021212ac0ae84d901f5016e17f807312f6259402389f9059e1adc132868b139a09144788999114a1c0439289f7090e28fc42a886110ba1e543cd8a590ed61a0c153814305a2170c37282950b22043408784b90fde1fb43f887590efe1e8c3a880e500b6334c0e1873103fa02dc18785c1025e02041c042ff92ca2c044b28aff00e62764023844312f62594132868b139a091447882bb13ee249c51f88550f2a01544e381da80e725ec4b2804713f21adc34589cd08520f2c3aa894b00e60bfc15d836685ff09144788475057606c449589f70506121c69f407384e2373433483cb085227e4339824511e20aec4fb892706ce121c58f85611a0e11d2023c96500e6197c33282ff0522252c138826f1b9a005402385d9048e12b2023c67b05c2075c02342ff80e625944e6897b08220bfc4fb44af846a155a208c4330cd21a2c339824511e21ac470c8291052a11d44a588cf066a09bc1dbc1b3002901ce4b2868b139a19cc4bd824511e201cc219875512960aec4fb86b10e2238645c682950ac211d442d88cf03620cd45848d2f0506005405385151a0e2a42039c07312ca0bfe15d8afe80e72594122807308ea0bfc14a88cf02fe015436f844d124a05ac26380f482d705fc38f814d0cf6193427e816b08210bfe38f84c30882069433089b309820edc1c884f880e7259457f824513ee25ec358871f12ca099403982ff052a233c0bf864d02ee1044263816b0b1912b63268b0085ff0adc038871f139a19ec17482ff11ae276217fc24511e2121c345867307960bfc4f58bb50a0e38aa17fc1b103d6013c5804073856e01c44e6824511e225ec358896504ca1a2c45281bf05fe27ac0d88283014e091447884870ce6161c68e867b00e6276421483cb036a2dc439f85a30a66141432b40738e3e130c03986fb046621da17fc4870ce6141c2de86d310aa216c514876512d62b040ca819d05fd0d9e339824511e227dc493896286af1fd429642bf86ce01c2122c7550572252a120c0eb0201088e68987d6838f01540f5413f8b022e4419780550af214640e34065885a10cc2128291027e25744ad883900aa019419785810af214645c881c7962e2af2032c433085a04fc148895b12ba0f5c5938b33084a10cc2168299027e0a444ae895b1072071c46d80550d461a9433a822301da03ac0bb883716ba2bac4b2858712c20d5c4b4869b00ca066c686880f12d6292442d871312ce0acc38c895104c22e8c3a38d4b014e041c59e82eb186d019602a817715d6161c4b08b5d12ca254c4ad8071048a06fc0e68b3d00f20c9c03d80c711b60afc4b384810b6230bc2d8850700ca215442e8a290fd615242a585e906520cac09a87b70c3a1e24120435782ee20dc575858712c22d744b2818312a60d5c0388245037e21b415f896686af179c5998d0d108e2e9c40283ab09b608ec5148a590dc2044429086b30e69088e02a8c930206041454488db014e2cf40b78837048e07345ae8aeb048a25942c3807112c234343cb896b12a2216c38982b312cd071e06388cc827f0a4448f41118f661ddc19581c70a99024e1e68673095e1ad41ab86850e1a1dbc35385eb108621144268a59027e287c3ff813d04462f24256837709c61c5c3d487630036048c0498731182e0442499c6850bce15a43b749318d663042497c7510fde1db625d83768ebb0f346d8875d0ed924ae15d892796ae27da492c105012e041a1cec07705c60e7443b491d82fe1c9c1df858311321ab4000834908ba0ae44df491b856e01c248cc3bf0b0618e22d2c667164e25121d8c08d1281072e0668b7f16e60ffa011c5830045020e28385e70d22210c4258a2914b21fac64081c50a420cac04187b70f661e242d286130c2a0ec412040438396010a48bc3a919dd23261df855b1191241615d8af48e7b06c461941b7836e15dc39e4903888e28022e8c5d100e123de57c894291cb0ab445d48d78882130c0a648b58d0e2d9a24fc3bf093d1dbe4b686a6835b161c0d68cce82d31d443b781688407171438e82029157109427e48a3877e1134464889908ba) (ReplayFast.packedGroup 6 0x1a6c2618443000213f450b83c5077a09021aac71f1226000c24383e307e206b43878e2910aa216c5a28b0914ae0d54484869b0986110c00084fd070a168425343558e1e1c7c339868908520f2c59286a707da1084486856106161714036844d13060d5433d85fd05f2089c2a84539814e03140da847b000514b65848a5707da381c353452b83ba0a0a291c3bf115907d60fa80308907066c24143e9833619fc13d87910e7e0f8c28e827507d21594291889911c611b40da88f68a471a04548830b052220e4271c9f112b90fa633f827b0f1621143c78a210f221cfc599883915321a9c02a830b0e160fa20bac1750005136e02789251a4113360a48640818f031c001415d82ba000a018c031129d12b618e8b63017e0f6c62a422d888a16041164497967a249223fc497000505e60bc8002806300c45ad441b8302248a16ec69b0abd072e19886fa82d71c942784067863a112c0668acd0395000e00184da804b15cc65d4003883605ac01288e705ba236423f82bb11e619bc38884ad116203345a4800311e2095c03388ed0b7a285442d896b13860c9c62a8b3d11d60c2c6fb81d080cf000c478825705ba236401288e7095a22c406688010b0a0cd4408881e800712b445882dd11b20094473847f00ce06c400144c18d0e19bc2de85650e72285220dc02511ce0b7446c841b11aa0b54260440b889631f218cc5270a4a06740ca872a842f1a145ea40e187ae2792012c02511ba0b7415688d8804b236c012852311e61ac416e88d9042e03843458293052a33f446a88b111da01b45398335039e06dc40f402585ba236410b852301c20f8c01288f50b8a236c149829511aa22c438f806700da06c42bd883b1a3a0c64226860b0483133425340258a4623cc10b870f0ce600944338a2b125a236c10b8293052a2354458806700e3085403840258a46085c16e88d911e61c3c07088db0526138c14a840b0b86235445888e90bc2019c2bd8335088627fc012881e845b15e402a851917222af210bc0e111e2106c46a857d04ae085c47a83310e3a351c31b822d078619ea10bc41b11aa23c407088db081623a425688b1042e05fc221824105222362120c83f0a42207c05e82408a4303240248106842f0b7446c847f01c2106c219852311e611e425688db08161a1435587030ce621d413282cf11de215442f87950f3629643ff8683054e085c2e18bc705a216444d185ef19a620943bb81848a2b1a1435585e10bf226e4164887e845b321c11686c5132d139e5158aa1184e16f464744e38b8a160447a840b11d1038e0718812881f1ae444b43e78e4e2262070c6730a4623cc070870305ba236426083e711da11fc0b588db05260b3c46a8869036223c412b888a87cf148c47980e10d560f9c34385650a0e05ac38182dd11b219cc46f887511b611fc58a8b79059e099442a819d032a11541b1879b14b2099c0a1872e87cf0b7446c852311e6246c2dc85bd11e223b41f3840f0982236c14988d50b0a2004124881e881f0f9c16e88d90a4623cc48d85bd11da09c414181b109b50f9e16e88d90a4623cc48d85bd11da16e4478847f0b46038438186dd0ce6029c14083e7081e36f44588437053a235412b85851ae614e43a1830b0e4e18f46a043e7819200b445885390b0a0f9a207c2dd11b2148c479891b0b7a23b42dc88f10b46207c073858509b50f9e14e88d481c30b7446c852311e619cc47a80e108f21c4421984ad11621a1c23f86b10842093c47885650ada23b442b88d482d70b7450c40e191b6103c2a280e111e20b7446c852307c60ab446e80670362222c2268177098e05aa070c4e30e3e0b7446c852311e61a1c33984e705be0b8c33d88dd0c8a0f140c088db0d62246c149826511aa03844c388ed07ce0a5435388b1084a04c2273c8db0526235412b864d081d138e260852311e61c3c47888db0526235412b864d0b1215fa1f3c84514562a8442186870ce6159428385bd0a4a1d941f386d289b7106c46a44c1916212b614a88da88370a4c46d43f98cee16c45b4880b0835080e606891483ab1714198871d0ab62564101869d03aa351c1fc86c51ace0cec19e800900222af2254c7370b5d120e2de890e87f30dbc1fc447580de2d2c27387e719d50fe6361848287e3005448843cf87f200b463a40ad879e02b41f8442b934e10aa22dc3110ab90e760668da2840b0e341c883fa837706ec6de41ad840a0e72038c1ad00e11046102887c87a31e8403843b7840a2052098c205026109461288070810f08140434381904201c21b3c2051a910d5e1028e1a837708140dd42ff840a3272163ca4f00e1067e0cf8070857b2b5403842b7840a2a7a031c20500c5093610285da848b08142ee4215849a01c20dcc2050371018610280608403081410041bd840a06f20fec205058d06ae10a8070835306ac0384169835201c20aec2bd00e1011e023845a80ff00542958910808f1c7c2e284c308820cbc61d81a4802b2bec156896515fe005403f804712f6091447882bb056e27dc038866f0e222e3442d896b1c62233c0668283032606c44f584a9158203ee143857901d32cf417881c0802b2594074801504e22bfa074c96504de2bfa00ac9650cd6011c00a8b27160101fe4b280470522252c0ae80470522252c0fe8283032620045a482bb13ee0adc03880e90952))) (q (q (ReplayFast.packedGroup 6 0x354c14888f90397095c49041438a1216b42934125824a0aec6a9412d854a0a9c0fb87c6824b0aec09681250e4206ec1de814311f2095c31c86350afa14ec2eb8cbd120906b633286da828706ec09683bd10721c8409282570c7218d42be853b007601dc14d8355120904b62e981430731049609282bb025a12fc300814385222b8a096c1430e4222bc470812c82871b64092c1250576050c1de8649091a06ea0a1c14302fe04943908793035a126415d81bb893628c20d6c7211132050e15d8905035a06ec0a188af098e19144858d14828724140dd8721028625e43c982bb024a126414d8a30837704941de8649091a0a545d941ad920a0aec0ec828e8287092c5a6412d8df6188c56d4127811a2aaa092c7210bea171c56d812509e6119431a41258bea1c8409286fb083619ea092c4c70e4217d42e381250c8a18d2092c5c709d61922091c291106d0446088801d101224d2088c94305322422072cb330d2224d2067cb3317dd021e0678002804715a4343870f0cde24b442a8a59145216e422c82170bce37441698111047e1c5a00dc2bb1226008c1f8870f123619bc15688fd125a216c4b58855010e1ac400d890711f61a2c13280e5121a0a5445981230a0e28ec09241238036241c15d891300460fc447d82ad11fa1ac4072890d052a22cc066868b10b2048c40c842d01c22422091c01b120e246c47d80e5008e0aec489802307e2243415688fd0e1e15bc14a88b303760334337892d10b6295c04380dd024600c409380d107fe205c18b826f1ace1a62093c3d70176242442981ac82470994345870f0cde24b442a8a590f361e542dc887911fe085c167814319a60d8c13489310392043c3ba87790f4601ac24483af047e2b1a072c01b120e019c028c2951165008e02880310d0a048c04382ad11fa0aec489891b0036241c0728023121a2b3c47d8855059e29643ed84ab111a242400e8727077e2324000402380ce2a3401140e591f6006c483829501ca22cc033890c81cb0ab447e826500a200c43428123010e0aec48986b10cde246c00d8907159e141c14a885b0fa222cc4b583c9024901460918087055a23f415d89130cde246c023801b120e03945c6885b12d6014448483d712b22fec092c66f019a019c1ff890d061616f42b28b5880a30aec4898123055a23f400d89071236021c072842d17f222cc0668067121a13040ea82f10e3a040408380510cf624f2072c71d073e1ab40728909121a10c426088c90666148a091c0870576244c00d89070e021c0c388803117f2039645980cd14ee041c1998cae810f006c483844b17f5016e1eb843d1a51011e15c800280372fe400d403380661d7a00dc2bb12260ab447e86b10572000c243891b0ce60f8c43c88ff1166011c21984a30e2223bc42a885b0f2a1e6c52c8b09015a006c3438421098238641f8890d0ac223ec132805b1212021c0188e3f059e170c13485ed0a7a150c3e88cd30eba03943ab8db70e59021e222871d010e048c0ee8d37179e1b1426482dd07ba2c4c23541238d3609c416c83df0992004202dc2650ac223bc42d8b0910aa2d143cd86b10006121c1f184050796080c1f68a450e3a0c2c282853f010e14d45958bd10e7607745e784ab05161b141f08d32803722cc1878909003600c447d84330ce61ac43428e190e2223bc42d8b0910aa296443c88ff0b86082402d84ab088a129a00dc6730866121c38888ef10b62c24056885f0ffe21843c188550f361e54358887911fe1b7447d868b04ca386419f84a905920b2c166801b0552043c0968a3309be0ddc0938123024a1cdc3288be10f9a16bc3d7820d076a18443e2412d8dba12ac25d87f10ea20da41f8871d0395006e24388ef10b62c2405688610ed6217c358887911fe07e415181fb097204b41e68c1f08a6291400d851f0a1d04b625d87ef0fda1cc409687a289731ffc243887911fe1efc1bb89550f5e04b605b812c8953099415282a7051a07e40fb810f021607243bc87f30eda01aa19fc265051604ec07282a5054e1d6c3ac81f7021e24ba187c6730866121c38888ef10b62c240568855168a1e6c35883e310f223fc2028689079626145c1820307da158405b830b11f6099452285050a3e243429a8ae106521cec14582a503f207ec287424182020cfc07f404791660aec48982ad11fa0ae4001891b14ee090401888fb090e1c0c3398b0710b62c2442a8a590f36217c34286b110f223fc13282cf0b861a0c104814305a2115c153826903f612ac087810d008e182439384a90bde151448484b908861fbc3f680010e621e8c1d4830f0b821d3a2a2c7030d0a19cc21483cb049e14f452244a9904a20ac39887f3016e06d425c404784ca121c3818673160e21543cd86b1059e0a9c086810f14b2082425582690d0a050c2e1885b12d62c2443c88ff07e2179c22684a7049e10a448484b9008e1fbc3f6890d0e6206742d944a78bce16e42f08703090e19cc43c88ff0ac215bc308899f121a1f84484806d032610a41e58d6886ab19142eb42418576244c15688fd0d620ae4001891b07c60d5447d8241094e242421482650d16121c339887911fe0b24171867b00f612a458487e3130512a6358879d10b60a9415386d303ee043c08584a8894f129c38f82f90c8a131c2268000894f1c7c1e2867b05f2189c23242418e3e) (ReplayFast.packedGroup 6 0x1b64093824b042d049e0928127092216b424e859905660634100821b135e0024008801d106d063609281270922127415d855b00262f142f9821b031a0c3c2aa41278e46049c09282b305820aec1318c050326221c18583211b42156c39186d90d92182422f81b904ae178c0ea863b0c620d041a188b7106a17e424b445f81722a443ee8a4904c209ea131c5ef024a156c1608581065e117c222872304c60ec414d88c484c70aec55782c10b320acc2fb8ab904c617d22fbc5ef024a156c1608581065e117c22282bb03aa22da22fc45f143604822fac12508661c8c14d8203120917be15d88f7024a10b415d82c10b320acc00e872312b625844a8893504c6080c50145ed852625722f4c349198a0d42187c839061d16b607085ad11190b46167879b14b20b4434182690b8607ec39688228bc715f45a845dd8ab638922edc9471c6a35122ecc445007907be2ad81ee8b8b031c40144cd8bce215442e8a2914b21fac0e28bcd099a2aea2d7c3d71369134e1eb80e1111a24a40ac8c6709a516b60ac84d2884f17842c240c38796109a025c04b0186041a2d4c3cb1552103222cc2cf08b112be2cf84af0b1d1696263807882db13f4047816d00f112963508ade894315442c6412182421282251c121094907f609081fc81ab048406a40d98242036209bc1210945018e090806280c30484030411d8242047208cc1210231035e09080d6800704dc001416d82da000a247c48f0005030e0618002826704cc00142b18562000a160c2c100050316062800289b31b7426c42e78dba0b9a269c6dd09a5135636e84d480771b7401d45a18dba181226bc6dd09ad00c637f80308b3f1bd4018458f8df200c22c6c6f70061161637d8030898f131c018457f8e3e00c22b5c5f70061157e2ff803085cb0b9401842e385c600c2170c2e1006113262648030899f133c018455d8bfa00c216fc2df006115462fd803086630cc4018454d8de600c22a2c71d0061150e37580308a7f1c64018453d8b8a00c229dc6c5006114b636180308a471a6c01845138d8e00c2287c6730a5913ce51586d080172d0400544f18e2a26c209ac60f026911d633b8dba84b3096423a44558d5e115226fc63f145d130e33e8ab4897f1a143b744118822085225ec5a70bc5066633e8198897719e4717424f8cde093a25cc66f1c3112b633c8b1e895315ac37844a7847a1afa24fc7271145126e337869288d319fc23443a18cf20e82210c66f084104be23d812e89331a1c2cf44898cf223ba237c2fb105d08ae226849e808b16d41154017802e0112233c6ab1371077672181dc871f16a41c741b780da06da232c1b11115114e12b890a807f11342c7400d801a00fa161c5850585106e2be888287db19bc65143e98b0630fa1efc5811721086e2e38bde830b086c0c243bd802a3582051c5870e79028607a80a101450e2e2d284ac86c312fc018435d88ce2232097c0b102c604ba19fc38d0499039e2c280e68493056408240e792820ec40d880e704922044315888881cf25040d8833507622144073862b11150c8e38d803083072304223831d077e160c6ce8b2b0fca0c8c3338182866f313c36642dd898600c209fc44b027d0a8e02a844501e2233408180eb05460ae615d89ec8547000c38a891b0af21a1c2b086c90cde1c4c42d8a570d4e10cc4e483d701a220041b042a1806a01542228961054215843538291128e0324078843305462722150c055088a25841488947035e148417881f2846301544b082570b1223ac57583bd00aa11140d7881d017a1bb2049c03113aa1a6c36482b9000625840498425086627241eb80cd170e31541c58513094a0a4c1ab845f121a0cdc1ae40938062275434d82a1090219bc17f885f0ffe216c52b88550f361e543588035113a0a4c353890d0ac2095c04982dd146e1f7c5a18bbb12be01e46a386ef142d024e132803101ee0b242bf82a70952043419f40358d162582019c46f01250066355843708f21b3c42f87ff0d0a215452c813d10c21dac3cd829d183a33b405881630caa04ac09782d1006a006401941f18e4e095c1e688cb138601542c481f1046208a21e6c29512c10ef6148894684d71c5c3d7873103f609ac5df439f80520d321ccc3c319a106260c4866c86670844105805f103506e6036894d1296221c2e68c050b320c840dc81870c060bd218bc9db003a259a187c935003a2522182c29312cd0b4e29a82830616029c6a041d3877e2324393832f0882074c1a8850300ae269449f42a98e4e0efc01f806d1756113445187e51239069614989608307124c59d402384ea008c0d28030804709d4011818285470f5c06841838862109414e829512ba23ec1eb80d1106e30240608629050625840c98c28804703dc1ac82ad030610c414e8295110a2544011891a834b03dc1ac84370872109438f83b1051e0f5c34d862f034a03442d086c312de10ec1ff84930182359c182428f88620a544ae41a58e3e0692145c95b12ba330445c4073897a01ca10bc5f90c61083625e898c840702e41f441258e420494246889903aa24120f8c57d077e1fe402a86370aa607c20fcc1f903f6204a045c08b09e105c60b88443167107762b2856d1219075615d8cbc83970aec6aa4125839604920dcc1b91a71072e2e387210576354c0ea81cb11f507562e387210576)) (q (ReplayFast.packedGroup 6 0x1c442a282ad12ee19bc0238b8d10be1ffc24082f902be2cf448d8551012616142168992809f0f3446580270e22151415689770cde011c5c6885b14ae21843c188550f361ac43048991113a0b240a8896100f6096c14982651236243415282a70126013c0fd81f7021e042c429812d00d615842e0878703e6090c0c98332804f08d40138046846b175c098c25703cd009e0bf891b0a8a0544171896104b60f14149890d0dfa04c4221802700c60e541c986350a9a13fa117c5450b0a131c1aa41558a2616142c6852302a9089e19886371a8e0f1400f41e9835e068440e41e7834a243208dc6a708da22aa07ac29d116d03c60bf87270001022e2bf817f009e054417c825702ee091c0f481e7098e161452a85571a3e14b42c740778afe05fc20280551386113407886df002a249405385691a4203d40a8807702b20be42c284fd000208e410a85e1045e29542ab846d02660ea41b7852d0b1e197c08d81fd0116250406c81b5167e1f644a387eb1a2e185a00fc53d0662054400f8236840319a45cf8272839b276c214817f04020ad40ec844d00aa1b7c06e80f50e76056419484fb09fa0d3c1d487010afe15e42f38387046900a603f844302fe015436f851901da089c0bb81c7039a01e41e08afd00c600a41c9841309f50ad6345896684e709c4547426381762df212cc2dd0b1d08de19885450b1908d648989ed0716273c1138d568457001c64482b51021089e038838b0b0e182423281b114e6089c0bb8b3d192a075c05185350a662004185824d008e0bcc053836f11a6086c22689bb0dbd086e339871508662a445438190842f244c4f682170436048a10bc9ed042e244a100c1230aea244c2b789ed0ad2355c53981cf0401086e5398d56842f073c0918d5704030cd40db883c8383070459e41f5887a04fc26941ed887a21244d285ac83c702ec22941bd9236355a0dcc0bb000218d422e84d70a99055e2eb81fd05b60f1409840ef8cc614ec29680110fca0b7429184190846110c2c2815701dd05a616e85230b3d054e29e858c81ab03541b581a703c5039618289128177054c30f8625017604941c8859501ca05a40f682330c42188c0dc8245123506e60f981ed024a23ac0c68979008e234c22e8001192a0d1429a40e582a618942ca861f0bc202ec23681251c66175c16481b9066203946ab846715de0fb20dcc235007608a40d6c04f02a105a60d8824502d106362458841052a306a0a9c14f0175054617182e100f1053e2c483bf0e4e29c2093c44d00aa0de41e789008247234408bc29512cd0126002804903d600ac11b40138646007c0fa853d0025044633786ab0e0631fa080c53b0a5a2eea05dc0bb01fb006c6aa40bb97fe0a4c14c83f5024a355407e81010c8a05fc393839102220efc000845d1766234c2ca80cd074a02ec31b8733068e0ffa088c44d17fd0406393807702b608aa07ec1250e4e0e442eb83550c5a11340bf800108ba05641d288d281c31a1438186ab049d035e33780a589e62b4a04cc5730cde139c4228d7a80eb014445c40579a6a01461498050803f14f4330853b0a5a004e3f28510801f002429e87230d7a0cc42c682e30c8a0b842ee807880131c8c2ad82b30576003c461801f001229e4092805711360442004c1250dae171c57187c300120044009801d0b0220a200fc00f0576156c391801f0c8a177431b80790ab635540e88555067a106a00fc6c1024e0aec092809902ae01d41ee801e8133003c0938865057616642ad81250e460264333865d07ba144405282e905d618dc088833b067a0adc65e8cc712090266360812702a60264052c2bb003e049204cc4cb13ad007e08882bb0e4628dc719400f824e1c8c00f8623077217cc0078099001101d60ac8150801f049c391801f0c4606b42fc83c300f2189c1dc85f310ca0aec16085990ab6049403a800f01ae004408b86c107c211ac0ac80a481af1c8c15d81270be6007c1dc8623013228c4009812281331b0436d400f81ae036400783df037a333c08840758db61b0417e801106e2112c069401f8be6049c15d82c1024a1c8c00f85d30dae189407e8075031a026421e8863020102661b88c67104e0f6418f80d30132025c07084d502a6053c17c418d81fa007c31286d70ba617e42f9812705821664391872908962cf40318371117e0f6403c815305f101d607e801f0dae174c09382bb05820acc2ad8075031a112c656418d824a063421e84d2831b0aec501810185ea049203ac5f30fca01d42a9854f07b2270c55f866d0136034c003827281fb0aec08080fd0aa6270c71940fd8202007c31286d70ba617e42f9812710ca0aec2cc82b30ab6049439185e904b203f466780551ada0ada07ec44f01fa16043e141018576007c31286d70ba617e42f9812710ca156c0928057020206345ff806f80de2cf45d6839f0121063609282bb061d040618785e9020203f603c844f0b020f742658760803f17cc093886505760b042cc855b024a1c8c1cc85e301fa007c18785e917fe0406222811080af17245e7401f8e46156c2cc82c1024e17cc1cc85e301fa18e417885f900f20aec0928b8f061e044400f80611892015c1a8844517fd015e1a280571b8a03b406c8100803f0c6c1cb801f069903f636d86630d820bf44b783fb01fa0d343f283970f7a0182093c55b0e46) (ReplayFast.packedGroup 6 0x192c5b640238046075404780230afe24140bf80490892125427e84c705ba08c2024c08f0046241415d8027024a013c2bf82b30582061400a817f0b3216d435e804900820be40bb8247098e16142c7853d0a0e00f452a86db08da01ac1d8894308520f2c261830b089a01541a781e500ed01ae14883eb0f2d01260118027011e24140bf82c105761af42bf82e305c20ba403780ef00d6148c16e844305b205c40b487ad01b228c4003804903ae15aa077c023011e0b8c077890480df0b84171857f120a0acc15d818502fe166409280150d7a03bc035852305ba110c0b881690f5a029c03787c281df05fc11840918aba054a047c1cb004501be3cb856a809f009c2b783bc8047009c027802312ce01bc04781df0afe05fc17c823904ae05dc00a84c703b615bc2da858513b617846ab8287089a0de44e784fd0002029c23683a9036a2a9c30b408f804606f2037c04f0046259c2bf815100de0b7401f81de80df0544171896703020a5411881e88083148c12c4023811e013c011801504ae03f443f4023811e013c2bf802701de03cc08e806f02fe05cc4bc8177076e046c2c285e10aba157c34380230a46163c33186a91c7a216442a84251452106419488b480470104212802280831a1c387885909820102011c57f16f6008c048808c823725e40bf857f05ba13b42778a4d00462164358804199423142011ca4d0b6215bc387867716f602340208507004622e445d82650d62285419b885b079225ac691406f804e16c42b7870f011e19dc027857f05f208e40bb81fd098e16142f08593165a20c441986431456295c08d806e823b085448d811c81e703bc2bf82ad055e03cc08ec2f902fe38ca079c5130afe16c42b7870f0cee08e40bb84c70b0a163c2f0853d0b262cb411a84bd10621abc5508a2b19c638a46c1819d090e11ba077c5b10ade1c3c33b857f01de08e410a8177098e161415885e10b2620c40238aa1145628545a3819b126d03be0bc82f8811f013c2bf8151030203cc077808f02d90246249818c811f04cc07780270b7a03cc0a8818105c20b8c16f804f0afe1c3c2b780910882023a048c0270302024408e8463078213fa077c0f302a20604027857f01de0f140f184fe830b2ae449b40ef81e605440c082e3009e15fc01380150e1e15bc2d881851236023c2218e32811f148c04787ad000211b41d486d110ba1fac30985e101de167a0c2c18112360612099c0f302a2013c17182e10afe04ca0b6c015078a13fc1318452826707ac0238e33088605c4099816c81e7054402782e305c20b7c013857f05ba0d842a6822f023a0ae40f7809183fa293404880f3051e2162079c29518a102462de818102ee07c404682a301e614c46e484470782014c0488d1c8547060415341f18ade1c3c52681f1090e231c15180d68573013c16e8151123606041718184854f112426d42a3884a136a117c151009e0b8c16e81ea83df053c00a41eb808e06040c2c2311c65042e15282a703ee06140858806808314f4507855d03a2010207ec551029d0246281809103d615e424981d7000e018a027c04f17f20a74027c0fd12ce03f445c80fd11f605f407e8027009e0a8c0f78965089a175c1aa822f098e189c07841ef832e15cc2de857f05321c3c11e8e3b10620fdc30a83a90bc2161416e870f02fe15fc49a895d089a0ab40f7850318a2023442086d505410a8e07e805f85320fd2027c02702fa065c2de80fd0ce20b2416f895118a222144a98d55008e113402789650e1e08f41fc87810ca61424285805d00be27041b140fd852603f2027c2e30c8a013a150c53d0a5a15ac2c6417d92363552027c17f0afe0b8c0a883c502fa0b740274273898e109a121c47f010e0ff211acb2d0c960e0a118c055089a31cc36f41a5884a06920bec17d124506961df81a51241089e2b785b1014907ee21b8ab3090e191c05240c7818e0c9a0f8c56f03dd03160ba80c506f107be24384290d121c3c2d880d683d3241446841e78a260b9425041b98a8a156c2ee8d47003d049e09383e6834b02ec27c4131877e156c0f780bb176d04b612b857d0afe089a080c5970b2a2602039c2df0b1901ae246817f00e500d60a8858e804f2abc15c802713d601ac01a88451456246c389804680df246c15682fe806b01ac01389eb079a232c03789c9019a112c01a842d13aa0f5c4b080d10526243402a82a3100229d40758abc806b01bc4e483cd119600d401389eb0cde1c3c35381910ac22ec448680e9050d01be1e688cb006a01ac01389eb0cde1c3c21986a7032215845d8890d00de0a84116406f804e27ac035843308f20f3446580470e1e246c714885f0ffe0da442d8b0910aa2d143ca82ad12ee01544b083e3006a19bc4ea801d079614e429e89e70a0a024c0f4812d172e07040e880ff06ce037403c80a10e76040419483bb00dd04b617884108127099402a8ccf154a05dc17881bf027203fc06e873b051a0b2c554406b80d6258203dca2b1c52246a035c293121a246c02383cd119601ac06689c9090e029c01389eb0e1e38a442d8b09036a275406480bd103a1b240f4802880d70f34465817f12c20a4c1bc890c804f009c03581a503e22432027c1b90a05009e0f38027079a013c465406b804e0f3446581310bae079c027c961003a08c44ea40278262013c1e688cb004e)))) (q (q (q (ReplayFast.packedGroup 6 0x38cc01180df11f200c44a68711004e16f403084810da2216c52b801700e6033c02780a910a610cc4a1813f128100c603080df002e008c013800f009e38cc007894b0e2a19c40a580cf0d4e210c4278845109a1e0c3ff814b056606140678935001e252c38a85b501c62504225803081c701545508a1f168a099449c88810ce211ec056826d06160c4418689f112860f2c0da840f011e0654071414b884a10cc018894080c3354c01180df05822534013867111f202444a5804f1c661c440ba80cf0252018435341298866031c4a04061908a28ac496806080e714f42a2833100e607f206fc29901bd01ce289807281bf037c013819b1666005c01180650252013c1f885b50e2a097442c8d5682530cc40dc82571aa9037e1608017001e0a64027802703362ccc338802307e216d438a806505221a9c442884f108a213442584690f062a843ff87eb017202d40558301008a149c20e850b0e5a037c0b081290e9a08ec108410d829605dc0e04091802e01e61988257037100c635e853f0a7a015409f817b02a202442c78b3d049201e200bc023004e05b40c0810d0d0e009c2b28671030205b40188507004606241f885b50e2a062c00b80a90e2612042128439145a282c42a886110b6217445e88710a460f5c3cd8a290ed625ac3f58cf919c6107405380c1032a107c47288b906521ac413281c50a9618cc144816108aa0a9410384f0802f22a4468899d002d062e023816c81af11e406b41898d0e15940238189087202a44b382950313011c34385650a0e22cc46885bd0e2202a42408425145a282c368852307ae21542c48cf914520e740d08c771bae329a0c0c2bb02d903d614c80f482db00c4719410d821a011a0b2c29307e901861588936806301840118027008e00c415d810c823b16f43888481185e367a086c2ad052602264b3808912a100c6018801b00c10226240833880c33554018c0270a0e008c0ec816501120fc42da85630ce21a1c38a80610576043408e8193006206440548845139e2a8463c840a8063009c011816503b202241f88061057604740c98425006203345a4840b1b7a200406883028063008c2168425004e05940ec808907e2018415d811d0326043438a86870ac616d402a8507011a2a74448895b138a1204389852310aa216c42e885f0f2a28a44b587eb0ffe071420e816d0062198c2a1841905e60ca43c681c682db256c16482df05de0bb44b88105038e099406e80ee823b043438a86710b6a0154670815312d61094216885b0e26273c4ed8a75019a2d24075880101a20c0c62a410d8e2a1a1c33885630b6a141c23d84330322054c0548843108a21340ca819d115226744b38b451452287c13687ff038a02b418683690e5a1ec43a688a100ee12c419589ac80c3009c01181d901120fc40c087150d0e19c42b185b502ca141c4408939126a01844a684810e2602a442a886110b6217442f8425086610b43cd8a290ed625ac3f587ff1282250c0e28ce10a4a10740c98195033a0c2c08680310d52144c29d852d112606140dd80a713ce18cc1b981610e560f4c13540318a4607641f880550046009c08e8031037e071c0bb82f71bc500c638a86870ce2158c28384990a961784194832b006204d43db84ab0e6e0584272411d8a4607641f880270a0e16342c785e1099e12640bb81bf038d043616482df030a09944f3845506c604341ea4061804e008c0ec808907e2060449a87150ce2158c2da816500aa141c29f86bd05660614132816d1282112c0308193023a00f44a1842d032221144258aa10fd61494185834b0752184c2f0817b02a20f1c2c6849d171105ee0bd84da823b1af402a852307ae2c9c07681c7031e20d40758a8881db148c35e853f04aa05dc0a8811c80c3009c01181d901120fc40c081650a7e0acc0c2893504ca05b44a0844b0d7a1c5434386710ac616d402a8ce102a620144b5842d0f2a20cc4a1852307ae2c9c076817b167a01840a883d70a461af42c7858d099217842af8613037625bc1d4849d040a0e5a076c935124a041441a80dd01da05dc17c82c9051a06fc0e3818b031105b60c0893911021c5434386710ac616d4283847b086606440a98843108a295c0ca819d1452287c136850d08b602b41868d3110250226013802302ca015428382570a8a16244e180f911d603cc1148aeb037e057c0b781930aa212943188d470b0a0ea42d1851b095615943438ac1100a203451487ff0a960ca40b682bb035e0d5c12284d10a5a02241b6416d80aa0adc0178b17069e1094270847b15550226291808882cb01540ec817501f20fc416080c7008e06044a689410e2a1a1c338843308f2089a07cc2570a8a162407982f8815319c40b6408f814e11ec03b852702ca11cc3fb40178d0e141c2b787150b6a19c421c81630322054c421884f108a21344258195033a28a43a08a1f15421ffc3f58525141a10740c683190626005c05487a701f21e943b98295011d063622d843483031c542da819b02e301940a9416d8b7a1c4424080a482cb057c0b2812901fe084410780dd043216a206bc43301ad05a61d4830b0235054e33885650d0e2d92099c30b01850476267858e82370d4c2ec834c81e72c1411440ef837e0a3206fca0d0e55023e11080df065501de09d84b50dd101be186826c809319dc3688cf110b6) (ReplayFast.packedGroup 6 0x2260ec80270ce2005c5c5885f0ffe216c4b5885514b2120434286ab0b7a1c2c13a8089013220fc1ce8081003a12cc2168885053e376c1bb813d0e961e62040c0170102231c21e85810b5a0cbc1124099804e19c400b8b8b10b625ac430876b10aa2964514879b09021a142de870b0a0e159424d8ac10072379c292842503260c2c1568c7d16fe22ec05388b9059e082422b84dc8113095c00b8027118a256c2c48ccf003a064c56080808013026400440598576259a004c005002e016405488fb01120022054c29306fd02260028027005e0ab415d808880df0a4c00d4059800a006454e82bb04ae005c46880cd12ce00744ed843f00aa040c075814111d5006601780170e16009c338843308f601bc0b180b1085602a42de86ab171612ec5598a6114be0a54430830d096e1dac097812b00b200641da8767022902a60378099800a0aec08b406f805e11ec21980170e161a140138671000a01bc2de86ab1716126c42a885b10be296458487ff027a02b4603809910e222e44728a590f3611ec00b870b0d0a009c35d82cf0d06170c132845703ee164416883ad0f720c443a7409980de005c0138433005e126c2ef847b0d0a1c2c04c8005003620fc05580a901f62572054c005005e11ec00b8685004e177c219849b0e16026400d883f01560ab43388b8b10aa1e54054856104ae270c02a81c101d206fc07f844501ba334c4b940ab819202f4116882880df07a40178005015611ec21980170e161a140138671000a0ab415d801b12fa22a44ce85731af6210c422879b0d76287c550806f015a06640fc868312cd02ae12b80170576259c00e89db00aa23ac22282811b7100be023800581ae0014017894b1c66009c00b8125129a1c0c567885b14ae1a14338810d0d4e10946aa8727024a095c0ab402f9c66035c0138005002e00bc364870319522b3c14c885507e22964148872711f6095c2be81fd0a2a175c2c58636805f001414c83f1024a355a002c0ab129600141ac8027002e1c2c567885b12d616f46aa8017004e095c2c48055126a23ac15b801d032600bc4a18ac113e100167198d550156005c4a5894d01ae24d400e894304ae0acc00787230b1201544e188eb088a03cc15b8229046628dc002802b005e18c408c8103069e180436c86d7082a105c23540ab802e035c3428027015632a414c83f10522019424180a90ac238cc4ad844b11f6095c0748055199e00ac15b40ab81ae0a641f88e330522005c00480270336005c342867100ca1c2c07186a7108a2a8453d82fb0616054c2df8507028621343ff884f1492210c3cd8291110a355c6aa87230566095c0c282610d6e2e8c71c8203014e02d405583c912b611f43a982c90802337417c40e38522005c0138565001300244b340d781ae252c0718e3302f2049c6aa410d804e15842b28d5f089a0efc39383e7093e1a7a071c0d706b2035c07180270b7a252c6aa8175002e1aac3428257025224d400e89430216350c088894108da1712085c0270aca08b4048802f13e1038e06b82c1129901be23b85bf00dd035e071829907e2042c719829102ea1c9c08680d712b5043605983e68217038c14d82911172005c3428703004e2b3c42d8a5703360a4442a85bd0ce205d403286a70216256c0638d548217019400b87030d561a14013867108f211d43cf851f04ee0df2071c2910582259a06bc47f0a81008e291853b0992163a00bc0171236008a030c29306c9008e65e8d530045012605f80cb1069008e03080170046009c06b84810092038c45b4049802e01241578184809301840138023002e042c47c804907e216c402780cf126a08544408711090219dc3588b8d044e33f442a885b10be10942168941145225ac3ff894300aa148c09f85070daa07140c981c7037e152c2a48329026a35f456384ab0f0a1392024c2150a8a01542c489c311d601241148233035626f2085c48101c7041c07183f0820f2ccc388867700ca089a071cb330e22120415781850d6201242b28065049d035e00b815c80c3005c48d8060812315e4667406180c2355a047c45d095d018600b859880930cc412981b880630a6c45940178046009c00b803104ea0124047806105260fd438a8671047a15c42da819709021c4c56384a710c2216c1d5878312d6082c10883a7179614a410e805d01ae09f2030c04900c20c12047c07f004e008c00b80310092023c29e8545066216f42b9855b0372191412582e3046e161433086a902b22824267851117d6090452680cd1a860232047c07f002e003c18280498062006c011809107e21c54013806101220fc42da804f01c6005c01880230092048c389885b10be295c3ff808f10a6041c45c895d12b610e444a8c84820f15e4429868b052a263c05488c7084a223428c832f07ae13245a78a1b0945023e33881fb1c3e035a024c0e3002e00c40138061004602441f8804f0b6a023c240871310b6295c42980490103020404989c501f71114074c0550af204340834081819a032411689c4809310cc06b804901022932047c08f01f62a72049c57901d20c9a047c967056a16d4338847b08661a9c421884f108a21343ca8b450f06287c550826d0ffe02b41858311061a0da44f889db0a7206d415680550af222a44be808f0326024a071c0470061037e132810b0519018615d80319aa6)) (q (ReplayFast.packedGroup 6 0x11405a826906c6231c087840719a6037c0e4823f0eea2dac1d787a280d7021c5a4824280730f8c05e8028803300dc02c8005002e00a435580010d0a009c00c885907c610e4505842d010214641ce4019802e00a435580010e1218240278685004e19c42da85e70a0e00645148a5919021f5c01c859d179a2aec195821f096e1edc39b823f18690166002803717f6262c00b80290d5600043848685004e38f442c8855084a10dc5bd8a5900b215e405a88b9059e239202cc01700521aac34280270002216421b8871117a02b445c40379c6600160028037003603340148001002e1c24304804f004e16d45a4844b1b5a024a01bc0050036005c0008609004e16d40278029000a00b40bf8055089a249429080370af22af40d08974806f009c00b80290d56000471e885b12d618244368cc31ade035a016c6ab0d921a146a184d90119001601680051aa900b60168d54800b0014224817f07c6005c01486ab00021c24304804f004e19c42da805506f224940658e3d017a216c2bc896b157a0adc0e78239154a2dac0c983a917523872002c01700521aac0008685004e216400b80290d56009c00085b5085a001438984811886041c09f8942805b2aac0138001002e1a1401486ab10b2009c00085b5002e1a14304804f00521aac01b817f0e1219c4212805506f201642bc806b005a00ac1a98091075208e45b5406b885201642bc8055084a1d141168af91291016600b8029004e32a44408939015a24d201bcd43155500ce00080170e121824027806b004d00a60148059006500a604c8083006600dc4898029139e0b540444029806e244c0418033002e00043848609009e1a14013808907c619c42da860902fe031422680550a420de449280a71bda050401489db08521a9c421884510962d1450f8aa10fd60fcc0da830b08da0732041c0330106016614980588107020c04cc03712cd020e01b891303be00cc00b801d13b626744548075055a03244be819301b501ae2f58d18806f0aec019c06b1ab2005c03580330002182402780270b6a00dc4a08935129a0acc49b8495088e23e439287090106022614a81e881070b3c02a817f0d2e041427e83a902b209fc03a8230806f01ac49a806b129a00cc71988f91272000400b87090c12013c34280270ce20154226817f0566041449b80dd059e00dc03a8943079610a43538089108501ae14c8033052201ac013800111f6259c4ad82b30e4a12542238951013202ac501406b80660a441f180270002005c3848609009e1a142da88fb12ce01ac50183e3033619c4226817f00aa0de449280a7058211a406c86a7005a10a4271406b804e000415982c100d62542019cd53010600cc49a40458002005c0138509071d00ce00080170e12009c2da819b02e200cc02288fb12ce256c0fa895c808b009c00085b5002e1c240cd81710c12013c3428671096610b4592825d1086211442584bf168a296455087eb0bd62bdc293841d0ca210240a28aa88067280c01380010c12013c0cd85b50ce2005c342870908661a9c4228aa1008a0c2c6f38843168a05c444280330b661ec4196868f09c623ea041c017003a020c1cd8291110224e447c894d128607d406481931c661dec06dc0170002179c3848609009e1a1401385b50d6e0b3c1118bc101af06fc11c81c68193000400b8609009e009c33885b503c2338411d823f100a25ac5148a5910661f5c06d828907561f02041c017003a00043848609009e1a1401386710b6a10cc35388451542379c148888111f2250c04180c79c6601d64f88445045a00b40744037804e19f40008017059e088c01b8074817b005c3558001004e1c145b4885b12d619dc2da85e70a0e158c36a8cc3185614940ce823f07c902d635587db0dc612ac2f0899e815b005c34886ab0002009c3828b6910aa296433b85070daa330c55d8267032a067411f85aa815705fc09f86df137608c204cc79707de38ca044c6910f2a1e6c5a28cd30d0609a420681f713c101d601380010ac6141c13280170d6e1a442da8b9d0446325c433886b03861f3c3f4845a8033009c00080170cee16d442a8c8c80132604080851704661682002c175018d000603f80090e4e000407b800504ea00641d8808900ad00660138019002e000407b8009000a10dc24d802f00ad000604c8075004e006400b87030012001404c8727159e215452c817f0d0a1aac22683bf07ce000423684ab0dc217840988d25003502660048005055a026445d80270032005c381872704ae2b3c42a8a590d0a1aac0a7802f0bc2130437084ab034902660138019002e1c0c0048257159e215452c86850bae0b2423385e1029d006600c807e811300243938125002e0efc0a784530176111c1ab85950a8213e44b781730876135a017c2ad04ae1c9c1df88c9029e114c17c80bb0bf213fc0ad82e68033002400c8125022d0066004812503d203940f183e6801301fc00b870b004e19c4002802f003200245c5885f0ffe022404c8439085e0a7424d8c85120e225448440998112009c33880171716216c52b896b10aa296434286ab0b7a1c2c4ab809900de23ec0cb8573004a30c42948853084a1414185855b015216bc46340a9819a31541eb895c8133047400d4089804e19c400b8b8b10be1ffc3858089087210bc14a849b190a12ac4ad888d12b9) (ReplayFast.packedGroup 6 0x11e421980e7167a1c442bc8da10a7a01b402a811300e6005471485b910aa216c42e885f168a2c243f587ff018606d403b83690209044e02a801712820f2c23c80e7167a15e429e806d056224dc3588489166a215442d885d10be029c5a28b090fd61ffc07f80c300ee0374185873b06520cb4288834d0f6e178419883a90ee2005457481670b721862082c30b014e03fc06e873b06522aa4288834d0476245a080c5b90149039e29e855d020100762dc835e801f039c15d80e7002e36846aa8e33003a24d403a895d00ca254c4ad800f020a0acc16089510d021f4c35d805509660f2c00a870b0d0a2d143478d790652044c06e8bdd08ee1fec3fe8a1f0a1e06d462583c6803b076400e82910065058600480e28227044c19685e50509039e0b0817b01ce259c14989130af205b2073c01702c209d40bd80e7086605942d1870b0d0a01b435586071a86216c2b08b0902da006c149812f1812177c0a1895d00fa036a0b6c06d0112043c02281cf02da020a073c3b112ae039c26c417b82ca168c00b8bff1316048c2bc806d008a020c00b8a2d0e161aac303817190b62c240a1826f04e205b6097830282cb005c07d895700360a4c4b385df01c6257207dc04501f5058600b8161018e35520b0c2f508060c5c2ef8af8801301b406f800881c7160403680df065e1da4071410183a20402043c08706e1005e0b08017005220e20b0ca03002d000611580008117022c000415d90ae00020adc3090001055e1008000800b001410b40d581aa00020a9c3e90001052e0c18000828b074c000414385a60002073c0e7000105061548000827f14ac000405b80b6000209ec9190001028e0518000826b240c00041319a520002097c1b7000104a616b8000824f11940004125932a000208ec35b000104664608000822f0c94000400d801a000208ac2c30001043e19a8000821b06cc000410b90220002083c4df0001041643d8000820327d400040fb8f960002036c06d0001038e439800081bf15dc00040db913e000206bc3a300010336706800081972adc00040c98a5e000205fcda9000102f66b98000816b2ca400040ad890a0002055cd1b000102a667b800081333394000409397560002048cbbd000102265398000810f172c00040838a6a0002040c1a3000101f60d3800080e3160c000406b800a0c52033c5cf000101762ea800080b314cc00040518a6e0002027c5d1000101262e68000808b06c40004043863a000201cc587000100de0338000802f000401b801700ce22e402889ab000100de00b88b7126a00a4238402d9aaa00a61c58000804f00042bd86e7042a07cc0d682f8804b355400cc0710001005e0148001052e0a544d588fa800b1474000c025008600dc016829100320a4441c800500ca005c34280390002009c35584b90aca112c02e80e9017e067a01bc001006e00b400b80050002246c49a8045003a3444000802d1236250c47c8005002e1c2c34280270ce200e43558481009e01241f885b10222310c3654049887e000402a89c304a2061c0d480490dda20d2027c001005a246c0194045804e15940028017058a00ca014c0f717d500960148024806723e403a8942805300cc00b86ab07c6001401380290d0a33f2019c00508f2005c38386ab004e1a142198573049d001601c8033000a010e0218aaa8067000448d8e330086354c00b800100661c0c022403382fe01ac02c804f00fa23e4040803307e1020647c89351102005c3558685004e19c400085b10d960444214894300ea141c266407d80020afc6aa404f82fe00040278381006623e2035c001090e011202ec215012100160008005006f07640be4005800a00dc00d88f8806f20e4002c037005a05fc1bc844700aa249416a8001002e009c02c805d0092001415e81bf10d9017600b86ab004e000410a8e3d052221540cf8a29012237bc0e34059800201162cc8d568087000448d4037806e000448d8ae4807300040ae403787e200b4019c17f024d00a601480010066246c47c4033907200a6014802d940600b4000891b126900b650182950002246c45b4029804a10cc1f880290002094c00b870b0d0a009c163858900aa270c128893507a22bac0df801d106a250c1ef84450216141c2ed87b51b5d00a6000825308f210cc00b870b004e0afc07085610aca0702012c0250002166448d894c804b0a4400cc0010b32259a002c1cf0579000600b802700021a143848029000a00940028019053a00ca00cc02d0032009c3388001002e1c240028567006e282c2d6835d03d900de2168027000200141498019005a00a40cb80470e26216c4b58e1d061602a2016c005053a00b45f48004805b005c0008609004e16d40278029003200b407b80338066001414c81648067009c3388001002e1c240028567047a065c01486ab0c12013c2da8e3b05261e046128c31186a1df41bd807d00ba142c2f583b30f921d243bb80428033354c002c00517f6005c01486ab0d0a00040138859084a001402c80190072005c01486ab00021c24304804f0d0a009c2da8e3d10aa29640198431052a25741eb89291992141467c4033806e016400c842500d6001401c8579117223944388027002e00a435580011c7a21743f580330b6a19c4304804f10b625ac6f3885514b21e6c3ca84250e121a1457882cf04ca))) (q (q (ReplayFast.packedGroup 6 0x5409f8083014e0c2c10d401d9aae00360018013090200fc34a8035008e00dc0128003003615b4388866f090201742f6842d10a602944228a1f1456246c01485c100fe15140468c07001a1f541d080b70039009600187110cde00f401c812702ba00640bb801502de00a42128024808f00d40168d5500061c443378013090200fc34a803500720064023893512ba256c03280b9170600a464d864f002a09ec12b8193199d011e0018013006a006402a80390e2219bc240803f0d2a011c00f8433005200544e182570a8a012c2ac80f30452197c32c81fd161a0554155404785220bd201fc035007e355c02780e4807f000c01a80130d0e00fc023804f003615b44ab8293086612e41568c5080bb000c2b680e10866255a027c44500aa051c09340479aaa000c388866f0d0e004c240803900aa00640238523009600540148433003d012e00182570a8a07f40f38228808f000c02a80390e2219bc24084450d562c1c42d885f16121ffc00f84330842005412b810b15d62af407589250206057c05384e902d22a4201fc037005900d60918bff1c6600d401782ad008a00e400984810cde1c4401f88c5118e22ec3588a3f1706216c0538b090506030c334830b010500fe009802f055a00fa017c045025200bc32d86610cd2229a014c029000500d60918bff006a38cc00182ad008a00e4009813709021c44516803f1172231445d8a3f0d62215442d84210f362964584807f022a095c0a980cd0132306c1ee80d504e20a0c0a180970cb619845c2811f099100fe0018a2d0e2219bc0228039026e12040b1898b052a02c44a88c51147e30745b78861001a298418583c90ed628142558083025604540a98661021211ac5d940359c6610f41eb80d100b600ce060815b17fe00be0228116804b015426d87ba80270094009802f018a01ca017cd57002600946c5802f00be00940098d8b052600be001802f07e200cc2dc8569089a05e400f803507ea23ec059803900aa24940648ccf047205dc6e884c70afe13f201ac003006600bc1f8870f0ad211340bc80350afe0ac46aa82910096022c01c8937124a24b455e885d01022bac3f58d1d047205dc0a882730b2500d60018033005e0fc422c82b104bd00ce00c8ae4805f11340a583e7077e1c9c247869f1ab9009e038804e804b011c0098d8b003e00946ab8d5300061c4423c84330d0e009c1f880298ad20402013cd5502ea000c038805504ae03e40f98aeb0216177c01482910192009c4ae4029928620d4013c445124900960128012803f35540148aaa802f00e40ff4013808e38ca007c661012500362198e4100d100162bf853b06c200fc01a4003800a0aec0014009823a01742f840039aaa000c00282c11c6605fc00b806d021a113402a8379000f249406c40058006004c002800912ce001c30640098026000c0028009002e00342bf891b011a006c030807f0e1e19bc2438293001e007c214895c8013000c0098005000f03ec2bc806d008a020c1c6800d0afe246c68e80770499001600280e5004e001434280130006005c004895b11f6121c48d8bff000e01fc0b085b90aea25742148110800f156c0038140804f004c1b28009800a01bc0094005801207640024009802603ec022806d0af2020c1c685a30006005c33787030d56009c019895b090e00bc365891b049a216c584800900d603dc145403381f600cc2438295008a01b42bc8083071a246c017824d00d70114036857901060c2c07d812f001201ac044810f039e0db2035c703118e2dec1e584ac806715e413a80170762262c1798089021e042c2cd4027808e004e0138d54801b01b4198855b06460efc065800d0025009e03c803300d6355c00b80031c660a440bf857f025a256c01380150172121c3878e2910b62c24722807512b901e603c8d54800f037c00340799aae1aac019806b002e000c03c80151c660a4400c8075089a256c2dc895d00fa121c1e5842916e101f600b80a701d202ba03cc0030e4e095c09e80bb07ce38ca019cd5500f2253403580171282121c001812d002a1c3c719801900662c2c71440799aaa01ac4a680170e06250424389351b42000c583885b16120a5445b803382fe076400b894106f21184019406b80d6355203bc1510541001e06d80070289013e39383bf04a6013c31c406b800638cc0bc8579089a0154492804b157a02044ba400f81be01b406d898101c601f42b5833f0105000e00182bb0006003c00b806b00ee01bc4ad89671b6623ec219847b0e22007e03680df003e01fc48d85750b72129c05285e11302293203bc06b000601ce13a806f07e901ae001801700da15e4156804501f605b404185a3145a0c2c023806b12b6259c62888b90e2212ea035c57900da0114041804701f6005c51685a303be1c4424086d102e2262a001c00f00060b046aa8e3301ce2cf429e801700da043403a805500d603fc06c809b013a0492035c53f023a028417181590b1d000e0018d54803f037c19885450372032c12d801e803b1eac0354003802e3684067800f00e6256c4b3893500ca38cc063895d07961c440738b3d057e02cc23c857900aa01e400a801d0b72215442d8279168a2c2448780c3036a0c2c05380ff01ba027c39d8003065202141a68389078d01ce067800f1aae32f47198291018e250c00c80171282) (ReplayFast.packedGroup 5 0x3e57d8d55000601c4000804906e90036016800a801300043928009023a04642238495010e05aa005ce33000b0aec000c00b01ca000c009800f002200dc002803d001a15fc0bf844d007201140878055024e0de4000823102b6025417484c700b2084c2c2400f80160394001800b0022004c156897d0d6e00dc007807f139e19cc027896713b60b3c2148c6280230054009400f8006004c005800d0022003c01e40138016048a007c0710e4e0efc22084c50c8a18e405d820d0159002e001800b004200dc00780050d2a000c006891b006e001401e801100fe16e4009857f011a121c33c844d0e1e15a40528429003217b400d4019800615a4387803900aa049c2dd8350801f002c01080030cde003c2b48019003612a448d40198006049c00c82391ba5003e0018037001d0016006857f02fe113400982dd0a4613f43d6800511a5008600a800a803b00e45bb4015801a05fc009802d000f000c2268d55007201541bc8001000d003e007803d00fe0046006844d00260f9c1df8071143603c422e88d2801f0034226807f07ce0efc393801480170044719800b0006004c006857f011a121c33c800f0e1e00744228191123610945bd843705ba05340a8802300821614330852d0bc2306c25380a3116500763878013090e01ea007c00300fe003c01e8bff001a114c05d8020801738cc0088003001a004c337801d00fe262c005891b055a22ec22c88b88017000c24385690e0619bc355868d086e318c49981910222052442285a70b6e287c33780b1086e3304005401d80061c0c33786ab001a004c1df872700e2023424386cf10aa29640128057116615b4070842516f6007400ac4c501760052012c003022a02f40a782330075008600683bf004e15fc00980fd08a602a44bc806700c613fc43785a4801f00342bf844105ba148c0a6815100460104331852d08321f94007807e803b000c393868d09f2140c25581730c8a306431b40158c8a04f2008c011005e2ffa008c0f50006005401e800d00260074010835910c60034249857f088e04640218013007204a405f834900a601342758151060e161409880d30022165405a4021888e04d406b866707b6034c0868d5a803b000c006814b07e2140400a803d00261aac38185e7003a11b41ac86cf10aa296455d82c90062000c42e87eb02960fc4223804300720d241d484f709ea15a430d82f8803b000c0a583f10bce1c0c3558501088e010c09a80d70cce0f6c0698021021a00ac1a581dd00a20ea44474015801a111c1eb805b1c660344019400d801a0c14001800d006a007401b89cf0026244c01c8045021e05740ab8d8d02b6)) (q (ReplayFast.packedGroup 3 0x10cc05c81910522213c42289511492287c5d18681032625740768cce8027000c00080110a7e0acc02a8039001e1c5416085690c121664343811d128224d449b843308f606444218845109a212c52b8795143e1ffc3f5850d002e004c36d8019002a048456e83850235006632d8523015604cc4a1401784ca04e4166813b01de005a00ac00306de023a009c003110224e42d1809108a229a411c823b01e628945cd82f8802335540018011001e179c2b4870b0d0e00e400f84330322210c4228a2914b2287c00982910d0202e44ae8a91020e1114185854706520072009c0030bce1c2c00089350b861dea008c2c10001) (ReplayFast.packedGroup 1 0x20aec0018009001605fc00080070581000e002800b001a36846aa8003000200440078715058200e41598013003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401384 : (runProg 6 (evenMask 217) (s2401384,get4 s2401384 0) p2401384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h60 h91 h94 h96 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401384 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1070 u69 69),(R Z2168 u122 122),Z2850⟩,⟨⟨(R u7 Z343 7),Z3903,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1331 94),Z2345,(R u57 Z2956 57)⟩,⟨⟨(R Z595 u92 92),Z3986,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u37 (R u1 Z1678 1) 37),Z2486,Z3264⟩,⟨⟨(R u96 Z804 96),Z4083,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1931,(R u100 Z2683 100),Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1148 7),Z2221,Z2887⟩,⟨⟨(R u65 Z427 65),Z3929,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,Z2377,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z652,Z4006,Z652,Z652⟩,(R u100 Z1754 100),Z2547,Z3304⟩,⟨⟨Z892,Z4101,Z892,Z892⟩,(R u101 (R u71 Z1988 71) 101),Z2748,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1203 u32 32),(R u100 Z2254 100),(R u57 Z2917 57)⟩,⟨⟨Z476,Z3949,Z476,Z476⟩,(R u96 (R u94 Z1542 94) 96),Z2412,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4025,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1855 100),Z2600,Z3339⟩,⟨⟨Z919,Z4130,Z919,Z919⟩,(R u100 Z2055 100),Z2773,Z3670⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1239 57),(R u101 Z2310 101),(R u121 Z2939 121)⟩,⟨⟨Z503,Z3967,Z503,Z503⟩,(R u96 Z1588 96),Z2457,Z3232⟩,⟨⟨Z762,(R Z4044 u91 91),Z762,Z762⟩,(R u101 Z1890 101),Z2647,Z3439⟩,⟨⟨Z999,Z4148,Z999,Z999⟩,(R u121 Z2109 121),Z2806,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1082,Z2191,Z2859⟩,⟨⟨(R u71 Z364 71),Z3908,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1346 28),Z2349,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2493 57),(R u60 Z3269 60)⟩,⟨⟨(R u65 Z845 65),Z4087,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1935 101),(R u100 Z2692 100),Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1163 71),(R u60 Z2226 60),Z2896⟩,⟨⟨Z441,Z3935,Z441,Z441⟩,(R Z1472 u30 30),Z2381,Z3105⟩,⟨⟨Z663,Z4010,Z663,Z663⟩,Z1765,Z2564,(R Z3311 u124 124)⟩,⟨⟨Z901,Z4116,Z901,Z901⟩,Z2011,Z2757,Z3633⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,Z1215,Z2262,(R u57 Z2922 57)⟩,⟨⟨Z480,Z3953,Z480,Z480⟩,Z1553,Z2420,Z3158⟩,⟨⟨(R u7 Z725 7),Z4029,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1865 100),Z2616,Z3353⟩,⟨⟨Z940,Z4134,Z940,Z940⟩,Z2064,Z2783,Z3691⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),(R u101 Z2317 101),(R u121 Z2943 121)⟩,⟨⟨Z520,Z3972,Z520,Z520⟩,(R u96 (R u94 Z1634 94) 96),Z2461,Z3236⟩,⟨⟨(R Z783 u32 32),(R Z4049 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u101 Z1896 101),(R u60 Z2652 60),Z3449⟩,⟨⟨Z1015,Z4153,Z1015,Z1015⟩,Z2126,Z2813,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1102 u30 30),Z2196,Z2866⟩,⟨⟨Z386,Z3921,Z386,Z386⟩,(R u60 (R u28 Z1398 28) 60),Z2361,(R u57 Z3012 57)⟩,⟨⟨(R Z620 u5 5),Z3995,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1732,(R u121 Z2516 121),(R u60 Z3276 60)⟩,⟨⟨(R u65 Z853 65),Z4091,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1939 101),(R u37 Z2716 37),Z3569⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,(R u71 Z1172 71),(R u60 Z2233 60),Z2907⟩,⟨⟨Z453,Z3939,Z453,Z453⟩,(R u96 (R u94 Z1529 94) 96),Z2386,(R u57 Z3112 57)⟩,⟨⟨Z696,Z4015,Z696,Z696⟩,Z1817,(R Z2588 u122 122),Z3322⟩,⟨⟨Z905,Z4120,Z905,Z905⟩,Z2031,Z2764,Z3644⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1221,Z2276,(R u57 Z2926 57)⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,Z1568,Z2430,(R Z3182 u30 30)⟩,⟨⟨(R u71 Z742 71),(R Z4034 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1869 100),Z2637,Z3386⟩,⟨⟨Z950,Z4139,Z950,Z950⟩,(R u57 Z2076 57),Z2792,Z3706⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1271 121),Z2332,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R Z543 u91 91),Z3976,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u96 (R u94 Z1646 94) 96),Z2470,Z3254⟩,⟨⟨Z791,Z4056,Z791,Z791⟩,(R u101 (R Z1904 u69 69) 101),Z2660,Z3475⟩,⟨⟨(R Z1021 u92 92),Z4158,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2140,Z2832,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),Z2217,Z2883⟩,⟨⟨(R u65 Z418 65),Z3925,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u60 (R u28 Z1409 28) 60),Z2369,(R u121 Z3036 121)⟩,⟨⟨(R Z646 u69 69),(R Z4000 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u100 Z1750 100),(R u121 Z2529 121),(R u96 Z3294 96)⟩,⟨⟨Z880,Z4095,Z880,Z880⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2734 101),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,(R u60 Z2242 60),Z2911⟩,⟨⟨Z459,(R Z3943 u91 91),Z459,Z459⟩,(R u96 (R u94 Z1538 94) 96),Z2404,(R u57 Z3123 57)⟩,⟨⟨Z705,Z4020,Z705,Z705⟩,(R u100 Z1848 100),(R Z2593 u122 122),Z3331⟩,⟨⟨Z911,Z4124,Z911,Z911⟩,(R u100 Z2049 100),Z2768,Z3663⟩⟩,⟨⟨⟨Z261,Z3875,Z261,Z261⟩,Z1227,(R u37 Z2294 37),(R u121 Z2935 121)⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R Z1574 u32 32),Z2435,(R u94 Z3204 94)⟩,⟨⟨(R u71 Z749 71),(R Z4040 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1879 37),Z2643,Z3425⟩,⟨⟨Z970,Z4143,Z970,Z970⟩,(R u121 Z2096 121),Z2801,Z3712⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3899,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1302 28),Z2341,(R u57 Z2952 57)⟩,⟨⟨Z568,Z3981,Z568,Z568⟩,(R u96 (R Z1657 u92 92) 96),Z2482,Z3260⟩,⟨⟨(R u96 Z800 96),Z4060,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 Z1908 37),(R u100 Z2676 100),Z3505⟩,⟨⟨Z1028,Z4164,Z1028,Z1028⟩,Z2161,Z2839,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1074 u69 69),(R Z2169 u122 122),Z2855⟩,⟨⟨(R u7 Z344 7),Z3904,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z2999⟩,⟨⟨(R Z596 u92 92),Z3988,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2487,(R u60 Z3265 60)⟩,⟨⟨Z811,Z4084,Z811,Z811⟩,(R u101 Z1932 101),(R u100 Z2685 100),Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),Z2222,Z2888⟩,⟨⟨(R u65 Z428 65),Z3930,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1461,Z2378,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨Z653,Z4007,Z653,Z653⟩,Z1755,Z2553,(R u96 Z3305 96)⟩,⟨⟨Z894,Z4102,Z894,Z894⟩,(R u101 (R u71 Z1997 71) 101),Z2753,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3858,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1207 u32 32),Z2256,(R u57 Z2919 57)⟩,⟨⟨Z477,Z3950,Z477,Z477⟩,(R u94 Z1543 94),Z2414,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z720 7),Z4026,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1857 100),Z2601,Z3341⟩,⟨⟨Z932,Z4131,Z932,Z932⟩,(R u100 Z2056 100),Z2776,Z3675⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),(R u101 Z2311 101),(R u121 Z2940 121)⟩,⟨⟨Z509,Z3969,Z509,Z509⟩,(R u96 Z1589 96),Z2458,Z3233⟩,⟨⟨Z771,(R Z4045 u91 91),Z771,Z771⟩,(R u101 Z1891 101),Z2648,Z3443⟩,⟨⟨Z1002,Z4149,Z1002,Z1002⟩,Z2117,Z2807,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1098 u30 30),Z2193,Z2860⟩,⟨⟨(R u71 Z367 71),Z3914,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1347 28),Z2356,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z602,Z3992,Z602,Z602⟩,Z1712,(R u57 Z2497 57),(R u60 Z3270 60)⟩,⟨⟨(R u65 Z847 65),Z4088,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1936 101),(R u37 Z2703 37),Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1165 71),Z2227,Z2900⟩,⟨⟨Z446,Z3936,Z446,Z446⟩,Z1499,Z2382,(R u57 Z3106 57)⟩,⟨⟨(R Z675 u30 30),Z4011,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1787 u36 36),Z2565,Z3317⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,Z2025,Z2758,Z3635⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3862,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u96 Z1217 96),(R u100 Z2264 100),(R u57 Z2923 57)⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,Z1564,Z2421,Z3179⟩,⟨⟨(R u71 Z736 71),Z4030,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1866 100),Z2618,Z3382⟩,⟨⟨Z943,Z4135,Z943,Z943⟩,(R u57 Z2067 57),Z2784,Z3692⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3884,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2325,(R u121 Z2944 121)⟩,⟨⟨Z523,Z3973,Z523,Z523⟩,(R u96 (R u94 Z1635 94) 96),Z2463,Z3240⟩,⟨⟨(R u96 Z787 96),Z4052,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u101 Z1898 101),Z2654,Z3458⟩,⟨⟨(R Z1017 u92 92),Z4154,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2128,Z2815,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1117 94),Z2203,Z2880⟩,⟨⟨(R u1 Z392 1),Z3922,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u60 (R u28 Z1403 28) 60),Z2366,(R u57 Z3013 57)⟩,⟨⟨(R Z621 u5 5),Z3997,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1734 u36 36),(R u121 Z2519 121),Z3278⟩,⟨⟨Z864,Z4092,Z864,Z864⟩,(R u101 Z1940 101),Z2722,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),(R u60 Z2235 60),Z2908⟩,⟨⟨Z456,Z3940,Z456,Z456⟩,(R u96 (R u94 Z1530 94) 96),Z2388,(R u57 Z3116 57)⟩,⟨⟨(R u94 Z697 94),Z4016,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u100 Z1845 100),(R Z2589 u122 122),Z3324⟩,⟨⟨Z906,Z4121,Z906,Z906⟩,(R Z2033 u36 36),Z2765,Z3645⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3868,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u96 Z1223 96),(R u37 Z2278 37),(R u57 Z2927 57)⟩,⟨⟨Z487,Z3959,Z487,Z487⟩,Z1569,Z2432,(R Z3183 u30 30)⟩,⟨⟨(R u71 Z745 71),(R Z4036 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1870 100),Z2639,Z3388⟩,⟨⟨Z956,Z4140,Z956,Z956⟩,(R u57 Z2083 57),Z2793,Z3707⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3896,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1282 u91 91),Z2333,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z544 u91 91),Z3978,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u96 (R u94 Z1647 94) 96),Z2472,Z3257⟩,⟨⟨(R u96 Z794 96),Z4057,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1905,(R u60 Z2662 60),Z3498⟩,⟨⟨(R Z1022 u92 92),Z4160,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2141,Z2833,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),Z2218,Z2884⟩,⟨⟨(R u65 Z421 65),Z3926,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u60 (R u28 Z1410 28) 60),Z2370,(R u121 Z3037 121)⟩,⟨⟨(R Z647 u69 69),Z4001,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u100 Z1751 100),Z2537,Z3298⟩,⟨⟨Z882,Z4096,Z882,Z882⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2736 101),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,Z2250,(R u57 Z2914 57)⟩,⟨⟨Z467,Z3944,Z467,Z467⟩,(R u96 (R u94 Z1539 94) 96),Z2408,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z710 7),Z4021,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1849 100),Z2594,Z3333⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,(R u100 Z2050 100),Z2769,Z3665⟩⟩,⟨⟨⟨Z262,Z3876,Z262,Z262⟩,(R u96 Z1228 96),Z2299,(R u121 Z2936 121)⟩,⟨⟨Z492,(R Z3963 u91 91),Z492,Z492⟩,(R u96 Z1581 96),Z2440,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z751 71),(R Z4041 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1880 37),Z2644,Z3427⟩,⟨⟨(R u28 Z975 28),Z4145,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2100 121),Z2803,Z3713⟩⟩,⟨⟨⟨Z334,Z3900,Z334,Z334⟩,(R Z1313 u30 30),Z2342,(R u57 Z2953 57)⟩,⟨⟨Z573,(R Z3982 u91 91),Z573,Z573⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3261⟩,⟨⟨(R u96 Z801 96),Z4061,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u37 Z1909 37),Z2677,Z3506⟩,⟨⟨Z1032,Z4167,Z1032,Z1032⟩,(R Z2164 u122 122),Z2841,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2170,Z2856⟩,⟨⟨(R u71 Z361 71),(R Z3905 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1342 28),Z2347,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z597 u92 92),Z3989,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u101 (R u65 Z1698 65) 101),Z2488,Z3266⟩,⟨⟨(R u1 Z823 1),Z4085,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1933 101),Z2686,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),Z2223,Z2889⟩,⟨⟨Z436,Z3931,Z436,Z436⟩,(R Z1469 u30 30),Z2379,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z654,Z4008,Z654,Z654⟩,Z1758,Z2562,(R u96 Z3306 96)⟩,⟨⟨Z895,Z4114,Z895,Z895⟩,(R u101 (R u71 Z1999 71) 101),Z2754,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3859,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1209,(R u100 Z2258 100),(R u57 Z2920 57)⟩,⟨⟨Z478,Z3951,Z478,Z478⟩,(R u94 Z1545 94),Z2415,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z722 7),Z4027,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1859 100),Z2606,Z3351⟩,⟨⟨Z935,Z4132,Z935,Z935⟩,Z2057,Z2780,Z3677⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R u121 Z2941 121)⟩,⟨⟨Z515,Z3970,Z515,Z515⟩,Z1594,Z2459,Z3234⟩,⟨⟨Z773,(R Z4046 u91 91),Z773,Z773⟩,(R u101 Z1892 101),(R u60 Z2649 60),Z3445⟩,⟨⟨Z1003,Z4151,Z1003,Z1003⟩,Z2119,Z2808,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1100 u30 30),Z2194,Z2862⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1367,Z2358,(R u57 Z3010 57)⟩,⟨⟨Z605,Z3993,Z605,Z605⟩,Z1729,(R u57 Z2499 57),Z3272⟩,⟨⟨(R u65 Z849 65),Z4089,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1937 101),(R u37 Z2710 37),Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),(R u60 Z2229 60),Z2901⟩,⟨⟨Z447,Z3937,Z447,Z447⟩,(R u96 (R u94 Z1527 94) 96),Z2383,(R u57 Z3110 57)⟩,⟨⟨(R Z677 u30 30),Z4012,(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1788 u36 36),Z2566,Z3319⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,Z2026,Z2760,Z3639⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3863,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u96 Z1219 96),(R u100 Z2267 100),(R u57 Z2924 57)⟩,⟨⟨Z482,Z3955,Z482,Z482⟩,Z1565,Z2424,(R Z3180 u30 30)⟩,⟨⟨(R u71 Z739 71),Z4032,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1867 100),Z2619,Z3384⟩,⟨⟨Z944,Z4136,Z944,Z944⟩,(R u57 Z2070 57),Z2790,Z3696⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1268 121),Z2329,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z526,Z3974,Z526,Z526⟩,(R u96 Z1641 96),Z2465,Z3245⟩,⟨⟨Z788,Z4054,Z788,Z788⟩,(R u101 Z1899 101),(R u60 Z2656 60),Z3469⟩,⟨⟨(R Z1018 u92 92),Z4156,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2138,Z2817,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 Z1120 94),Z2211,Z2881⟩,⟨⟨(R u1 Z398 1),Z3923,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 (R u28 Z1404 28) 60),Z2367,(R u57 Z3014 57)⟩,⟨⟨(R Z625 u5 5),Z3998,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1735 u36 36),(R u121 Z2523 121),(R u60 Z3281 60)⟩,⟨⟨Z871,Z4093,Z871,Z871⟩,(R u101 Z1941 101),(R u101 Z2729 101),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2236,Z2909⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R u94 Z1532 94),Z2389,(R u57 Z3117 57)⟩,⟨⟨(R u94 Z698 94),(R Z4017 u91 91),(R u94 Z698 94),(R u94 Z698 94)⟩,(R u100 Z1846 100),(R Z2591 u122 122),Z3327⟩,⟨⟨Z907,Z4122,Z907,Z907⟩,(R Z2034 u36 36),Z2766,Z3649⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3873,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u96 Z1225 96),(R u37 Z2281 37),(R u57 Z2928 57)⟩,⟨⟨Z488,Z3960,Z488,Z488⟩,Z1571,Z2433,(R Z3184 u30 30)⟩,⟨⟨(R u71 Z746 71),(R Z4037 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 Z1873 37),Z2641,Z3390⟩,⟨⟨(R Z964 u91 91),Z4141,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2086,Z2796,Z3708⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3897,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1288,Z2335,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z545 u91 91),Z3979,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u96 (R u94 Z1648 94) 96),Z2475,Z3258⟩,⟨⟨(R u96 Z796 96),Z4058,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 Z1906 37),(R u60 Z2665 60),Z3500⟩,⟨⟨Z1023,Z4161,Z1023,Z1023⟩,Z2142,Z2834,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3805,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1145 7),Z2219,Z2885⟩,⟨⟨(R u65 Z422 65),Z3927,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u60 (R u28 Z1414 28) 60),Z2372,(R u121 Z3039 121)⟩,⟨⟨(R Z649 u69 69),Z4003,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u100 Z1752 100),Z2541,(R u96 Z3299 96)⟩,⟨⟨Z883,Z4099,Z883,Z883⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2738 101),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1195,(R u100 Z2251 100),(R u57 Z2915 57)⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,(R u96 (R u94 Z1540 94) 96),Z2409,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4023,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1851 100),Z2595,Z3335⟩,⟨⟨Z915,Z4128,Z915,Z915⟩,Z2051,Z2771,Z3666⟩⟩,⟨⟨⟨Z264,Z3877,Z264,Z264⟩,Z1231,(R u101 Z2304 101),(R u121 Z2937 121)⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,(R u96 Z1582 96),Z2442,Z3211⟩,⟨⟨Z754,(R Z4042 u91 91),Z754,Z754⟩,(R u37 (R Z1888 u5 5) 37),Z2645,Z3430⟩,⟨⟨Z993,Z4146,Z993,Z993⟩,(R u121 Z2102 121),Z2804,Z3715⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3901,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1319 94),Z2343,(R u57 Z2954 57)⟩,⟨⟨Z587,Z3983,Z587,Z587⟩,(R u37 (R u1 Z1672 1) 37),Z2484,Z3262⟩,⟨⟨Z802,Z4063,Z802,Z802⟩,(R u37 Z1911 37),(R u100 Z2679 100),Z3509⟩,⟨(R Z1046 u5 5),(R Z2166 u122 122),Z2843,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,Z2177,Z2858⟩,⟨⟨(R u71 Z363 71),(R Z3906 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1344 28),Z2348,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z598 u92 92),Z3990,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3267⟩,⟨⟨(R u65 Z840 65),Z4086,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1934 101),(R u100 Z2689 100),Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),Z2224,Z2895⟩,⟨⟨Z440,Z3932,Z440,Z440⟩,(R Z1470 u30 30),Z2380,(R u60 Z3073 60)⟩,⟨⟨Z656,Z4009,Z656,Z656⟩,Z1763,Z2563,(R u96 Z3310 96)⟩,⟨⟨Z899,Z4115,Z899,Z899⟩,(R u101 (R u71 Z2000 71) 101),Z2755,Z3632⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,(R u96 Z1213 96),(R u100 Z2260 100),(R u57 Z2921 57)⟩,⟨⟨Z479,Z3952,Z479,Z479⟩,(R u94 Z1551 94),Z2418,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z723 7),Z4028,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1860 100),Z2615,Z3352⟩,⟨⟨Z938,Z4133,Z938,Z938⟩,Z2061,Z2781,Z3689⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1251 57),(R u101 Z2316 101),(R u121 Z2942 121)⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,(R Z1605 u91 91),Z2460,Z3235⟩,⟨⟨(R Z779 u32 32),(R Z4048 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u101 Z1895 101),Z2651,Z3446⟩,⟨⟨Z1008,Z4152,Z1008,Z1008⟩,Z2122,Z2811,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1101 u30 30),Z2195,Z2865⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1397 28),Z2359,(R u57 Z3011 57)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,Z1730,Z2511,(R u60 Z3275 60)⟩,⟨⟨(R u65 Z851 65),Z4090,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1938 101),(R u37 Z2712 37),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),Z2230,Z2906⟩,⟨⟨Z452,Z3938,Z452,Z452⟩,(R u96 (R u94 Z1528 94) 96),Z2385,(R u57 Z3111 57)⟩,⟨⟨(R Z678 u30 30),Z4013,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u100 Z1799 100),Z2567,Z3321⟩,⟨⟨Z904,Z4119,Z904,Z904⟩,Z2027,Z2762,Z3642⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,Z1220,(R Z2272 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z485,Z3956,Z485,Z485⟩,Z1566,Z2427,(R Z3181 u30 30)⟩,⟨⟨(R u71 Z740 71),Z4033,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1868 100),Z2632,Z3385⟩,⟨⟨Z947,Z4138,Z947,Z947⟩,(R u57 Z2074 57),Z2791,Z3703⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3886,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1270 121),Z2330,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z540 u91 91),Z3975,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u96 Z1642 96),Z2468,Z3251⟩,⟨⟨(R u96 Z790 96),Z4055,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u101 Z1901 101),(R u60 Z2658 60),Z3472⟩,⟨⟨(R Z1020 u92 92),Z4157,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2139,Z2829,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1125,Z2214,Z2882⟩,⟨⟨(R u65 Z415 65),Z3924,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1408 28),Z2368,(R u57 Z3015 57)⟩,⟨⟨Z638,Z3999,Z638,Z638⟩,(R u100 Z1749 100),(R u121 Z2525 121),Z3292⟩,⟨⟨Z877,Z4094,Z877,Z877⟩,Z1957,(R u101 Z2732 101),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,(R u60 Z2239 60),Z2910⟩,⟨⟨Z458,Z3942,Z458,Z458⟩,(R u96 (R u94 Z1537 94) 96),Z2392,(R u57 Z3118 57)⟩,⟨⟨Z700,Z4018,Z700,Z700⟩,(R u100 Z1847 100),(R Z2592 u122 122),Z3328⟩,⟨⟨Z910,Z4123,Z910,Z910⟩,(R u100 Z2048 100),Z2767,Z3651⟩⟩,⟨⟨⟨Z188,Z3874,Z188,Z188⟩,(R u96 Z1226 96),(R u37 Z2285 37),(R u57 Z2929 57)⟩,⟨⟨Z489,Z3961,Z489,Z489⟩,Z1572,Z2434,(R u94 Z3193 94)⟩,⟨⟨(R u71 Z748 71),(R Z4039 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1875 37),Z2642,Z3424⟩,⟨⟨(R Z969 u91 91),Z4142,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2093 121),Z2800,Z3710⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3898,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1291 28),Z2340,(R u57 Z2951 57)⟩,⟨⟨Z546,Z3980,Z546,Z546⟩,(R u96 Z1652 96),Z2476,Z3259⟩,⟨⟨(R u96 Z798 96),Z4059,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u37 Z1907 37),Z2674,Z3501⟩,⟨⟨Z1025,Z4163,Z1025,Z1025⟩,Z2143,Z2837,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1146 7),Z2220,Z2886⟩,⟨⟨(R u65 Z424 65),Z3928,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u28 Z1415 28) u32 32),Z2376,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R Z650 u69 69),Z4004,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u100 Z1753 100),Z2544,(R u96 Z3300 96)⟩,⟨⟨Z891,Z4100,Z891,Z891⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2742 101),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1198,Z2253,(R u57 Z2916 57)⟩,⟨⟨Z470,Z3947,Z470,Z470⟩,(R u96 (R u94 Z1541 94) 96),Z2411,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4024,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1853 100),Z2597,Z3337⟩,⟨⟨Z917,Z4129,Z917,Z917⟩,(R u100 Z2054 100),Z2772,Z3668⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,Z1235,(R u101 Z2307 101),(R u121 Z2938 121)⟩,⟨⟨Z497,Z3966,Z497,Z497⟩,(R u96 Z1583 96),Z2456,Z3226⟩,⟨⟨Z758,(R Z4043 u91 91),Z758,Z758⟩,(R u101 Z1889 101),Z2646,Z3437⟩,⟨⟨Z997,Z4147,Z997,Z997⟩,(R u121 Z2106 121),Z2805,Z3716⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1320 94),Z2344,(R u57 Z2955 57)⟩,⟨⟨(R Z593 u92 92),Z3985,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u37 (R u1 Z1677 1) 37),Z2485,Z3263⟩,⟨⟨(R u96 Z803 96),Z4064,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 Z1913 37),Z2680,Z3519⟩,⟨Z1062,(R Z2167 u122 122),Z2847,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401384 ok2401384)
