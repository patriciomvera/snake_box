import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4362543159) (lf 57731273269289) (lf 16912711708)) (node (lf 1220629) (lf 1459208065340948484) (lf 2023635) (lf 2064463)) (node (lf 14966841503) (lf 14430150867) (lf 3162383) (lf 14966841503)) (node (lf 57727649128487) (lf 121510733455517) (lf 3211631) (lf 57727649128487))) (node (node (lf 13221666949) (lf 1414164371814563866) (lf 1630363545496281130) (lf 1695916)) (node (lf 30238247673875) (lf 1646665) (lf 16980599019) (lf 17047519358)) (node (lf 123705863938193) (lf 972894631594852500) (lf 3522857) (lf 123705863938193)) (node (lf 4228259887) (lf 8265145767599913156766) (lf 3416479) (lf 4228259887))) (node (node (lf 40134926082057) (lf 35738356244535) (lf 132507057823917) (lf 14228602938)) (node (lf 1253401) (lf 1679555) (lf 9445881521099733975230) (lf 1253401)) (node (lf 11342749859) (lf 6510288983) (lf 3506497) (lf 11342749859)) (node (lf 97318524526761) (lf 15369789603) (lf 1597575) (lf 97318524526761))) (node (node (lf 1433759) (lf 70922862583857) (lf 140203907735727) (lf 1736899)) (node (lf 120409073868947) (lf 647239) (lf 141304359002305) (lf 120409073868947)) (node (lf 30239321546787) (lf 123709622493385) (lf 3424599) (lf 30239321546787)) (node (lf 1351829) (lf 61029942616103) (lf 117657945423896) (lf 1351829)))) (node (node (node (lf 1597573) (lf 4362543145) (lf 7047028777) (lf 13087604776)) (node (lf 86321931657363) (lf 117111478853765) (lf 1859795) (lf 16107864176)) (node (lf 35736342732825) (lf 14430134419) (lf 3293455) (lf 35736342732825)) (node (lf 89464347826477860678582280) (lf 139103322218701) (lf 3441009) (lf 89464347826477860678582280))) (node (node (lf 188423) (lf 1532077) (lf 16040943843) (lf 1867948)) (node (lf 47832447000599) (lf 99135754527527676485877828) (lf 17114816731) (lf 17047715966)) (node (lf 123708011454609) (lf 1540282755513507910) (lf 3408183) (lf 123708011454609)) (node (lf 12819226795) (lf 106390194929471084095537184) (lf 3473791) (lf 12819226795))) (node (node (lf 92919001391241) (lf 35738356211759) (lf 139104127590605) (lf 16912957498)) (node (lf 84628054252200188107194376) (lf 1925339) (lf 2105473) (lf 84628054252200188107194376)) (node (lf 15369281699) (lf 5973401625) (lf 3227973) (lf 15369281699)) (node (lf 132503030833297) (lf 8634112179769926238370) (lf 15033491552) (lf 132503030833297))) (node (node (lf 5435957257) (lf 11806492703664705503264) (lf 1974385) (lf 1867971)) (node (lf 1286173) (lf 1827023) (lf 141304224555201) (lf 1286173)) (node (lf 56628540153895) (lf 1008925627905540248) (lf 3195229) (lf 56628540153895)) (node (lf 1396149973103861782) (lf 1612345848116068390) (lf 92369446043676) (lf 1396149973103861782)))) (node (node (node (lf 1597587) (lf 12416639129) (lf 132506789404873) (lf 16912810024)) (node (lf 14295408787) (lf 8412634141899923931268) (lf 17114783975) (lf 131955757547606)) (node (lf 53330676293661) (lf 119311307530437) (lf 3375385) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 9298167940976811278492) (lf 3375481) (lf 8560118009301034107016))) (node (node (lf 1237127) (lf 1581229) (lf 200118633341004) (lf 17047060606)) (node (lf 100615582834835) (lf 114912455614661) (lf 17249050845) (lf 100615582834835)) (node (lf 2886000675) (lf 122609976631495) (lf 3522871) (lf 2886000675)) (node (lf 1450033) (lf 141302345490653) (lf 10470088732) (lf 1450033))) (node (node (lf 7379454313395251101828) (lf 140200686117039) (lf 8855504637150434525356) (lf 13893107776)) (node (lf 7969822190145161576596) (lf 7315529805) (lf 70927023743041) (lf 7969822190145161576596)) (node (lf 15369314469) (lf 5973286937) (lf 3375433) (lf 15369314469)) (node (lf 1466515) (lf 128108474179749) (lf 2064519) (lf 1466515))) (node (node (lf 11879456905) (lf 565315) (lf 132507192107241) (lf 17047249022)) (node (lf 2214846491) (lf 53331750363153) (lf 3227907) (lf 2214846491)) (node (lf 100617059377319) (lf 14967070875) (lf 3490145) (lf 100617059377319)) (node (lf 105015642841255) (lf 8781695141208057757862) (lf 109961632350236) (lf 105015642841255)))) (node (node (node (lf 78582687194285503361908741) (lf 864792845495894168) (lf 128108474212521) (lf 1409091)) (node (lf 10537312389) (lf 127008023060679) (lf 16577781943) (lf 16913268832)) (node (lf 123705863954589) (lf 121510599237781) (lf 3227943) (lf 123705863954589)) (node (lf 837765199746654370) (lf 140202833862875) (lf 3506553) (lf 837765199746654370))) (node (node (lf 22541666164741) (lf 2072749) (lf 139104127639781) (lf 105565599039546)) (node (lf 100615985488019) (lf 8560262142083443769540) (lf 1720445434923434046) (lf 100615985488019)) (node (lf 15235080355) (lf 9076770979996205891734) (lf 3522875) (lf 15235080355)) (node (lf 35737416572945) (lf 9445746397715736690848) (lf 12214255623) (lf 35737416572945))) (node (node (lf 86321394720901) (lf 140200551833759) (lf 110620845065368920025317422) (lf 15302393920)) (node (lf 1269787) (lf 13758931085) (lf 8657838145) (lf 1269787)) (node (lf 125905692565637) (lf 119311441764505) (lf 3195211) (lf 125905692565637)) (node (lf 1515699) (lf 1044961022799544484) (lf 105563317338136) (lf 1515699))) (node (node (lf 12013707411) (lf 1728707) (lf 9445818464107209818288) (lf 131954818023496)) (node (lf 10671579287) (lf 132506252353737) (lf 3457285) (lf 10671579287)) (node (lf 8486285992611741450374) (lf 1567303803656044572) (lf 3506535) (lf 8486285992611741450374)) (node (lf 9076626847213796245654) (lf 1908841) (lf 123155772080156) (lf 9076626847213796245654))))) (node (node (node (node (lf 1106053) (lf 3825655849) (lf 7584161865) (lf 139648446742556)) (node (lf 15944596496403) (lf 117111747322053) (lf 2023603) (lf 2064591)) (node (lf 1318945) (lf 14698586323) (lf 3211535) (lf 1318945)) (node (lf 57727112241161) (lf 123709890928845) (lf 3285391) (lf 57727112241161))) (node (node (lf 13221798021) (lf 12819325099) (lf 16040960235) (lf 1736876)) (node (lf 47830433718291) (lf 44535120453641) (lf 16980599003) (lf 16913317990)) (node (lf 106113677861009) (lf 990909030104334484) (lf 3195179) (lf 106113677861009)) (node (lf 7449468971) (lf 9371954918371161129118) (lf 3359103) (lf 7449468971))) (node (node (lf 79791760533807327459983364) (lf 35738356244527) (lf 139104396091597) (lf 117660227125306)) (node (lf 48929945346057) (lf 1794253) (lf 9445881521099197104318) (lf 48929945346057)) (node (lf 125905424130211) (lf 53332287348761) (lf 3522881) (lf 125905424130211)) (node (lf 132503030849709) (lf 15772475619) (lf 1695879) (lf 132503030849709))) (node (node (lf 927837191354318982) (lf 11806208975238511067168) (lf 140203773485287) (lf 14362001475)) (node (lf 837756402579759250) (lf 909391) (lf 141304358904033) (lf 837756402579759250)) (node (lf 56627600613411) (lf 123709622493337) (lf 3490135) (lf 56627600613411)) (node (lf 101167016476820) (lf 57731273252903) (lf 131951596797976) (lf 101167016476820)))) (node (node (node (lf 1204359) (lf 4362543129) (lf 132506789404901) (lf 109962437656616)) (node (lf 10268876947) (lf 125908377247941) (lf 1859763) (lf 2064596)) (node (lf 53328528777241) (lf 14698569875) (lf 3195157) (lf 53328528777241)) (node (lf 6789194545579406164104) (lf 139103053717709) (lf 3457393) (lf 6789194545579406164104))) (node (node (lf 319495) (lf 1532061) (lf 9224444023324234498218) (lf 15436447846)) (node (lf 47832446984211) (lf 99135754527523827993837576) (lf 17114816699) (lf 47832446984211)) (node (lf 1335331) (lf 1540282755513507862) (lf 3424567) (lf 1335331)) (node (lf 16040452267) (lf 106390194929471083827036192) (lf 3506559) (lf 16040452267))) (node (node (lf 110512261243017) (lf 69823350956087) (lf 139104127590573) (lf 139650460008506)) (node (lf 88520954912905) (lf 1053962173398220994) (lf 8658083953) (lf 88520954912905)) (node (lf 11611218085) (lf 6510288969) (lf 3293509) (lf 11611218085)) (node (lf 1499315) (lf 130307497681093) (lf 1867911) (lf 1499315))) (node (node (lf 3288604689) (lf 96718788228421268019740704) (lf 111225898279995991999184976) (lf 16107724912)) (node (lf 51129237069845) (lf 1958095) (lf 1157564759124213952) (lf 51129237069845)) (node (lf 88859811084653856798556166) (lf 14967087323) (lf 3318163) (lf 88859811084653856798556166)) (node (lf 1396146674501730326) (lf 13208364209916567142438) (lf 11544002588) (lf 1396146674501730326)))) (node (node (node (lf 1597603) (lf 101717107875993) (lf 132506789404841) (lf 12215222326)) (node (lf 10268876933) (lf 1630279) (lf 17114783959) (lf 16913186902)) (node (lf 35736342700049) (lf 121510330785989) (lf 3424537) (lf 35736342700049)) (node (lf 1400875) (lf 1826911) (lf 3424633) (lf 1400875))) (node (node (lf 1368199) (lf 1581213) (lf 132507057873125) (lf 13087719478)) (node (lf 118207768879251) (lf 119310502125765) (lf 16980484317) (lf 118207768879251)) (node (lf 11476967587) (lf 9076798002144061571270) (lf 3359035) (lf 11476967587)) (node (lf 35737416622121) (lf 141302345490649) (lf 11275395112) (lf 35737416622121))) (node (node (lf 7379454317793767399558) (lf 140200686117023) (lf 1957999) (lf 14228652096)) (node (lf 7969822186296669536392) (lf 6241755205) (lf 70927023611969) (lf 7969822186296669536392)) (node (lf 125905424130181) (lf 12691792317210438467608) (lf 3424585) (lf 125905424130181)) (node (lf 12550856883) (lf 130307497435301) (lf 17046757502) (lf 12550856883))) (node (node (lf 14026940553) (lf 581699) (lf 132507192107185) (lf 117661166649416)) (node (lf 4228128799) (lf 101553310987325458780586000) (lf 3252619) (lf 4228128799)) (node (lf 127005875314855) (lf 9224371956933029675162) (lf 3514795) (lf 127005875314855)) (node (lf 105015642742935) (lf 9076843046387410583718) (lf 13892812828) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 1531963) (lf 132506789159081) (lf 1597612)) (node (lf 14295474325) (lf 7896134315035445444742) (lf 16577650871) (lf 139653010145376)) (node (lf 106113677910169) (lf 119311307415701) (lf 3375401) (lf 106113677910169)) (node (lf 1053944579064430763) (lf 140202833862871) (lf 3539321) (lf 1053944579064430763))) (node (node (lf 40133852209157) (lf 2072733) (lf 130307900350637) (lf 13087752250)) (node (lf 118209782145171) (lf 8560262138234951729288) (lf 1720445434923302974) (lf 118209782145171)) (node (lf 12013887651) (lf 9076798002144061472918) (lf 3350935) (lf 12013887651)) (node (lf 62126769446953) (lf 9445746396616225063072) (lf 12214919222) (lf 62126769446953))) (node (node (lf 9961593105864873607174) (lf 7084410014100092207262) (lf 110621361578709332567638062) (lf 131954281152576)) (node (lf 32437673631771) (lf 15906611405) (lf 70926084087873) (lf 32437673631771)) (node (lf 15369281669) (lf 123709622509769) (lf 3178833) (lf 15369281669)) (node (lf 1466517) (lf 1062975421309026468) (lf 13087473688) (lf 1466517))) (node (node (lf 10403111059) (lf 1859779) (lf 9445818463007429755056) (lf 16913072200)) (node (lf 12819095707) (lf 123709085524113) (lf 3482023) (lf 12819095707)) (node (lf 8486322024707295297670) (lf 123709890978005) (lf 3539303) (lf 8486322024707295297670)) (node (lf 9076653868811560468630) (lf 7584161895) (lf 15302098972) (lf 9076653868811560468630))))) (node (node (node (node (lf 1204357) (lf 3825655833) (lf 7584161833) (lf 11544100904)) (node (lf 15944596496389) (lf 125907840344261) (lf 2056419) (lf 14363033686)) (node (lf 35736342749213) (lf 14295916691) (lf 3244303) (lf 35736342749213)) (node (lf 89464347826477860678582308) (lf 139103322218709) (lf 3309935) (lf 89464347826477860678582308))) (node (node (lf 7231862348606289805445) (lf 1581243) (lf 15906726115) (lf 14362706006)) (node (lf 30238650343447) (lf 48933166964745) (lf 16980598971) (lf 16913399920)) (node (lf 123705863905425) (lf 990910679573102740) (lf 3178801) (lf 123705863905425)) (node (lf 7449468967) (lf 1843297) (lf 3383707) (lf 7449468967))) (node (node (lf 92919001325701) (lf 35738356244511) (lf 139104396091565) (lf 15302344762)) (node (lf 84628054252200188107210772) (lf 1794243) (lf 9445881518900173848766) (lf 84628054252200188107210772)) (node (lf 11611185315) (lf 5973401673) (lf 3547567) (lf 11611185315)) (node (lf 132503030849705) (lf 15504007331) (lf 1736839) (lf 132503030849705))) (node (node (lf 2214731789) (lf 11806492703664705568816) (lf 8855513644349823500462) (lf 14362894422)) (node (lf 981886983952629915) (lf 1712335) (lf 141304358772929) (lf 981886983952629915)) (node (lf 30239724216359) (lf 119311307448473) (lf 3539287) (lf 30239724216359)) (node (lf 1499191) (lf 1612349146718330950) (lf 16912678936) (lf 1499191)))) (node (node (node (lf 1335431) (lf 3825541145) (lf 128108608659657) (lf 126455112319016)) (node (lf 117108257235091) (lf 125908377182341) (lf 1728691) (lf 17047388286)) (node (lf 35736342732817) (lf 8043744303020015894674) (lf 3227927) (lf 35736342732817)) (node (lf 8560118009301034123428) (lf 121510330736797) (lf 3482023) (lf 8560118009301034123428))) (node (node (lf 581639) (lf 2072763) (lf 1941613) (lf 16107536496)) (node (lf 47832447049751) (lf 99135754527527676485877768) (lf 16980599021) (lf 47832447049751)) (node (lf 2617548835) (lf 1540279456911376406) (lf 3473719) (lf 2617548835)) (node (lf 12819226791) (lf 106390194929469984315408416) (lf 3539327) (lf 12819226791))) (node (node (lf 6198790635083801870468) (lf 69823216705591) (lf 130307497500845) (lf 13087801408)) (node (lf 119307817394313) (lf 5436448837) (lf 8658083937) (lf 119307817394313)) (node (lf 125905692598437) (lf 53332287234073) (lf 3211591) (lf 125905692598437)) (node (lf 1532083) (lf 125909316706469) (lf 16107233392) (lf 1532083))) (node (node (lf 5436088337) (lf 11806492703664302850080) (lf 111225898279995991999184944) (lf 2064451)) (node (lf 10537361549) (lf 53331750395921) (lf 1157563658807279808) (lf 10537361549)) (node (lf 100616656707747) (lf 16846135515) (lf 3375457) (lf 100616656707747)) (node (lf 11437260579666835849238) (lf 9076870068535266394310) (lf 105563585773596) (lf 11437260579666835849238)))) (node (node (node (lf 873787397950718084) (lf 12953526425) (lf 132506789388489) (lf 12483657786)) (node (lf 117108257235077) (lf 56630687899719) (lf 17114783927) (lf 139652339056726)) (node (lf 53328528744465) (lf 117112149942421) (lf 3490073) (lf 53328528744465)) (node (lf 1342104577880973346) (lf 69825498701911) (lf 3449251) (lf 1342104577880973346))) (node (node (lf 1630343) (lf 2072769) (lf 139104396091627) (lf 131953610063926)) (node (lf 100615985504407) (lf 128107668906181) (lf 1153060609606910172) (lf 100615985504407)) (node (lf 15235063971) (lf 8191327264458147414166) (lf 3391803) (lf 15235063971)) (node (lf 62125695688745) (lf 9445746397716005191888) (lf 1409031) (lf 62125695688745))) (node (node (lf 15944059559941) (lf 140200551866551) (lf 69826572574823) (lf 117660629778496)) (node (lf 7969822190145161576584) (lf 14832738501) (lf 8657969249) (lf 7969822190145161576584)) (node (lf 11611185285) (lf 123709622509781) (lf 3490121) (lf 11611185285)) (node (lf 12282388643) (lf 1062977070778040516) (lf 85772107743256) (lf 12282388643))) (node (node (lf 11879587985) (lf 1614019) (lf 132507192074417) (lf 15302459464)) (node (lf 4228112407) (lf 101553901350691461298487312) (lf 3375365) (lf 4228112407)) (node (lf 127005875298467) (lf 1810525) (lf 3359079) (lf 127005875298467)) (node (lf 9076653869361651925158) (lf 9076870068535266164902) (lf 14228357148) (lf 9076653869361651925158)))) (node (node (node (lf 13221568645) (lf 172627486793770) (lf 1080992019110232232) (lf 13423181896)) (node (lf 14295408773) (lf 8486430125394151096454) (lf 1693423835615526968) (lf 16107995248)) (node (lf 123705863954585) (lf 990910679573217476) (lf 3424553) (lf 123705863954585)) (node (lf 11879686315) (lf 140202833862815) (lf 3187075) (lf 11879686315))) (node (node (lf 22541666230281) (lf 1135012671697289372) (lf 139104396091621) (lf 109963645616186)) (node (lf 6715326495144419672198) (lf 876621) (lf 9445881521099734106334) (lf 6715326495144419672198)) (node (lf 8338730055520019054755) (lf 9076798001593970114710) (lf 3375425) (lf 8338730055520019054755)) (node (lf 62125695639569) (lf 15504023779) (lf 12483354682) (lf 62125695639569))) (node (node (lf 1302673) (lf 9371810785588751483038) (lf 140203907735787) (lf 16913006656)) (node (lf 87421711769747) (lf 15906480269) (lf 141304359002353) (lf 87421711769747)) (node (lf 8412490009117514285188) (lf 123709622509721) (lf 3342673) (lf 8412490009117514285188)) (node (lf 1515685) (lf 1062977070777794724) (lf 109961363914776) (lf 1515685))) (node (node (lf 12013756563) (lf 1613893) (lf 2056439) (lf 139651399532616)) (node (lf 12819095703) (lf 132506252353681) (lf 3547567) (lf 12819095703)) (node (lf 1384489) (lf 139103322218715) (lf 3457387) (lf 1384489)) (node (lf 1515577) (lf 7047274569) (lf 126454307012636) (lf 1515577))))) (node (node (node (node (lf 1335429) (lf 35737953443865) (lf 62129453998121) (lf 105564391079976)) (node (lf 1243008891927830546) (lf 125908377215173) (lf 2056403) (lf 1867988)) (node (lf 35736342749209) (lf 14698602707) (lf 3260687) (lf 35736342749209)) (node (lf 89464347826474012186542088) (lf 123709890928797) (lf 3375473) (lf 89464347826474012186542088))) (node (node (lf 73735) (lf 16980123835) (lf 15906726059) (lf 15033794656)) (node (lf 47830836387863) (lf 48933703852041) (lf 17114816747) (lf 139654083887216)) (node (lf 123708011454617) (lf 1761367) (lf 3359031) (lf 123708011454617)) (node (lf 12819243183) (lf 106390194929471084095537232) (lf 3441023) (lf 12819243183))) (node (node (lf 110512261111941) (lf 69823350956091) (lf 132507057627309) (lf 131953878499386)) (node (lf 84628054252200188107210760) (lf 1925315) (lf 9408965512754617893054) (lf 84628054252200188107210760)) (node (lf 125905692565667) (lf 48934106505241) (lf 3195205) (lf 125905692565667)) (node (lf 132503030833321) (lf 15772442787) (lf 14362402902) (lf 132503030833321))) (node (node (lf 5435957261) (lf 11806492703664705568800) (lf 9372022478413690945710) (lf 15033983072)) (node (lf 981886983952621714) (lf 1695943) (lf 141304224686305) (lf 981886983952621714)) (node (lf 56628003282983) (lf 1008925627905638600) (lf 3277145) (lf 56628003282983)) (node (lf 1396149973103861798) (lf 1612349146718330918) (lf 139648178307096) (lf 1396149973103861798)))) (node (node (node (lf 1335443) (lf 12416639145) (lf 128108608659625) (lf 131952670539816)) (node (lf 10537312403) (lf 7822338331541218279556) (lf 1126035161941164210) (lf 15302574166)) (node (lf 53328528777233) (lf 121510599237843) (lf 3277079) (lf 53328528777233)) (node (lf 8560118005452542083208) (lf 139103053717661) (lf 3252619) (lf 8560118005452542083208))) (node (node (lf 1122439) (lf 16980074669) (lf 200118633341034) (lf 2064556)) (node (lf 84023517546408279781031942) (lf 99135754527527676485861384) (lf 17249050861) (lf 84023517546408279781031942)) (node (lf 2885984291) (lf 135804653084887) (lf 3506487) (lf 2885984291)) (node (lf 16040583343) (lf 123710025212113) (lf 10201653272) (lf 16040583343))) (node (node (lf 7379382255801213173892) (lf 69823216705583) (lf 139104127393965) (lf 109964048269376)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 8658083905) (lf 6789122479188201341064)) (node (lf 11342749829) (lf 6510288921) (lf 3227975) (lf 11342749829)) (node (lf 1466531) (lf 130307766132933) (lf 2064391) (lf 1466531))) (node (node (lf 10805715081) (lf 9445602264933327044768) (lf 111225898279995991730552880) (lf 2064579)) (node (lf 8117288054694580748428) (lf 62128917192777) (lf 3195139) (lf 8117288054694580748428)) (node (lf 127004935774371) (lf 14967070931) (lf 3440993) (lf 127004935774371)) (node (lf 105015777091751) (lf 9076870068535266394278) (lf 13087506460) (lf 105015777091751)))) (node (node (node (lf 2483101701) (lf 12416524441) (lf 132506789388457) (lf 12886310976)) (node (lf 14295441557) (lf 98531217785703672605851654) (lf 16577781975) (lf 131956428636256)) (node (lf 53330676293657) (lf 121510599237829) (lf 3522841) (lf 53330676293657)) (node (lf 1342130966160039970) (lf 123710025195735) (lf 3473785) (lf 1342130966160039970))) (node (node (lf 1122313) (lf 1417373) (lf 132507057873069) (lf 16912924726)) (node (lf 118209782161559) (lf 128107668906121) (lf 2089087) (lf 118209782161559)) (node (lf 11476983971) (lf 9076798002144061571222) (lf 3506491) (lf 11476983971)) (node (lf 62126769446959) (lf 9445746397716005191840) (lf 1409159) (lf 62126769446959))) (node (node (lf 42332338626565) (lf 140200551833775) (lf 69826438324327) (lf 123158187999296)) (node (lf 7969822190145161560200) (lf 15906480325) (lf 8657969217) (lf 7969822190145161560200)) (node (lf 15369347237) (lf 119311441764553) (lf 3539273) (lf 15369347237)) (node (lf 12282388627) (lf 1062977070778040484) (lf 11543969816) (lf 12282388627))) (node (node (lf 10134659219) (lf 1630403) (lf 9445818464107210014896) (lf 126457259802696)) (node (lf 12819112095) (lf 132506252353741) (lf 3449251) (lf 12819112095)) (node (lf 6715398561535624495238) (lf 53332555816989) (lf 3457383) (lf 6715398561535624495238)) (node (lf 9076653869361651925142) (lf 9076870067985174806694) (lf 117658213859356) (lf 9076653869361651925142)))) (node (node (node (lf 11074183301) (lf 172627486793754) (lf 7449960491) (lf 1409103)) (node (lf 1237015) (lf 8486466157489704943750) (lf 17114833147) (lf 2064612)) (node (lf 88521223381137) (lf 990910679573217428) (lf 3457321) (lf 88521223381137)) (node (lf 3288719399) (lf 140202699612375) (lf 3219847) (lf 3288719399))) (node (node (lf 40133852274697) (lf 1564735) (lf 132507057823949) (lf 13893058618)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 9445881521099734106302) (lf 7895918115861830975622)) (node (lf 1351717) (lf 1777753) (lf 3440961) (lf 1351717)) (node (lf 11216124835161333678096) (lf 15772459235) (lf 12886007872) (lf 11216124835161333678096))) (node (node (lf 1433745) (lf 1581121) (lf 140203907735783) (lf 139650862661696)) (node (lf 120407060603027) (lf 663631) (lf 141304359002337) (lf 120407060603027)) (node (lf 1368103) (lf 119311441666201) (lf 3359063) (lf 1368103)) (node (lf 1515669) (lf 1892455) (lf 14228324376) (lf 1515669))) (node (node (lf 7748434236364146507923) (lf 1459208065542299714) (lf 2023651) (lf 16107823216)) (node (lf 14966579351) (lf 8265082710607389065360) (lf 3326217) (lf 14966579351)) (node (lf 57727112241189) (lf 139103053766869) (lf 3195245) (lf 57727112241189)) (node (lf 35737953558569) (lf 7047274537) (lf 131951865233436) (lf 35737953558569))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16a232c50100b5116e282805a803313e400c445989ea0062050c02901410076004801c875b07fc36143a388060eb217fc27b0dad0bce181870c85c7012c369416b805605aa13fc2e308b509c6138827e85030b8c22c404384e20a02013c02700850a5e016829685bf0b7c17942f585be0bd2057c029015d01460178050809b00bc026404f805e013a029c02f00a50b9617282fe817b00c405e4179806605e2175c2eb08c905de019817682f700cc0bd42e985d20e8a186c27906190a4613a8290826b09ec09a43c984f60f221d0c2e907410a7e13b829e853709dc14d446785d6119a14ec277053901ee018807a89df141c02d400189de0002299c169030d07262a28538834f1694299407580ea069a0e1c1c90386018a1b6c36d06d6130238ec0b706691c6e244848708551c6602280ce8dfb11041ee4583888205341ee433b88c612fa19ac33509020cea283c5830a0d183622f86fd0e2d182e04f81ea8adf105c1ee44c5847e175223ac47508120ff4306447588ea182a261c25704b2018a23ec4c508fa130a023c0470add164e04f83368a93163c2a445898b2616542c447178922117c1f6471589220f14247471386460c9418083688e23145c35c82668e1f120418e470d86fe0dca385c38706c20c9207bc1f903ee06b407b470783c6123419043ad89aa0bbc24e83ad0b25028605280a109e51c160b680be8a2f02a40f4410b869a042a289c5950a2513f627e85168a07140c02d451f893e180a27dc4fb0a3d1bb626c81110dc71b8c24e451d8b2a147216cc2d907b51b1e20583d68d8709040b485d50da2062235ac6b50a391ace05d81f88d5f04241334603847218c22fec0b7067117ee05b81f68217042c02080c88bf3103c1eb45f782da07d22fac49d018a14562cc828f8ae6145200ec70302a6063c1eb83d905ae007414745f1869612722f6c0b703f117a61a8849c8bab05a40f345a7805200ac0f543d186fe0f422afc5a50abd15be0a9818e87a70a2c18e40f98bde16c430085fb0bea03e42fe856f02a21b0c2f4830501220ffc1e983850bf2169c24e833f06961c1419045a789b21c2a1e9c5f50b6217ec2f7856f0d860244182832307a617da2b7c0f90bfa17d42fd86010be617bc2d38287051617c41fe85ed0bee10f421c85ff05960c0c2ea856e8bdb03e42fe85fb0bea169c14385f107fa18041c285f9069608d424e84d90bd917de2f785f30c0217d42fd828b0dda03e42fe82870be20ff425a84c9093a0d142ea83010bed17562fa833f06a20c7c04b85d48b4f17d42fd86010be617bc2d8860307b611fc242848907821b1c2d383228c0703e42fe85f50bf618042f985ef087a10e422485ff05961acc1fd8303063a0cfc2b7c70d093903e62fa85fb0c0217cc2f783bd01f20a340ad809d07b610e422482cb0d660f46181832281f317ec1de85f50c0217cc2f785b101f215bc361830501220f441908323067e0e1435985f9094210e424783d509220fe430184cd09390f462fa85b10bf617bc3618091060a05442f48601050e0a2c1e885f108121abc24e833f06960c7c1c285f88d5f17ec1de86010be617bc2d884c90e0e17fc11a85ed09b2133c2fc86af0c051c1e38686008adf17ec1de86010e0e15bc24e871107ae10f438747118bf61804205870f8bfe1c3626b870b846a17b2384c3bd050e10341ec456f8bf60ef42fa86010be617bc2b783850d6617e421c834b0e0a0f6a383c5f50bf618041fc83d907ae0a1c21e85f1080617fa382c2870be115be2d885ef01f217d42fd86010be60cfc38285f706920d142ea85f1081a15ba382c3bd092e0c04247831d0942128c14582ca8e07054c14683d88d5f117c24886af07da12f41cd829a8e0310cc1df83d48dff025419046fd890a12fa071c0fb01c51bee155806905511be612681e88def0a1c1ea455987820f5a15fc559057d1bd60a881e28de7093432f44a5894a12ac35446f1872a12ea12ac25503ed1bbe244831e8ddb128425182ca84a7094412980628dd710f41eb46e9892a09640fb46e785ae0b5425a46e5893e12d2371c6b704d91b8614383d88dbf05b40ea81f8834f069c07bc0f700c515be14386d707b113de181831e875b0eb427b856e8daf12241e086d706411b7624983368db7024431d45238b3e148a36cc14b0c51198633080148daf023400a463b860a01fa2dec63b0b7a005232bc4df0cad1b5604b836501a51b4e20c821702a2063a134c5a304d115b6366856c8da3057428d4527818a149c2d28510817f07d40fc80fd017d1b3e24181e28d771aec33d4541875215042b8c5730ae11b0618083388b471b042d1453189fa14c2366c5a50b451b2e252848e8d9316542c946c78d660efc1ed828d0626123c07cc1d1039e005203dc0f900f602f2362c39507511b0e0a4815b0029169e048809d002914ae2d385950a5515862d385950ac11b062d2853c8ce70d2433946bf86020cca33bc08d060a0c7a23ac3ff0ced11ce0d8847508e6061409f83d68d7b11040ab83d68aeb16942ba46bb8472187235cc53d02bb16942934005800a003c0ae4135826a0f2235bc5930d6b165429f44f38002016c277859f0a0513c600084f309e1150e27e85428d670dfc1c582ca8d630cf404f81e88d5f129c25482ca8233048408c8062858f0b1c00a46ad82d20f9a355c2870639) (ReplayFast.packedGroup 6 0x188408c401d881e0072010c31d00420c7a027c31d063e1b9c042401d877a17cc00e804e8ebb0d5c355475b85920dfc21847598bba18bc22086a48b670a1c19242cf87520b3c1d544318d1618041c683810cbd10be1c7837f071616ca15ec42f057a10c233fc3950cfd0996100824104c901a6034846e8eaf081428b4755815207aa3a9c29506511d461438301012e0c823a7c22d022916ee24e859b0a860992134c2690b751d360a4815b0da30c1413c468383d61b440c346218d0608e431046d382a21b4a3a5c1cb0422078a3a4c0b103f11d1e0b381888bf7126c2fd474588fe04f23a1c24103091d06180868a8e7f10ec22680128e7b09340f3458d851a16322dcc1cf0b711cbe24284c08e4310cc1eb470581360c8a287c4ef0a1e02ba2f8c2090be1097607e81f5027a06a412e4447887e10cc32f4437888e10dc32f46c78dee0a1c1b2867281ef003407b40a38052028a35cc1ff0d7105de248817681ef003c3904047806603da00ec047003917ce20785f28ccb0034382465188321cba306c4910c19044e10381128bfb126c2fe463f877a1b1a2e5c3bd0b95171626985c48b9b13442e6461b89361992178c49b05e1023e04d808e8c1310e432845bf8c361822215c4a708550a7e31085be822b18fc08a4035806a0a7a14ec03505391cee0498073829e078a028c06f00a10136039804c8abf0a1c190432d8abe0cb239cc47f07ad1cde0b984990e3d011e20c80468e3f103c38f40bf806602fa14dc0350535013e038804f031d1c16007870485e30c2405d833c855f0bc415740fd83f203f40fa4735860a1ccc24681e28e6705040a7827885ab0c8418f82d5052100ce018803303f11cc6214848e8e0b075438245f783aa17da0c8c0b90dd1054e0a981908e5f054437046eb82a21baa396c31f063a024413a4717822e081c1a6401b81a2006c06a46b383aa09da038c18d00e2063a332c1d70d6517ce1de8153028609dc1f945b38be616ca1a6c041069a032216ec4a90926199216cc2dd05b106b61068169035908660f182310431146605b849b06b21b0207fc0ff07410fd628c845a8503102c14041ad81520d1c14a832d0aca14c40f5417788be183438b83f5078a06b40bb456d897615b41d4472b89020c8205ec09702ae1af203bc339066603fc03b80bc8e530c0418e47278786123a392c37f063d1c8e14486fe880f0bbc203846e8e43073c10787048e0f1b3437846b98baa1ae413546bd83c61c1c0e881cf0d791c7e1de83f2866f027c1c983368e1b123418f46d786961bb2319c6330c911b4e20b86ea8d870d9419046bd851a09d2326c4d30c991a6e0b485d507d61a5e27a852c810b008414840398072021406444f3839608440fc40a3814e028c279467f8a5e1414195467d850e0f64339c489064119c60ab86fc8cdf056c179466b849a14ae2ea852b0b75160618581d1091d0a061de86bc81e3091407882668133148c2c08280811f0264047856881e303c410f466988ba129c25e45038a46140a333c24d097108861268220822706e4089826c8b7307442b945a78b4e16e2332c307091d149632b868a837f14940df466187820f6a32fc68300260024008857c8caf08e4311464d822e099a227c43d0969110e2218445089e1932328c43d0892193633f80130012004400a45dd8c9a11142ee464d8c5a10f43144633847218520c2c11104cd005e0c280170311186e27084e90d35182632b865e8bdf17bc35384e70d3517be26f84dd0d2d179e11c85e1847617aa2eec44b0d39176e13c827b091d041e083824504cd174e0d9824304c9173612385ba8b970a1420683d48b93091c35745c782be027c0fd45c38ca2170a2d9c0090b65171612386f085d7108c1754179835a05e22b0c561065116ee22a84b88a8f116c2a38296822b00242dd403d807a045406444438c4218b422185bf801216fa2e1c013002200242b545c1839e15f22dfc01100260bca2ddc013002216f22d9c013002215522d8c505065916be243831e85fb0bf427183ba8857118c1e1842a8b4b15fc1a785768b43179c1a8867c8b3f167c33985dc8b3f0d141a885e0866f0cd419b8497053916761df848e8b2b0b6c16b83228b1f121c190458d891a0c8a1f8c3f108fe0fd2070c0e10589162e13a832287470d2c1d140158b9a00522bfc5c90afd15f62e8857c8aef16bc2bb45738b7615ca2b5c5bf0ad515a62e286608ac7171c2b445558b62158a2a9c5cb0aa9153e2e985528a7716cc2a742f38b6e14ea173c4a305e50b2e2e182ca84ef00d413b429f85ce0a7a14dc2e705350a76173829c852f0b84139829685971704165401380260b2a004c0090595004600882ca802b19ac00a457f8cce00522bec66f002915de2ed80148ae718cc00a456b8c9a00522b4c6650029158e2f780148aab19a400a45538ce200522a7c609002914ee30d8014858b0b1400a427784ee005213cc27900290b06160801484eb09d400a427b84f6005227fc53b09fd016e2b5805a8a9715ac2a545198b1e1462286c58f0a19151e2c7854e857f167c15f40018b3e00022a2c59f0afd14e62cf85688a6b167c2a3450b8b3e142a232c59d08c914862a285208a1316542a945078b4214d2282c5730ac514062b985548843163421040198b1a006227cc58d0b1513d62c68576884315f4210405b8a12)) (q (ReplayFast.packedGroup 6 0x174030859f08ea003413e808507ae108c25f84c9093a166428080250d4502162438495079e107422e871b098e12fc09b84e301fe07ea006c3db001a0f62030c2870e16096a02ec09b03961254074805306060c042438211041e08cc3b586c507b60f6421f800d0e1613b425f84c105d601841d04059878212543848175053604f43b983f70356066a029c3230ede101c247400d8e2610742718471097d002e34f800302920f0400682370456084410781fd01d212540e5825704b207bc129813d03360b24253859d084e0c04287866107f209f414383110b3e0a6c3b9841d0016127426486690742021417e400b8b3e1664280862b0c4a175c302800b0c39009630885e50d2619ec005c0410b15000e34f8237004a002c00182f2804b03a424a81cb01360094191831f0ede0a1c14682750ed61de406f863b0f1602ec1cc8762804b08ac108820f01d2125411981cb013612242438301060a0c0c2ed828d02b60c94012870b01ce0174129805900a5009614683d9092a0da412d82b70d8a0b6401240e789120a340ad83d901d2026c1928303090e08ac108820f092a1c2c02e805300b20b642ad800901ce1072029c0ef004a048402940e788c605641d984c680bb039c076805d00a60092189c14904f103a624a823303960e3c1c38381071a03a4244848706020c4c362843103ba1a7c12dc49507b610cc21184ed097e096c25e4431839603a4182838f0136151a074c495039603a43c7876f086101ce0e5820f00e51e3e1c7869e8f1b1c240a4815b04ed1c9e25387268f1712a41b94779858612a414883cd091d1d8e0e581e304220da2073c3050606039a3aec29507fa0fa2079c0f30eb91bf6381857c883709043ab428588761de20e0c2850d89063620d814d050e1bf2038c07103820632399c41909161b8237cc76b0df119fe24f87628297052c399800b0006003417945418a82099a2adc49504a619fa12dc259074106be0d7825a860f0c1c1cf855a8887182422184350d3916ee0dd84050b751da626f83a08ebf090431b46c5859600443b044ab893e12ac324467f89c6130425f839d0ebd17ee0e582110bf50d0e1a186c48cfb0a1c20c815107b219f423f848507821dd2141c0a9068619fa010c021063a0a0c3b4467f8cfe145a2adc33d00f60dca17ac4650ab60bd237cc43f07a90cde366815d066e1be23c4c0210e591e1e04e809100291c861df87208ee30a1c20c86e10ee219f204ac28d012904360dc810c812b02541924023804609d2281c1b90a051e1604e80910aed1dde049815b03c51d8600480130bb515861a2856085c30824170425d83aa0972017c217005d136e24c877685c3135c3b04075800601d20c2c2470309062e26d818a8173075c05c402d805a0b82391c3650e451df6108877c8be313642f8473f881e1cfa2bfc3850afd074e24a81d282b312440ac477389221dca21bc445086d111e21e84468b73072c2dc4783880a0622136c46d08de0b4416f410d821a09b20e0c1c100c5171e2e380c68bdb126c2f6473b884a0f22269c449053d134626884d282d704c40b542698082062206ec4d1048e09a205cc0b901ba01fa2aec16d0319156610086368a77054439d414f8d6e18ca0a2c14f0c0a05540a2853a8a1f05242ac40298052143a23dc44108f513fe27f855c8ef30efc1eb474d850e1c243a683208ee3025417f472583a2022c0f1452b877e1dc2018c3030e4900be04b802f00620c1429546eb842e00bc018452b83c605443bc4413882614aa2c9c14b0c4914ae1de86ea89a707fc125852a866f0cdc25d418589a60612241c16907fe0f9a013c483091a164c0f44017802e009a337c1490cdd15fe1bf857e8c7318e4116865c83db00a401581ec8d970734365478184761a7a39dc15b029214ea368c1cb042600bc3be8030805f012c022802f012e078c0a081510da20b52018c09701a6078c39d803102821ccc13a83208eff15d41f3477d811602c4069477b80960a1c20c82ba8327064c09e46c7850e105415c46b7845a08a4317406f893602dc023c0d301a201bc02346b3882a1b1a331c48d0d6617f2096c12d07d1053e0a0814f02a2154a2b0c2950ac1162e14a82aa823f09e42c540cf8092047c067417982f213ca139c2730cc60e541944699887a10541eb46278d3208e431346038c061aa22a3c1e30d3e05240ad857c8a07140c0cb42e185c2151a2d1c6b7093906160c285a30b891de60f1814f05a91dde107817303960f140a0825c8eeb024404e85da8dff135c35246e988760f6a2f8c4090be10cee14686fe816b02d43744159894e0cea091c28d02b20f6a08dc1230236018a203c4a90ed5062e0dd840680eb011400d80d300ea007c0c5477388c60f0c1fb477188720f6a3b7c4a70b390ace18f82b3064515fe1c5857e886310bc218476d8612123a359c1d70d6515fe0088009002615fa3b5c28d05161da61658011002609d23b3c38b08921b923b2c3c1091d0956145844d07b9074e0e982548ec306ec3b0476389ba113a3b0c4050dc51d7e23080628ebb03d4063473f877a05341ec46e788be0fba306c60d08be07bc1f8462189120c4c1ed45f386021d72261c6210e7d002631080088023188400840138c42004a03ac62100e9094e31084c28387188412941198c42070a023c621008d018e3108062810b) (q (ReplayFast.packedGroup 6 0x186c14d42bb8996080c335401f8cae128c25084850ed60aec25084a30ed6121c00f82c107160c8c0a48091023d007e25184a1090e007c004838b06450b0625184a102ae0a7a15dc4ad07b50ae60a886d8849f10f4340412985f604a41dc422b82a21c92106c20d07e90666180819904b2093a0adc36b06de0c72026c2fd06c2102c143838f05820aec15c815102b6025c026402180420adc115443d8472187a074c34701d110060d985028453100411442c385861be2010c36100410ade1b082b68867105c2c143a5874a13aa1b3c3a506cd0e461d2839086d30e941b44431874a13b2172c3a505c90ba61d282e887430e941d043b98772189a1dbc3b70c4d0ed61da862687770eec3134125824a189a094c1290c4d047608e8626872f0e5c313437d86fa189a1bdc37b0c4d049e093862686ab0d54313435d86ba189a1adc35b0c4d0bee17d862685f30be431343af875e189a1cec39d0c4d0e661cc862687370e6c31343b18762189a17bc2f70c4d0e0e1c1862687130e24313442f89c6189a1c3c3870c4d0d8e1b18626870b0e14313442b89ce189a213c4df0c4d108e2728626883b13a4313436186c2189a209c4390ded0f1622483c4856f121c25084a300410a6619b8299056d10461f5869703d50fb61a2875282ef0fb40bb4115850e0d9408a440f867213020c9c1d70e9106060e5820f03c5046e0c0819308fa046c239826e85bb0d94160424f85ba1daa10dc3c104350176127825900b9103612c848e8817102c04882c087eb10242f440f1892a03c21e3c43d078d0a4610881cb0eed09ae1ac806e84930a4425e41b7836e092413543df87821b4a010c57f004107d623f813903e904ce1b2813287ab0e0418881d5091d0416122810504cd0d0e21c86e48357025c0d541fb86020cdc247400d83f60032077c1fb01dd04ce0fd813280e307ec03842ff83f619f2163c1fb0ec10b160fd8788858307ec1fa427b83f61cd208dc1fb023509e60fd8774817b07ec05e427583f61af2070c1fb01c109460fd8274843707ec13d41ef83f60b120e1c1fb058d065e0fd8278823f07ec160411983f6070a08bc1fb023104560fd82fe80c707ec031408f83f615cc2dc84950bb50166060857d0416016408a808f07bd04562a781ef04360f540fd82c70ad215fc08b84d9085e0dd424f80c100b209e413b81150ac6124c2ed85b904821d0c2a0853d0726065a08ac1fb04360b1c2b4857f09b210bc0608059081a094424a859b0ae6150c3a1408f83f615f42b484cf0b3215c42cd854304f209ec16082c5058e103c047811f0afe10bc08b864d068617241258563022a15cc24d86ca811f07ec2a182c1058a0b1c047440f83f615a4267854305820b141638375023e023e04785550b921d3a206c1fb0ad2082c13c827b058e1b2c2de82510b22166c0ae86cd0a86106c2dc85db093e153c26785c50b9215fc2aa809b023d09460fd856904160b1c1ef854f07aa15fc26c825087bf133c12841ef83f60b0416282c703de04521eac1fb0b7a127c13c82c1058a0b1c11a856b0ad21cb408f833f0102023c2aa810907aa076c3b0425184a212721eac20b092a124c2b98563083602a4293425183f60fe413a82c504f615f42a983d907aa1824202853a80b307ec13a8279067e169402c856883271184128847c81e30f7c078416b832605aa0ccc19902d5102e3c6816a815b02b40b5405d80ba05aa203c3df0e750fde39b816a87eb1d340b543f3882605aa1f8c4db02d505660ac816a87df1dcc0b543ed8c1a05aa1e6c73f02d5007600e816a87931c7c0b54281850205aa0bbc17702d50f1e31f816a878b172c0b543c3885605aa1dec3df08e90ece38a816a871f1c240b5416f82de05aa0bac17502d50a6614c816a871b118c0b54381878a05aa0b9c17302d50ce6248816a866f125c0b54313881e05aa188c49902d50bf6206816a85d710440b5417b87be05ea16cc3f102d50b2e1f7816a856f0fcc0b5429d87da05aa148c45f02d504d61ef813484d30f7c1e4425b878605aa12cc3bd02d500d61ef803484af0f7c233425387be0a72127c40b02d508ce1ef841c845710d425a4229808214ca111c157077e1ba20fdc5d1047216da0f7c22905e506d61b2877a82a701140a941ab86020d6418f41a989ba1b920d1c1d10db5067e03d8334832f0574358418188fe1cba06dc0db043d05e61918595052105ae35182390c5503c610881cb001e02c40bc81f680d7090410085430a620724132826703ce0874078819f00d606041fa816a813302640cb419b89861982074c29501d10666248872683270ef42fc4143836a06f427740b3861202cc19c413d894e1cc425f41338ee210643bd8703028609da090c489078e008207fc2cb00260024008827504f20c72077c24d066d03b6200826881d302a419640e7839214c40f3821d02be064a06fc1cb041e1bd2056c42b02b204cc042c22303520662030c24f043a068c25c405d89221b9a02cc385063900b61958329015a00b2019c41708f5009614682f2804709042ea400b82920bca001c09b0396000c0f18495006603a40058323060a1e04006c15b0625002e24a81cb000600cc04d81e301d21e040a483cd00460c1402940038476084410781fd01d2125411981cb01361a7c11b822b00060f040a4800b00a6121c180830300b2) (ReplayFast.packedGroup 6 0xe141c5837f09b20a7c250808507fe12742cd85990a8615c41d4839301c602cc31840e38942072c24a848f085212c425e40cb891212042438305032e09e41448325096602de1ed804a81630cfc1a78349070a189418082c48147185c31180630c5e00142eb80a3067e0d3c1a483850c4a0c040ef831e8147185c31180630bae072c31785e70212022430280a30602126c170862d016e02c428f848f078218a205bc17507020bac14c40b1899e082c1ff80b6814704ac311862501460e3c31440a38c4618bc2f3861700c6022430285d704160ffc05d8631093e028c058828f0b32127426484d909ae177423240a38c5e188c30b80630112179c05d86310c0a0ffc00285d7093e042410586190b6a08b40ef82e10c2a18b426e80cb09b21bb424e81b30372166c05185430bea041c041829c81970e141b0846509ee110a05dc60507fe175c30b820b099e02de24e859b0a8602ce2e480928163042401c40ad893a023e2cd8543011e024e1168614811f133c10585c90bc1001631180890c0a175c0e5823b0bd60424002808f03c608b404e805901260424170862d015a1a6431440ad8782012a049c33f069e0d241c282b70c4a0c0424d848f03ea0484071839705cd023e31180890396175c11d85eb021200143378628800b1814182809103c6001414383d106420c8c19f838b05c20a7c31683bf082a104a044c08901170ae40c040898bae024404e805903c2012c026c3c1031d00d617c8361009a00d4363406386ca1b44317800b8c0a08240e58097042209ac31281e3045a179c03186150c620614025805700150216042838b06fe0a7c12d83b8810b0f54162407f8872134a03ac4b500ea0df41c4829e80eb12cc25082c9067205641c683c3097a0404042813b001e0ecc09b83ef066204941c2830c80e70c1400181cb092a127c116848f026a0b2421480e5034607cc05d813d0ed2131a037c23900de18142f3862d02220b82037c4af099205440b58239045a08042f386150c5a1d0c1fd85a2808f127c24a8239039608440f181e502a20a440a4808f01e202c412c81f7008e0ee41658085060a0c2c03780730786109c00883c506cd01ce03786e5015a00441e28367071101be22484390021018e24a82110396025c0f1804b02ae002c31780f1060a007c206400b8522055c005404b8d3e08e431440498412135c2dd40478422072c023401b823e02dc24d801b06be0124129817309e5012608f80490112075c109861b02e2022c03f4049823e02dc24d801b06b2084c36f80730ad1006e109811f093602dc36f804b003617f405981968037012c08f82130092006c24d80b700de032c36f877d04ed012e109811f0092024c03740498112047c05b821303e201d4331401b8112047c05b821301aa006c02580490cc617b40b8817300c60404129871c811317ec08f407f842601bc1ae80b70612022403f82f101f60dc417481d301c9047e10981cb023e1a1c04b859303c5047e06f80970d0901ce049807281af049c1b180d681ff070c0f7811f072203fa092c36b0741047626586a8821f0d54180849308b503ae092811d00c502e6182819681570e64221405587f2007c304805507ae0f7439c83fd09160efc0e08678810f133c35386ff0992147c12f833900da06bc25e406d8992133c28f840f0d4d01ae0af83f908a60f8419b81c480cf0d8c1db40658bce180202bc363070a19da000c019000209341258633044a197202ac25907ad00b617e81be80330004126801880030e541a084cd064e00040fe82010406081401680350de216ac2b085050656027c02a806500ae102c3294065846a181a02bc057046a176202bc0570cea012c36a4057836a08d432740558d3e1a2c30885e5036a19ea016c0010402080c10281fd072a0d0426686f10b561414194829300aa18442f2868b0d3e00b412c8313045605bc37e4055846a196430385d90ca60964189822b02a2025c38180b90ad5006611686328003133414180190b220d0437885ad0a62079c0af849d00020e542d5850506520a4c1f1802d0a6207b42668239046a08b4319806b0c2d00b630885e50d161a7c1e48217012e0544367402b84761a9200cc4cd0e0d00060b0816502d2057c01584cd04060a0c1ca8341064e0fe4202840902fe060c37885ad0b5616a436681c90a0a15c4139832b015600b41948293052e0b642a684530a6a142c000805704e201b402a8377010e006403280670755015629c85230a8a015415f406d8ada01b41d3405586f2015422c80eb043e065415e842080af0bb41678057074e043c169808708b10b2e0e8876c838b0964165418f88321b820bdc2410e21054e1fe85e8819f0fe40c740b9839e078a022c151042e001c02281530522063c0e2817a811302c404480cf0172018a115c217045511961c284b488c71ad407640b5839602d222fc54b0b09116e1cd8332822f045c23c443f872e0ed221ec01f089d102e11a868a8803124c1cd84c087eb025c10a80d085d30dc417443bb86060dec35543b983960c442474249867209221a1c3430d890dbe14a85b0853b13c417d424f88a60a72035c24f00d5050e127814285eb093c17a431d849e1002014c24f0051028e12780a2857f093c15f405b849e016a17ec24f08c90bee127845a8143093c05042f785ee0eea160c3f702e6)))) (q (q (ReplayFast.packedGroup 6 0xc30980070c5218bc12082010a7a05740f4809f034e00640018613000e0094314800d0402090429e815d03d2027c0d3821f0c46036401481a30c0a19bc024838f00c6187200cc07f0872087c31180d903460dfc00c866f071e1872012c00d0006184c0038241040214f40ae81e702be1b340d3862d004a013c0238630809f199c030821d083e04c404c404780ba18a2012c62d0c5e132426c84cf0a3e18c41248399088601d2006c62f001a132426c84d7099e147c2ee84650c450036001861304820804003853d02ba1754302862f03d2027c29f86c9034e087c314862301b20ae40d1800d07f6127419f80630c3a1ccc17f400d8c5218b42ee800d07be0092003c62f0006184c1008007007e1782003c007070a188a003c0070c5a10ac21e8628800f188c00381bb0c0a135c0018613048208042f386af0bae025c02b83630e1a1baa003c62f008e133c31880070c45011e00182650c25001e0018613048208042f0803f04ca098c1c2842709ae040c084800700ce175a01fc4d90e8500ee01d803f0141006600c8628805f0c041aa831f058a013c0e784850a3e09340f080e68033000c30980190bae00bc037861500f218c412680470c4a0c040028323099a000c30982050c5e014c2cd8543013617ac2e4808880f3000c309806f0c2a00bc00c85d7040a18bc33f82350c5a185c26b824100a616442cd815d0a86145c35786250bd60c043824073884e1d9a037c22d0c5d00be3b5862f00de00bc31880930032175c03980530b3600642eb80030c2609340238625066e0c0c10282a10392087c06c807d05ce16441978397099a03ba037c02f0c620c0c13e80190bae018c317801f045a185403780738992132c21e862c80df000c309824d008e1894102861900a616442cc815d034e1b3428081e90e7a12e425d809f00d606941c98373067a036414982210df60aac098803b0141014e0018613040a17a4106840307fa18141f9862c808f000c30982050a2e05742c8862f00e618b420184cb0bd100be181828d0032175c03184a9008e0c6c029806f091e01e4017406f86060f0416240538006184c19c84930c4a02a414a807d065a1642023c28d0032175c27b806f00a60ce403e80470b2101f61fe80030c2608142f484c90c5e10f411a862d09ae185a029c0030c2600642eb84f706aa189405484a906060e641b98063011e0bcc070807d0c2a014c042825901470dbc297408f8782073c02940858006184c3ab841b047e185c21184c080df12a4181828d000600641508369073e124c1b9830704a6066403e802f839e0bca00cc62f0c52006404b83d1064601fc24483050cde0f6a00cc629003e021431681ab0c4a018c15080030c26025c037863100320d8c018831f00fe123425a841d0c2e092c024802f0c0901be04b808f0c52021403180030c260c0c03f86e500de109a047c62904fa02143168403054206ac14d862500c6000c309831f06c60bbc26a808f0b32165c28084f905520a5419c80a30dca01be270806f0c2d028e21683cf0796093c235408f8006184c24e8201011308d430b408583561894317862900e7000c309843d0cfe10ac000863080c70d2c03183850c5d018e1a2862506a206ac2eb40478006184c1aa83630c4a03a42eb4029857205aa006c2b90add000e31782350005002e0ea8764800f127c0558464800b0d5439440038c5e000c00f86288007001430e86230c2e000c1808625068a003c302800b0bae001c3148305047600342f583c702120b843164007800e18a2007c301060a12040e5820f0296078c04b866504f1001e002861d0c46000c1808625068a0c0c18284890c2e08ec006807f0bd60f6c1eb8621062a12d406f800b0466137405d40038c2e188c002861d000618c4267800706220ff400785d70416023c2f440078c2e188c00385d7001f025c045800a800f188c30b8005000618c400386170416001430e8351099e0ff405640078396018a001c1cb092a018c24a81cb0006175c10880970016011c05a81e302fa05140398192800718741fe80290c4a0d140e58495091e000c2f580c10416042400784d906d212742cd859909fa15c40428007078203dc16a86050102042a042c495039609e4162803106ea0e2c1d4829f0726038a007c1cb092a123c1c2842708ca003c13c840707960c8a007c1cb001e001c1e08139017e077c0bc4029892a187404282530a32175c014835508b500a600185eb02120d4410583fd092a072c26c849d0b3613f4014808104f20d342fa8605013e083c36f402984160d441fe84d9093a166c19380030bd6072c01480890c0a051410780df032201cc30d4089827e148427e80030bd604241a8820b092a072c02080c7030e027c0af81dd03f100a6105835109b212742cd84fd0a8604240f281810c0a042c020810d0dda099c04180c701e606cc014408583961254031c40d0c51001630b862300c618bc00281dd0c2e188c031862f000a022430285d70416179c08480a3016202141b083570c4a032c1168615030a0b84318862d01660c0c1878443035102ce0e5849f04f213743028085016606a433f8435091e0c8c1598269056a05da065c6230c2e018c2eb862f0112028c05885e70622125405dc0bb0c6102ce1c5837f062e0a7c295804a810b02c40e585e70212082c06582c506ea) (q (ReplayFast.packedGroup 6 0x1274012833f069e08341a480210196007c32e868b00e609040dd83870d72042407c40218cb21a7c34380210cea1a3c268805c804b080c1ff802d093a00c401e8025046a1792012c25f04060ffc24e8007069e08341a480cb08aa007c345867b0d2601cc354800d070600a432f84a7004900c619f8031006e00f611a869e806f049c0b483ff0406085411a868b012e0fd406b8275013e00dc09f868280630cfc1a58341046a028a016c5910092080c0ae8023007900a62df84230cb9001e0b48203005201a403b807d000e008c39e85bf0d51001e034802900620ec4003807d014200b400b86410d1a092c1128652802f025c00b403180d2132402b80a100ee00b4014800706ba0c9c060816907fe080c0f284830aea164424e863303d6169c04f80f5066a094c15080a306a610ac2b3809b028600c203ec069005a00a4003835d02d20ffc101839b084e1d0403e40698052001c034839b005a0d740b483ff040601f4243840100ee131203ec4930dba0ccc04f8293082101a6034807d016202841258638816301f4325822d0d5101f6034820300fa01dc2ea407d84821bca034c077005a08540148127000e0d740b483ff0406028402b823f04de06c40c480370c160352018c07d0311001e018800709ae0292003c03102d20ffc1018057000e02c40c4400780ae00c4014802d018205a41ff8203016601f42c885970aea13e41f5806908de0a8c00384ff04d901f602b8029005a03040b483ff0406127435685750b0e01a4236846f05a20a9c03e40b3806202c60dd80a580c201fe024865c80fb0b7c27f800680d306f4034403589121c8c08a403180621a9401a803d80c2197201ac68b0d2600a41ff8203007a1a7c01a867b052a1a6a01ec02d012e00a401e823f0496090435484ab00fa0dec1c1865f08ba11f41ce83af000610dc08b407d86c60c7c27b8481097e1174230865f01d60bda01ec029085e028412586a8806300a4016803d046a196c3448363070a025c2d7803100fa17bc12580a080fb110c25a403d80fa00a4215816907fe080c35685250af60e14298843d0baa1cf4125803c80fb01fc014842b0a3e1194292403d8cb201f4322402f8336000a014c077005e00f41a0834b067e00b40b4820303d6027c05180bb005208d432a402982fa00a411a865280530c0419d80970abe193c10a802881471a7c349867b0ea21a2a050c07704061752017c20300ee175403b803d068200b40b482030496090431981eb013e02c4349869f0d521a2c04b802e813708b4352407787fe14b427a86ac80e71a4c33d85f30d1501861188002807b034402b802d02d20ffc101849d0d5a132426c84d5099a15ec2bc85310a0a17540f5823f013e02fc0b4820300920ffc352865d0d161aa410a8097005e1a4c08d839307da19ec1b282870d66056c223402f86b20c0424986c10abe094a016c16907fe080c0f28093005e01dc039834f00ae0344292849d0d5a132426c84d5099a15ec2bc84fd0a6214042d385d503d608fc01680490d261a94354867b060217cc2498357082a157c1b680910136111c2878060805b02940b481e501da08a40d0813f008205f40018759005a00f4157808104fa0f6c245821880ef05a41ff8203016a0f9a039c09301660d4403b802f0186007e292801f067e0e14069859f01420a1c00680a30d2a1c3c246842700e60d0a069c3850be6094c08785a109a20aec32782270c79030e04980b306a200bc0b483ff04061a4c33d868b050e00342f983830cbe030c2bd86ac81870efc298852103d6030c0c3813f0dd2000a059c07702d20ffc10180490d26034424e8525023a1ab41808355073615ec36e85310c15028626882bb0caa089c3214077805e024c101817d03ca015c29280b3054208a4129813f01a60e1400f80a10d2208cc1808355002e01dc39c8443072e067c17340d3805e149405982a104a60ffc0b482030d26043c35486ad0af614c439e814e80af0ffc02b851a81970d4429280b381960e1400f80a10165032e33d86930d4a1054143800d0be61c041c1865e81671a442f98678805f024c06580d301661644017833f06a20d24010c69d0d3e1a1c33a868f08560e141808020805f05a41ff8203093a132434f86ad0d0e15ec05a83850a621a3c11685d506aa18cc126802f00bb017435040d387fe080c1a780d1093a1a7c26c80ba81a305a41ff80d0819705a41ff820301960d3c26a849d01a31dfc2c840cb87fe080c05f84d109ae032c2f4849d0d3e1a1c3508675067e0d2402e868e8197015c2c840bf8d3e02ee11a8658816b15ec2988754816715d424140b1845e000a056c5f10b12062a055c1550005028e1b086aa814310ac22740998446000a049c0490bc9023e28b80a9014502262d8852e810b1104001407f888a000a03ec2270d3d01e60ab800280eb051c001406f8abe16cc246830506060b6c163406780260024008827680c705340014061813a0c6407f402185f210fc010405d870a1ca4249839b084e1afc15883b4803b0b040b9801c80af15d435640538366059c23185d2809f0c04027405186aa1afa027c35501dd012611c8002808f112c001402981a20144069402586b60e6c20081290231000e001862e80330a2404e832080070224001862e802f0c041aa831e801b0d841dd4007802e1e0a001c093001a) (ReplayFast.packedGroup 6 0x94025406780ce012a037c06f009500be017804a800b001402540038006012a03cc079009500a6014804a810b0264025401b8036012a022c04500950036006804a80f708ac02540758b66012a019c033009500f601e804a806f00dc02540318062012a031c2ff0095017604a804a80af1dac025404f8eb2012a026c3d90095005600a804a80770a2c025402d882e012a013c2870095004601686370bca00ec02b86110cf6018432e8055009e02fc026808500960d8c02a86ff0d4a015c33d803b0c22096435b8027013e076403a81fb0021013632e86a50dfe10c41a580ad08a6012c04b8079009a01d2027c65d0dfe1a942f2803b0c22015c33d824b00ba092c0dd82030cf61adc324826500ea14f41a2804f0d2501761a5807480ab015402540578096025c16e403b809601e404b825906261c0c10b8057045602d40f1402d80c2012c32e80190c6e0814060805500f2002c37f86a5071e042403180870cf612742cd854309fa06dc01d86b700ba1924059802c803f012c2c6801e805b012c03c80bf04b20c4c3818057005a00f403680bd0606160403d82508177012c03c838e80fb01f431b405980b215aa03ec64902ba1794102824d009e01f2003c0070c9102d60e78250815f082c04940ab8cba136431b8743029d021604b8363017600242d7407780a601dc0c0408180820d1c2e380ec80a3107c13f400987060022026c23f018612943a5809e80430ae40e5820f030201640b68051009a00843a280fc806b00d434f406b8cf608fc345806b0d6e027a035c06b08fe1944025406b841e17dc02c808a80d30ae435b809f00a6083c0c085f700b1011e05784f1052a058c0968186804b10541438024807f00e428a849c803f07442e04019891a149406081cf03a201ac00c80810396082c0e6848b0156012c1468069003e011c1ec80850eb60dec1fc86ff093a192431b859b0a8600fa04fc75f0c91006619f8019010d02060e7852500b203040e8806b0b1a012a031c4030cf60fec20286110d3e018c345403b8102016406480c5025600ea028c1410ab9005e024869f0a4a0d8c0134013813e02d40284011868a1a4a004c37b06c6025c00480130022065c00b40d5810a012a069c5590cb901b603685c281a30a541a382aa81970e4c06540cf896e0e92066c4b704ad032e2608602818712fc30140bf8672180a05ec4a90c0502ee2538602816b124c3014053892a180a00ec20700a5006e00d801c80eb08242dd400386ca000a014c075005100fe100803e808b105c02240b3899e1722011c1ff004500ce0078032810f0d4435d4035806a021a00dc01b07ee0c9c14d40b1848a036a051c1b30486098a00fc5250182007c03440a1859a0bd200fc015003e01b2047c42f0c05019e0068361050e0be420a86c70e02019c1618489011d027e1cd860281370c0c1b1837b063d023e1c183d280cb0124308402f850e0034017400b80160192046c14503c5018e031838e810f0a1c099808d060a1b0a03ec5e50a2e1a4a03dc1cf0ec901de07b8059812e024404e80590f0901ce0d98746805f01d4017402b80561842038c0010c1d01b6009806c80df105c390404780f2011c1ed406d80220024035402b8c6e00ac2f2406b80b215da015c693035a19ea014c02b07ad000e014800280d3048c001405d8432000a02bc3cd000501561408002806700cc001404d80e2000a01ec285000500de219800280630634001402d84aa000a015c4c30005009e05e8002804b19c40014021833a000a00fc43b000500562268002801f071c001400b846e000a000c6a5045a0184000400582a209d2000c69d0d12196c0a8800509b2191c01585ff0002002c31a820104821d0c29e853f02ba1b240f481e7013e057c00785e3042e08ac17180970cf2078c13a834b002a0334067849c801f00ac2ff800b0c6a136410087430a7e1b2429e81a704820544088834f02f61274352869100aa087c1cf80d905cd002e24a800b093e1a92000c65b02a20014323802b0bfe1a9c0008635041e06043c3809702da0f0412e85e30936082c0c286908003091c26c802b0bfe080400087430d2214f429f815d034e1b3436481e903ce087c25d84b9013e03641c9806b0346127419f834f004e1bac2f140058cb600ac2ff8647000a085c10785e30c6a042434486a5070a003a00ac1cf03b61c6400a40058d12007c2f1800504721a9200fc363012e09ec18f83850d49001632d802b0bfe0424323823d070a001431a800f801e1a9c2f7869d070a1b9432386350482082c06086090732003417383030cf201ec1a8801f0d2205ec047806d01f6021a00fc3550db9003e120802b0bfe042410584cf0d3a1abc0bd853d0d2217cc0274005805608f4060801f03960e1435385ef093e1254372800f091e109400584510b2a0b5c3c380050cc9002e00780df00161e1a00fc65b005617fc1058647096e133c12386af0a7e1b2400f878703c20fc434e804d02a619e200fc0df0d39005e1288320800f001c0b483ff040600b424e833f004a007c024865d0d3e173c3458023048214a4296815d0006141c27d84f50a7a0fa41498021005219ec1a282a50d260eb40c38017021e0e1c35480f908ae041410e812f063900a60ab8097050e00d42c782230e5601bc1ed4021867e0d2c1a080a2803f024c1ff8203005a))) (q (ReplayFast.packedGroup 5 0x1bbc11980290171002e024800a800b085c002400b8002018400580970cba044400c8611002a00d415c808b042e19ec06981e307460dd400f401980c20004008865d09b20164003c6b7000e18da00ac00d0c21003e000836500e90036008800100e201ec02282b90036085c025808d016a0132000c001015e0292000c52501260044052800b0212003c0008049001a094c01680130cf61a4c1fe8295002a184402086b70c920b8400c80210a7a14fc289851d0a1200e403980d1055a0b34021845f0049006600880a5001e002c0848001001a00b4024867b0b9e094c0098693002a184401586b70c92007417086a5011e013c029804107fa01e411f82610032155c2b280d104fa02dc1f684850195008600880a50016042402480150c22003c006800104a6004c35b8649014600b4170867b00820ff434985cf04c606e401080a70162031c147853680430044020829505f6016c2a48585004a14442a880390041009600881a70aea009410e401d80220b84020829507fa17a4371801d0b3616640dc85430a02041c06880a1055900560088049001e003433d800104a6004c3498295005a01e405280770d6e0052012c05107c9006600880190a8613f42908263047e0202010c0d1055a0b3402140158c6e027c02a400f8126004405284d90092002c007867b07fa17a42cd854302220004133823f00d2018400880a509b20ff42f4859b0a86044413386d70342148427e85910aea19b42e7834f0c2202ac0208717022600fc0f280f3018e020c17d850d008d003e024800b014a0d3c08882a1004a1a9400880a509b20fec24e859b0a860b84133806b0c2100360308079004e00341b0802f010a015c339801480030044005800f012602940848001009200c430881bb01ba0082018c0490d4900060088093014a133c10580190a4a003c00083fb0062127419f8063010d00c600880490b221b342e680218d6e1922007c5250022024c0078067010e029410584cf00420ef424e859b0a86024c10580310015008600880a5099e024c105800f00ce021c23486bb07fa12742c8801b0092008435b807c801f024c052800f041613340058025009219ec308820d0b36150c018c0b3029d003e0308049019e0044234801b01aa00cc01b82b9001e00c401d806f08ee0b9402f80cc80ab02a40448756805b0044129859f0026021c2ef401180921a2c00880490cd900460248010803700b400040118022018402a86a50176006c03c806d012e1d2a036c6110cba1794005808702120b8202cc09700f21d2a00dc311041e006a02bc09d00b1005602b806d002a02da02cc09100b1012e10d804a804b) (q (ReplayFast.packedGroup 2 0x11a404b800b000601e40078233007a0022002c001012e002c1b18004800f01240308011001a002c03f86a500ce094c35d800700261a4c000801100b21adc31b863302d2008c34b875c800f01840088001001601fc00684cf002e0844003400d8002025c0068064801f0004008800b01360d8c007805d063e) (ReplayFast.packedGroup 0 0xa4a00440008005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 5 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h58 h60 h90 h94
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u60 Z1401 60),Z2657,(R Z3978 u62 62)⟩,⟨Z440,(R (R Z1737 u42 42) u50 50),(R u121 Z2937 121),(R Z4128 u62 62)⟩,⟨(R u71 Z751 71),(R u121 Z2093 121),Z3382,(R u71 Z751 71)⟩,⟨Z977,Z2362,Z3820,Z977⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1473 u25 25) u61 61),(R (R Z2722 u49 49) u61 61),(R Z4007 u22 22)⟩,⟨Z496,Z1818,(R u121 Z3136 121),(R Z4157 u50 50)⟩,⟨Z799,(R Z2167 u122 122),Z3515,Z799⟩,⟨(R u7 Z1137 7),Z2430,Z3875,(R u7 Z1137 7)⟩⟩,⟨⟨Z161,Z1554,Z2792,(R Z4056 u42 42)⟩,⟨Z546,(R u101 Z1890 101),Z3260,Z546⟩,⟨(R u90 Z892 90),(R u60 Z2229 60),Z3618,(R u90 Z892 90)⟩,⟨Z1209,(R u121 Z2523 121),Z3914,Z1209⟩⟩,⟨⟨(R u71 Z330 71),Z1615,Z2841,(R Z4086 u42 42)⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),Z3294,Z644⟩,⟨Z919,Z2260,Z3719,Z919⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2601,Z3952,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u60 Z1412 60),(R u60 Z2667 60),Z3986⟩,⟨Z467,Z1753,(R u121 Z2942 121),(R Z4136 u42 42)⟩,⟨Z770,(R u121 Z2106 121),Z3388,Z770⟩,⟨Z995,Z2369,Z3828,Z995⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 (R u90 Z1531 90) 94),(R u101 Z2738 101),(R (R Z4011 u22 22) u50 50)⟩,⟨Z503,Z1839,(R u121 Z3143 121),(R Z4167 u62 62)⟩,⟨Z804,(R (R Z2191 u41 41) u59 59),Z3574,Z804⟩,⟨(R u71 Z1169 71),Z2458,Z3884,(R u71 Z1169 71)⟩⟩,⟨⟨Z184,Z1558,Z2796,(R Z4063 u62 62)⟩,⟨Z572,(R u101 Z1901 101),Z3264,Z572⟩,⟨(R u90 Z899 90),(R u60 Z2233 60),Z3635,(R u90 Z899 90)⟩,⟨Z1224,Z2537,Z3926,Z1224⟩⟩,⟨⟨(R u7 Z341 7),(R Z1630 u30 30),Z2859,(R Z4092 u50 50)⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3306,Z652⟩,⟨Z926,(R Z2274 u124 124),Z3743,Z926⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R Z2618 u49 49) u59 59),Z3960,(R (R Z1364 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1423 90),Z2679,(R Z3997 u62 62)⟩,⟨(R u90 Z476 90),Z1761,(R u121 Z3036 121),Z4143⟩,⟨Z774,Z2145,Z3432,Z774⟩,⟨Z1022,Z2379,Z3858,Z1022⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 (R u90 Z1537 90) 94),(R (R (R Z2779 u22 22) u50 50) u62 62),(R Z4016 u22 22)⟩,⟨Z522,Z1845,(R u94 Z3200 94),Z522⟩,⟨(R u1 Z823 1),Z2207,Z3579,(R u1 Z823 1)⟩,⟨Z1182,Z2464,Z3898,Z1182⟩⟩,⟨⟨Z190,Z1588,Z2802,Z4069⟩,⟨Z595,(R u37 Z1908 37),Z3273,Z595⟩,⟨(R u90 Z905 90),(R u60 Z2243 60),Z3652,(R u90 Z905 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2583,(R Z3936 u62 62),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1666 1) 37),Z2886,Z4102⟩,⟨(R u7 Z707 7),Z2029,Z3321,(R u7 Z707 7)⟩,⟨Z948,(R u101 Z2317 101),Z3762,Z948⟩,⟨Z1378,Z2643,Z3968,Z1378⟩⟩⟩,⟨⟨⟨Z61,(R Z1445 u124 124),Z2689,(R Z4003 u22 22)⟩,⟨(R u90 Z483 90),Z1799,(R u121 Z3040 121),(R Z4151 u62 62)⟩,⟨Z788,Z2156,Z3501,Z788⟩,⟨(R Z1070 u69 69),Z2411,Z3863,(R Z1070 u69 69)⟩⟩,⟨⟨Z155,(R u94 (R u90 Z1544 90) 94),Z2784,Z4050⟩,⟨Z531,Z1865,(R (R Z3233 u59 59) u61 61),Z531⟩,⟨(R u65 Z853 65),Z2220,Z3596,(R u65 Z853 65)⟩,⟨Z1199,Z2486,Z3905,Z1199⟩⟩,⟨⟨Z284,Z1598,Z2829,(R Z4073 u50 50)⟩,⟨Z599,(R u101 Z1938 101),(R u60 Z3283 60),Z599⟩,⟨Z909,Z2253,Z3663,Z909⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z2591 u122 122),Z3945,(R u94 (R u90 Z1315 90) 94)⟩⟩,⟨⟨(R u65 Z421 65),(R u101 (R u65 Z1703 65) 101),Z2909,Z4110⟩,⟨(R u71 Z742 71),Z2054,Z3334,(R u71 Z742 71)⟩,⟨Z966,(R (R Z2354 u42 42) u62 62),Z3791,Z966⟩,⟨Z1391,Z2647,Z3973,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z1403 60),(R u60 Z2664 60),Z3979⟩,⟨Z441,Z1749,(R u121 Z2938 121),(R Z4129 u62 62)⟩,⟨Z758,(R u121 Z2096 121),Z3384,Z758⟩,⟨Z980,Z2366,Z3823,Z980⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1475 94),(R u101 Z2729 101),(R (R Z4008 u22 22) u42 42)⟩,⟨Z497,Z1825,(R u121 Z3137 121),(R Z4160 u62 62)⟩,⟨Z801,(R Z2168 u122 122),Z3519,Z801⟩,⟨(R u7 Z1145 7),Z2432,Z3880,(R u7 Z1145 7)⟩⟩,⟨⟨Z163,Z1555,Z2793,Z4057⟩,⟨Z555,(R u101 Z1891 101),Z3261,Z555⟩,⟨Z894,Z2230,Z3619,Z894⟩,⟨Z1212,(R u121 Z2525 121),Z3920,Z1212⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1627 u30 30),Z2843,Z4087⟩,⟨(R Z646 u69 69),(R u37 (R u7 Z1974 7) 37),Z3298,(R Z646 u69 69)⟩,⟨Z921,Z2262,Z3722,Z921⟩,⟨(R (R u90 Z1338 90) u122 122),Z2604,Z3956,(R (R u90 Z1338 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u60 Z1413 60),Z2674,Z3987⟩,⟨(R u90 Z469 90),Z1755,(R u121 Z2943 121),(R (R Z4138 u42 42) u62 62)⟩,⟨Z771,(R u121 Z2109 121),Z3413,Z771⟩,⟨Z1017,Z2372,Z3829,Z1017⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 (R u90 Z1532 90) 94),Z2748,(R Z4012 u22 22)⟩,⟨Z509,Z1842,(R u121 Z3144 121),Z509⟩,⟨Z811,(R (R Z2193 u41 41) u59 59),Z3575,Z811⟩,⟨(R u71 Z1171 71),Z2460,Z3885,(R u71 Z1171 71)⟩⟩,⟨⟨Z187,Z1560,Z2797,Z4064⟩,⟨Z583,(R u101 (R Z1904 u69 69) 101),(R u60 Z3269 60),Z583⟩,⟨(R u90 Z901 90),(R u60 Z2240 60),Z3639,(R u90 Z901 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2573,(R Z3928 u50 50),(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z1631,Z2880,Z4096⟩,⟨Z659,(R u101 (R u71 Z2000 71) 101),(R Z3313 u124 124),Z659⟩,⟨Z940,(R u101 Z2304 101),Z3756,Z940⟩,⟨(R (R Z1365 u25 25) u59 59),(R Z2619 u59 59),(R Z3961 u22 22),(R (R Z1365 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,Z2680,(R Z4000 u22 22)⟩,⟨(R u90 Z480 90),Z1765,(R u121 Z3037 121),(R Z4145 u62 62)⟩,⟨Z775,Z2148,Z3434,Z775⟩,⟨Z1023,Z2382,Z3860,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 (R u90 Z1538 90) 94),Z2780,Z4037⟩,⟨Z523,Z1846,(R u94 Z3204 94),Z523⟩,⟨(R u65 Z843 65),Z2217,Z3589,(R u65 Z843 65)⟩,⟨Z1187,Z2467,Z3900,Z1187⟩⟩,⟨⟨Z192,Z1589,Z2806,(R Z4070 u42 42)⟩,⟨Z596,(R u37 Z1910 37),Z3274,Z596⟩,⟨Z906,(R Z2245 u42 42),Z3654,Z906⟩,⟨(R u121 Z1274 121),Z2586,Z3938,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1672 1) 37),Z2889,Z4106⟩,⟨(R u7 Z713 7),Z2033,Z3322,(R u7 Z713 7)⟩,⟨Z952,Z2325,Z3763,Z952⟩,⟨Z1384,Z2644,Z3970,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1447,Z2692,(R Z4004 u22 22)⟩,⟨(R u90 Z485 90),Z1813,(R u121 Z3041 121),Z4152⟩,⟨Z790,Z2158,Z3508,Z790⟩,⟨(R Z1073 u69 69),Z2414,Z3864,(R Z1073 u69 69)⟩⟩,⟨⟨Z156,(R u94 (R u90 Z1545 90) 94),Z2786,Z4052⟩,⟨Z535,Z1868,(R (R Z3234 u59 59) u61 61),Z535⟩,⟨(R u65 Z854 65),Z2221,Z3613,(R u65 Z854 65)⟩,⟨Z1200,Z2487,Z3906,Z1200⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1600,Z2830,Z4075⟩,⟨Z602,(R u101 Z1939 101),Z3284,Z602⟩,⟨(R u90 Z910 90),Z2254,Z3689,(R u90 Z910 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z2592 u122 122),Z3947,(R u94 (R u90 Z1320 90) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u65 Z1704 65) 101),Z2911,(R Z4112 u62 62)⟩,⟨(R u71 Z745 71),Z2055,Z3335,(R u71 Z745 71)⟩,⟨Z969,Z2356,Z3792,Z969⟩,⟨Z1393,(R u60 Z2652 60),(R Z3974 u50 50),Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z1404 60),(R u60 Z2665 60),(R Z3980 u22 22)⟩,⟨Z451,Z1750,(R u121 Z2939 121),(R Z4132 u42 42)⟩,⟨Z761,(R u121 Z2100 121),Z3385,Z761⟩,⟨Z992,Z2367,Z3824,Z992⟩⟩,⟨⟨Z87,(R u94 (R u90 Z1527 90) 94),(R u101 Z2732 101),(R Z4009 u22 22)⟩,⟨Z499,Z1827,(R u121 Z3138 121),(R Z4163 u62 62)⟩,⟨Z802,(R Z2169 u122 122),Z3545,Z802⟩,⟨(R u7 Z1148 7),Z2435,Z3881,(R u7 Z1148 7)⟩⟩,⟨⟨Z181,Z1556,Z2794,(R Z4059 u50 50)⟩,⟨Z569,(R u101 Z1898 101),Z3262,Z569⟩,⟨(R u90 Z895 90),(R u60 Z2231 60),Z3620,(R u90 Z895 90)⟩,⟨Z1215,(R u121 Z2529 121),(R Z3922 u42 42),Z1215⟩⟩,⟨⟨(R u7 Z336 7),(R Z1628 u30 30),Z2855,Z4088⟩,⟨(R Z649 u69 69),(R u101 (R u71 Z1988 71) 101),Z3300,(R Z649 u69 69)⟩,⟨Z922,Z2264,Z3724,Z922⟩,⟨Z1341,(R (R Z2615 u49 49) u59 59),(R Z3958 u62 62),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u60 Z1414 60),Z2676,Z3994⟩,⟨Z470,Z1758,(R u121 Z2944 121),(R Z4139 u42 42)⟩,⟨Z772,Z2112,Z3425,Z772⟩,⟨Z1018,Z2373,Z3830,Z1018⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 (R u90 Z1533 90) 94),Z2753,(R Z4013 u22 22)⟩,⟨Z512,Z1843,(R u94 Z3193 94),Z512⟩,⟨(R u1 Z814 1),(R (R Z2194 u41 41) u59 59),Z3577,(R u1 Z814 1)⟩,⟨(R u71 Z1172 71),Z2461,Z3886,(R u71 Z1172 71)⟩⟩,⟨⟨Z188,Z1566,Z2798,Z4066⟩,⟨Z590,(R u37 Z1906 37),(R u60 Z3270 60),Z590⟩,⟨Z903,Z2241,Z3644,Z903⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2577,Z3932,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1632 u30 30),Z2881,(R Z4099 u62 62)⟩,⟨(R u94 Z686 94),Z2026,(R Z3316 u124 124),(R u94 Z686 94)⟩,⟨Z945,(R u101 Z2310 101),Z3758,Z945⟩,⟨(R Z1366 u59 59),Z2641,Z3965,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u90 Z1432 90),Z2685,(R Z4001 u22 22)⟩,⟨Z481,Z1773,(R u121 Z3038 121),Z4146⟩,⟨Z776,Z2152,Z3437,Z776⟩,⟨(R (R Z1044 u5 5) u22 22),Z2388,Z3861,(R (R Z1044 u5 5) u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 (R u90 Z1539 90) 94),Z2781,Z4046⟩,⟨Z525,Z1858,(R Z3205 u122 122),Z525⟩,⟨(R u65 Z847 65),Z2218,Z3591,(R u65 Z847 65)⟩,⟨Z1189,Z2482,(R Z3901 u22 22),Z1189⟩⟩,⟨⟨Z258,Z1592,Z2811,Z4071⟩,⟨Z597,(R u101 Z1936 101),(R u60 Z3281 60),Z597⟩,⟨(R u90 Z907 90),Z2250,Z3658,(R u90 Z907 90)⟩,⟨(R u121 Z1276 121),(R Z2588 u122 122),Z3939,(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u65 Z1692 65) 101),Z2892,(R Z4108 u50 50)⟩,⟨(R u7 Z722 7),Z2035,Z3329,(R u7 Z722 7)⟩,⟨Z958,Z2329,Z3784,Z958⟩,⟨Z1389,Z2645,(R Z3971 u42 42),Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2698 u124 124),(R Z4005 u22 22)⟩,⟨(R u90 Z486 90),Z1814,(R u60 (R Z3077 u59 59) 60),(R Z4154 u50 50)⟩,⟨Z791,(R Z2164 u122 122),Z3510,Z791⟩,⟨(R u94 Z1104 94),Z2418,Z3866,(R u94 Z1104 94)⟩⟩,⟨⟨Z158,(R u94 Z1550 94),Z2790,Z4053⟩,⟨Z540,(R u37 Z1876 37),Z3258,Z540⟩,⟨Z859,Z2222,Z3614,Z859⟩,⟨Z1201,(R u121 Z2516 121),Z3908,Z1201⟩⟩,⟨⟨(R u71 Z320 71),Z1603,Z2834,(R Z4077 u62 62)⟩,⟨Z626,(R u101 Z1941 101),Z3292,Z626⟩,⟨Z913,Z2256,Z3696,Z913⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z2593 u122 122),Z3948,(R u94 (R u90 Z1325 90) 94)⟩⟩,⟨⟨(R u65 Z430 65),Z1712,(R u121 Z2935 121),Z4113⟩,⟨(R u71 Z748 71),Z2057,Z3339,(R u71 Z748 71)⟩,⟨Z970,Z2358,Z3806,Z970⟩,⟨Z1394,(R u60 Z2655 60),Z3975,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1411,Z2666,Z3984⟩,⟨(R (R Z463 u26 26) u42 42),Z1752,(R u121 Z2940 121),(R (R Z4134 u42 42) u50 50)⟩,⟨Z764,(R u121 Z2102 121),Z3386,Z764⟩,⟨Z994,Z2368,Z3826,Z994⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1530 94),(R u101 Z2736 101),(R Z4010 u22 22)⟩,⟨Z500,Z1836,(R u121 Z3142 121),Z4164⟩,⟨Z803,Z2170,Z3572,Z803⟩,⟨(R u71 Z1163 71),Z2456,Z3883,(R u71 Z1163 71)⟩⟩,⟨⟨Z183,Z1557,Z2795,Z4061⟩,⟨Z571,(R u101 Z1899 101),Z3263,Z571⟩,⟨Z897,Z2232,Z3633,Z897⟩,⟨Z1221,(R u121 Z2532 121),Z3924,Z1221⟩⟩,⟨⟨(R u7 Z338 7),(R Z1629 u30 30),Z2858,Z4090⟩,⟨(R Z651 u69 69),(R u101 (R u71 Z1997 71) 101),Z3304,(R Z651 u69 69)⟩,⟨Z924,(R Z2270 u124 124),Z3729,Z924⟩,⟨(R (R Z1363 u25 25) u59 59),(R (R Z2616 u49 49) u59 59),Z3959,(R (R Z1363 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u90 Z1422 90),Z2677,Z3995⟩,⟨(R u90 Z472 90),Z1760,(R (R u121 Z2945 121) u122 122),(R Z4141 u50 50)⟩,⟨Z773,Z2144,Z3427,Z773⟩,⟨Z1020,Z2374,Z3854,Z1020⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1535 94),(R (R (R Z2775 u22 22) u50 50) u62 62),(R (R Z4015 u22 22) u62 62)⟩,⟨Z519,Z1844,(R u94 Z3199 94),Z519⟩,⟨(R u1 Z817 1),Z2202,Z3578,(R u1 Z817 1)⟩,⟨(R u71 Z1175 71),Z2463,Z3896,(R u71 Z1175 71)⟩⟩,⟨⟨Z189,Z1568,Z2799,Z4067⟩,⟨Z593,(R u37 Z1907 37),(R u60 Z3271 60),Z593⟩,⟨(R u90 Z904 90),(R u60 Z2242 60),Z3645,(R u90 Z904 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2579,(R Z3935 u62 62),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1657,Z2884,(R Z4100 u62 62)⟩,⟨Z700,Z2028,Z3319,Z700⟩,⟨Z947,(R u101 Z2313 101),Z3760,Z947⟩,⟨Z1372,Z2642,Z3967,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u90 Z1434 90),Z2686,(R Z4002 u22 22)⟩,⟨(R u90 Z482 90),Z1788,(R u121 Z3039 121),Z4149⟩,⟨Z777,Z2154,Z3439,Z777⟩,⟨(R (R Z1046 u5 5) u22 22),Z2409,Z3862,(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨Z141,(R u94 (R u90 Z1543 90) 94),Z2783,(R Z4048 u62 62)⟩,⟨Z529,Z1864,Z3211,Z529⟩,⟨(R u65 Z849 65),Z2219,Z3595,(R u65 Z849 65)⟩,⟨Z1191,Z2484,(R Z3902 u22 22),Z1191⟩⟩,⟨⟨Z260,Z1597,Z2817,Z4072⟩,⟨Z598,(R u101 Z1937 101),(R u60 Z3282 60),Z598⟩,⟨(R u90 Z908 90),Z2251,Z3660,(R u90 Z908 90)⟩,⟨(R u121 Z1277 121),(R Z2589 u122 122),(R Z3941 u22 22),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u65 Z1698 65) 101),Z2907,Z4109⟩,⟨(R u71 Z739 71),Z2051,Z3333,(R u71 Z739 71)⟩,⟨Z964,Z2333,Z3789,Z964⟩,⟨Z1390,Z2646,Z3972,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u37 Z2716 37),(R Z4006 u22 22)⟩,⟨Z493,Z1817,(R u121 Z3132 121),(R (R Z4156 u50 50) u62 62)⟩,⟨Z795,(R Z2166 u122 122),Z3512,Z795⟩,⟨(R u7 Z1135 7),Z2420,Z3868,(R u7 Z1135 7)⟩⟩,⟨⟨Z159,Z1553,Z2791,Z4055⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),Z3259,Z541⟩,⟨Z864,Z2223,Z3616,Z864⟩,⟨(R Z1206 u22 22),(R u121 Z2519 121),Z3910,(R Z1206 u22 22)⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z2837,Z4078⟩,⟨Z632,(R u37 (R u7 Z1962 7) 37),Z3293,Z632⟩,⟨Z917,Z2258,Z3716,Z917⟩,⟨(R u94 (R u90 Z1326 90) 94),Z2594,(R Z3951 u42 42),(R u94 (R u90 Z1326 90) 94)⟩⟩,⟨⟨Z436,(R (R Z1733 u42 42) u50 50),(R u121 Z2936 121),Z4125⟩,⟨(R u71 Z749 71),Z2059,Z3359,(R u71 Z749 71)⟩,⟨Z974,Z2361,Z3811,Z974⟩,⟨Z1399,(R u60 Z2656 60),Z3976,Z1399⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472822 ok2472822)
