import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506473) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 11953868503918561476612) (lf 127558852591782)) (node (node (lf 24740957888517) (lf 3211615) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678565896) (lf 14832738445) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 13422878792) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 48934106603593) (lf 679987)) (node (node (lf 10404224882845128286226) (lf 16644472884) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11585104750433446281258) (lf 69825498701915) (lf 141304358904033))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (lf 10773096719422698307588) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 10994736881380318601250) (lf 62127843385361) (lf 132507192090855)) (node (node (lf 47832446984211) (lf 10201096216) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 136903762043081) (lf 7986798647)) (node (node (lf 85837127663781805736230924) (lf 1867968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3252619))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (lf 1368103) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 6107603027) (lf 62129856716849)) (node (node (lf 7895918115861830975622) (lf 117658213859356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437233557518980268054) (lf 1794139) (lf 8255266875)) (node (node (lf 1302683) (lf 17047249022) (lf 1302683) (lf 1302683)) (lf 17114341563) (lf 141302345474257) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 6241787981) (lf 62129722466349)) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (lf 1450159) (lf 52232641470487) (lf 141303419363505)) (node (node (lf 88520954912905) (lf 131952670539816) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719529) (lf 68725987057693) (lf 14093884496544902529118)) (node (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (lf 17248559293) (lf 61029942616103) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 16913301628) (lf 11208532131) (lf 11208532131)) (lf 125907571875973) (lf 62129454243913)) (node (node (lf 86321394720901) (lf 3342687) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 117108525670533) (lf 1867783) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607919) (lf 48934106505241) (lf 2040021)) (node (node (lf 102815008792731) (lf 12886392886) (lf 102815008792731) (lf 102815008792731)) (lf 12550758555) (lf 69825364451415) (lf 141304224751809))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 44535120453701) (lf 136905372803301)) (node (node (lf 1140957193) (lf 3539303) (lf 1140957193) (lf 1140957193)) (lf 129205167022243) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 84023517546408279781031942) (lf 15302066200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 136903762026697) (lf 16712016089)) (node (node (lf 8117288054694580748428) (lf 16913006716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 53332690018385) (lf 3326211))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 1744981) (lf 111225898279995991999184976)) (node (node (lf 31337759301653) (lf 16644276252) (lf 31337759301653) (lf 31337759301653)) (lf 11437512781245968597014) (lf 14967087323) (lf 14020102025499227553852)) (node (node (lf 1826975) (lf 16644636744) (lf 1826975) (lf 1826975)) (lf 17114341551) (lf 9445746397716005191840) (lf 3326223))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 7315628109) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 103367511432038939215052822) (lf 8892402629997261095088)) (node (node (lf 6789122479188201341064) (lf 98967589650476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 68725718491165) (lf 140754603065566)) (node (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 17248559265) (lf 108203214782563847118798918) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 1621357445551800392)) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 1827023) (lf 69826572574827)) (node (node (lf 7822230220957885309060) (lf 2031751) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751766673) (lf 53332287234073) (lf 2072757)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 105785658223678075989245982) (lf 141303956250817))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 99135754527527676485877828) (lf 128108474212521)) (node (node (lf 5435957257) (lf 3309933) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 132506252353737) (lf 8855513644349823500462)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608782372) (lf 123709622395033) (lf 1153058409375531192)) (node (node (lf 2214846487) (lf 14227767363) (lf 2214846487) (lf 2214846487)) (lf 106115557073053) (lf 106390194929471084095471648) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 3457353) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 1794253) (lf 16040943787)) (node (node (lf 82814444134824463330082835) (lf 3277175) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 12544182333624451366932) (lf 111225898279995991730552880)) (node (node (lf 84628054252200188107210772) (lf 98967321215016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 1810525) (lf 14020102025498287898684)) (node (node (lf 53328528793625) (lf 16107823216) (lf 53328528793625) (lf 53328528793625)) (lf 17114292407) (lf 7181492323) (lf 3326231))) (node (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (lf 57727649128487) (lf 14027432133) (lf 139104127639725)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688749) (lf 122060287959238) (lf 1007735)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 123709890928797) (lf 70927023743073)) (node (node (lf 123705863938193) (lf 16644751446) (lf 123705863938193) (lf 123705863938193)) (lf 680003) (lf 108203214782563297027211302) (lf 3359011)))) (node (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 16913465468) (lf 29140078370853) (lf 29140078370853)) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 385041) (lf 3260771) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 62127843418185) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 119311441764505) (lf 8523800679)) (node (node (lf 981886983952629915) (lf 1597632) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 140202833862871) (lf 9482770506746634698944))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855906) (lf 99135754527527676485861384) (lf 136904835670185)) (node (node (lf 14026940557) (lf 3375473) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651596) (lf 8855446076609906966728) (lf 62129856946281)) (node (node (lf 118208171532435) (lf 102265050841116) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608667668) (lf 8265118743802991411352) (lf 8389615675)) (node (node (lf 6375596055) (lf 16107724912) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 141302345490653) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 1925339) (lf 62129722712109)) (node (node (lf 84672462880915) (lf 3375485) (lf 84672462880915) (lf 84672462880915)) (lf 3154468903) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 84122774184073) (lf 116559507521576) (lf 84122774184073) (lf 84122774184073)) (lf 31339772715033) (lf 68725718605853) (lf 14093889002893577470062)) (node (node (lf 53328528744465) (lf 17046683727) (lf 53328528744465) (lf 53328528744465)) (lf 1144019870683611294) (lf 15369543845) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89462576903014139050622984) (lf 14832738501) (lf 139104396091597)) (node (node (lf 99516071190675) (lf 3277185) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 999917878962077846) (lf 1007699)) (node (node (lf 32437539397651) (lf 116560312827956) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 9298154428528259072156) (lf 141304359002305)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 131407143297191) (lf 3375401))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 15436906598) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 1071984270166769830)) (node (node (lf 42333143932933) (lf 3244383) (lf 42333143932933) (lf 42333143932933)) (lf 92919941079177) (lf 8707854109071898083468) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 1695879) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 48934106603545) (lf 13651140118577370775602)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104750433446281242) (lf 69825498701911) (lf 141304358904001))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 62128917192721) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 119311441666201) (lf 7986667575)) (node (node (lf 121506572181645) (lf 15436611686) (lf 121506572181645) (lf 121506572181645)) (lf 106115557187765) (lf 9371950412022486253726) (lf 3260675))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 14027071633) (lf 3506545) (lf 14027071633) (lf 14027071633)) (lf 130304812884109) (lf 5704933395) (lf 70926084186217)) (node (node (lf 7896026205551422750854) (lf 15302098972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512781245968695334) (lf 6376104027) (lf 8255135803)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 12953510063) (lf 123709890896033) (lf 3244303))) (node (node (node (lf 92918464454789) (lf 3178833) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 7315529805) (lf 68726792233005)) (node (node (lf 46731190509587) (lf 3506557) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 103367511432038939215151174) (lf 132506789224625)) (node (node (lf 101715094446217) (lf 16644374568) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719513) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 106113677910169) (lf 16644735060) (lf 106113677910169) (lf 106113677910169)) (lf 12953526449) (lf 61029808365639) (lf 3293467)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 17047519358) (lf 11476967587) (lf 11476967587)) (lf 125907840311429) (lf 62129454243881)) (node (node (lf 95117487743109) (lf 3375457) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 7822230220957885309074) (lf 1867911) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766697) (lf 53332287332425) (lf 2039989)) (node (node (lf 120407194837147) (lf 15302311990) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 69825364418591) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 57729259987013) (lf 132506789388489)) (node (node (lf 2214731789) (lf 3178857) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 126454038577176) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 119311307448473) (lf 16712016057)) (node (node (lf 8117414157133615939732) (lf 17047224446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399599773) (lf 53332555735073) (lf 3350935))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 876621) (lf 7181459499)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 51132995510293) (lf 111225898279995991999184944)) (node (node (lf 31338296188951) (lf 138548935098396) (lf 31338296188951) (lf 31338296188951)) (lf 11437512780695877238806) (lf 14832853147) (lf 14020102025499227422780)) (node (node (lf 1318945) (lf 14362992726) (lf 1318945) (lf 1318945)) (lf 17114341535) (lf 9445746397716005126304) (lf 3391763))) (node (node (node (lf 110512261111941) (lf 3490133) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 6241755149) (lf 132507057873069)) (node (node (lf 29138736029701) (lf 3408255) (lf 29138736029701) (lf 29138736029701)) (lf 1958063) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 7969714099905612644488) (lf 15302230060) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 2105473)) (node (node (lf 106113677893785) (lf 15302574166) (lf 106113677893785) (lf 106113677893785)) (lf 9445602263833815416992) (lf 108203214782563847118798886) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 24741763391523) (lf 16644964464) (lf 24741763391523) (lf 24741763391523)) (lf 8412670172895966150788) (lf 1621353597059530792)) (node (node (lf 918820095555379332) (lf 3514795) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 1958095) (lf 69826572574823)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 123709622509781) (lf 1876181)) (node (node (lf 120407194820755) (lf 139650191573046) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 123710025195735) (lf 141303956119745))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 99135164195684672269221896) (lf 136905372803273)) (node (node (lf 3288604689) (lf 3211631) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 123709085524113) (lf 9372026984762365821102)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 136904298930329) (lf 8523849851)) (node (node (lf 6375612447) (lf 14362894422) (lf 6375612447) (lf 6375612447)) (lf 139101174472877) (lf 106390194929471083827036192) (lf 3490053))) (node (node (node (lf 40133852209157) (lf 3490121) (lf 40133852209157) (lf 40133852209157)) (lf 88859811084653856798556166) (lf 1925325) (lf 130857723322538)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 12544200348022960848916) (lf 111225898279994892218925104)) (node (node (lf 84628054252196339615170568) (lf 100066832859176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 53332555817045) (lf 2089087)) (node (node (lf 18143888220177) (lf 2031695) (lf 18143888220177) (lf 18143888220177)) (lf 17114292399) (lf 6913024035) (lf 3375385))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (lf 57728185999399) (lf 14832771277) (lf 139104396091621)) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 999917878962077846) (lf 974931)) (node (node (lf 7969822190145161560200) (lf 12886376500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 123709890863261) (lf 70926889525345)) (node (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 811075) (lf 131407277777095) (lf 3178789)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391493) (lf 17047683198) (lf 24741763391493) (lf 24741763391493)) (lf 98531217785703672605851654) (lf 128108608659625)) (node (node (lf 385055) (lf 3309923) (lf 385055) (lf 385055)) (lf 32438747488291) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 98966247473176) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 123709622509769) (lf 8523800663)) (node (node (lf 981886983952621714) (lf 14228652116) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 119310502125705) (lf 9150666052579048063176)) (node (node (lf 10805715081) (lf 3408241) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 8265082710607389065360) (lf 70926084202605)) (node (node (lf 118209782145171) (lf 12886179868) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 9150593986187843240088) (lf 8523833451)) (node (node (lf 1319071) (lf 2031683) (lf 1319071) (lf 1319071)) (lf 12953542839) (lf 141302345490641) (lf 3178765))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (lf 127005338443943) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 1761367) (lf 132507192107185)) (node (node (lf 101715094462613) (lf 117659019165736) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 68725987057749) (lf 14093889002893577470046)) (node (node (lf 10625473221738958618640) (lf 117661971955796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1144016572148727966) (lf 1062977070777794724) (lf 3162395))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582308) (lf 15906480325) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 10200743943) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 122060220711062) (lf 1007667)) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 9298167940976408625308) (lf 141304358969585)) (node (node (lf 123708011454609) (lf 131956428636256) (lf 123708011454609) (lf 123708011454609)) (lf 46734412161093) (lf 130857454854342) (lf 3408169))))) (node (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 6644129827) (lf 16107995248) (lf 6644129827) (lf 6644129827)) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 42334217805837) (lf 3277151) (lf 42334217805837) (lf 42334217805837)) (lf 101716168335497) (lf 663631) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 14362001415) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 53332287348809) (lf 2072825)) (node (node (lf 10404369013426501148690) (lf 139650057355316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178115550791936065562) (lf 53332690001951) (lf 141304358772929))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 927837191354318982) (lf 3457383) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 84022336846697872777953286) (lf 116558433779736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 136903762043033) (lf 13798732086115580952630)) (node (node (lf 121508719730837) (lf 16107700336) (lf 121508719730837) (lf 121508719730837)) (lf 106115557187757) (lf 1843297) (lf 3285391))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 6107619411) (lf 70926084186161)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 11437512781245968695318) (lf 6376087579) (lf 2072701)) (node (node (lf 1302679) (lf 123158724870216) (lf 1302679) (lf 1302679)) (lf 12953510047) (lf 9445746397716005191888) (lf 3260687))) (node (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (lf 6715398561535624495238) (lf 6241755205) (lf 13429734148749316948012)) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (lf 1433771) (lf 103367511432038939215151126) (lf 9445818464107210014928)) (node (node (lf 119307280490633) (lf 138549740404776) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184567) (lf 51132995575837) (lf 17249067247)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (lf 17248559289) (lf 61029808365607) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 16644882534) (lf 11476983971) (lf 11476983971)) (lf 125908377182341) (lf 57731273269289)) (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 1712335) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 16107233392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 53332287332377) (lf 2072805)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 105784551419033653416149022) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 3288473613) (lf 3211625) (lf 3288473613) (lf 3288473613)) (lf 1053944579064422562) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 136903762026649) (lf 16711884985)) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 106390194929471084095537232) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 3408201) (lf 22541129293829) (lf 22541129293829)) (lf 56628540137507) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 8707709974640019669132) (lf 12544200349672429731908) (lf 111225344864161882050265136)) (node (node (lf 31338296188949) (lf 139648446742556) (lf 31338296188949) (lf 31338296188949)) (lf 101717107859607) (lf 14967070875) (lf 114852675792889672121417788)) (node (node (lf 18144022470681) (lf 1867855) (lf 18144022470681) (lf 18144022470681)) (lf 12550856879) (lf 9445746397715736690848) (lf 3211543))) (node (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (lf 31338833174565) (lf 7315496973) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 3441023) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576596) (lf 16644407340) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 123709890978005) (lf 70927023841393)) (node (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 565315) (lf 108203214755541699262988326) (lf 3244321)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 138554572243056) (lf 29139809902627) (lf 29139809902627)) (lf 1630279) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 3195235) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 1712209) (lf 62129856897071)) (node (node (lf 30238247673875) (lf 17046757502) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 119311441764553) (lf 1876149)) (node (node (lf 120409073868947) (lf 15302344762) (lf 120409073868947) (lf 120409073868947)) (lf 33539064438813) (lf 140202833862875) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 99135754527523827993837576) (lf 136905372803241)) (node (node (lf 5436088337) (lf 3244399) (lf 5436088337) (lf 5436088337)) (lf 90671650296583557193433100) (lf 132505178546321) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 94568469331996) (lf 118209782161559) (lf 118209782161559)) (lf 11363446580124630417428) (lf 136903761928345) (lf 8389615723)) (node (node (lf 2080595991) (lf 1867843) (lf 2080595991) (lf 2080595991)) (lf 139101174472861) (lf 106390194929469984315408416) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 3195211) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 1794243) (lf 1941613)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 12544200349672429617172) (lf 132507192107241)) (node (node (lf 84628054252200188107210760) (lf 102265856147496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 68725987057755) (lf 70927023726687)) (node (node (lf 53328528777241) (lf 2031823) (lf 53328528777241) (lf 53328528777241)) (lf 17114292383) (lf 13060772241828601151522) (lf 3408153))) (node (node (node (lf 6198790635083801870468) (lf 3473751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241161) (lf 15906513101) (lf 132507057823949)) (node (node (lf 46732801122309) (lf 3211649) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 122060287959190) (lf 974899)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 9298167940976811344076) (lf 1729453183866896480)) (node (node (lf 106113677861009) (lf 139652339056726) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 131407277777063) (lf 3211559)))) (node (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902597) (lf 139654889193596) (lf 29139809902597) (lf 29139809902597)) (lf 98531217821735768159698950) (lf 136905372803303)) (node (node (lf 9961593105864873607174) (lf 3342691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831894059) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 136904298930391) (lf 8523800631)) (node (node (lf 1286173) (lf 14362869846) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 128106595147913) (lf 8855486620552901755048)) (node (node (lf 11879456905) (lf 3441009) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 8855378520966094717072) (lf 62129856946257)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 9150562459341049888920) (lf 8523833435)) (node (node (lf 14966595743) (lf 2031811) (lf 14966595743) (lf 14966595743)) (lf 12953542831) (lf 123709890961617) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 1679437) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 11142328842871013457958) (lf 52232775721031) (lf 141303419363561)) (node (node (lf 119307280507029) (lf 123156577386536) (lf 119307280507029) (lf 119307280507029)) (lf 1405154423445291032) (lf 53332555767837) (lf 14093889002893577404510)) (node (node (lf 10625756950164884652048) (lf 15302557780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12953559225) (lf 1892455) (lf 3195163))) (node (node (node (lf 24740152582149) (lf 3277149) (lf 24740152582149) (lf 24740152582149)) (lf 89464347826474012186542088) (lf 13758931085) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 1777753) (lf 811091)) (node (node (lf 32437673615379) (lf 15302295604) (lf 32437673615379) (lf 32437673615379)) (lf 9150418326558640242840) (lf 1826911) (lf 141304358969569)) (node (node (lf 1335331) (lf 16644833376) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 130857454854310) (lf 3424553))))) (node (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 2031844) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125908377215173) (lf 1908841)) (node (node (lf 9887797112474236461060) (lf 3318163) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 647239) (lf 9298240007368016167116)) (node (node (lf 117108257235077) (lf 14362402902) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 53332287348761) (lf 2040037)) (node (node (lf 87421711769747) (lf 102266795671606) (lf 87421711769747) (lf 87421711769747)) (lf 11585104749883086422042) (lf 69825498701855) (lf 141304224751857))) (node (node (node (lf 78582687194285503361908741) (lf 3309881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130211) (lf 1646665) (lf 128108608430249)) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 84023517438318590189256710) (lf 117657945423896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 123709622493337) (lf 17249018089)) (node (node (lf 6936696433977169445004) (lf 2031808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 53332690051105) (lf 3293443))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 8560262142083443769480) (lf 7449960547)) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 5839151123) (lf 62129722499121)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (lf 93696104703966975552176150) (lf 104576584825608357357961242) (lf 14020102025499227553884)) (node (node (lf 14966579351) (lf 15302459464) (lf 14966579351) (lf 14966579351)) (lf 17114341559) (lf 8302034753247350751392) (lf 3293455))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 7315497029) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 1433767) (lf 103367511405016791359471638) (lf 9445818464107210014896)) (node (node (lf 119309428007061) (lf 139649252048936) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 68725718556701) (lf 17114718431)) (node (node (lf 123708011454623) (lf 139652204838996) (lf 123708011454623) (lf 123708011454623)) (lf 17248559281) (lf 56631493189671) (lf 3490077)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 138553901154406) (lf 93469629776035) (lf 93469629776035)) (lf 7822338331541218279556) (lf 62129453998121)) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123400) (lf 1695943) (lf 62129856929895)) (node (node (lf 7822230220957683957892) (lf 2031623) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 48933972287513) (lf 2072789)) (node (node (lf 120407060603027) (lf 16644489270) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504365) (lf 105785658228184424664121374) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 57729259970569) (lf 136904835899593)) (node (node (lf 2214731785) (lf 3441003) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 132505178579089) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 16644243480) (lf 118207768879251) (lf 118207768879251)) (lf 33538930286613) (lf 136904298930377) (lf 141303956185305)) (node (node (lf 8117414157133615890572) (lf 1695939) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 106390194929471084095537184) (lf 3457285))) (node (node (node (lf 40133315338245) (lf 3424585) (lf 40133315338245) (lf 40133315338245)) (lf 56628540203047) (lf 1679555) (lf 16040960235)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488437388) (lf 12544200349672429731860) (lf 111225898279995991998988336)) (node (node (lf 84628054144109948558278664) (lf 94569274638376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12282290327) (lf 122060556427418) (lf 14020088513050138345532)) (node (node (lf 53328528793629) (lf 1867983) (lf 53328528793629) (lf 53328528793629)) (lf 12550856863) (lf 9445746396616225063072) (lf 3277079))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241189) (lf 100344827939109294114897932) (lf 130307900350637)) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (lf 26941189365801) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 7969822186296669536392) (lf 138550008840236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 123709890977949) (lf 70927023841377)) (node (node (lf 106113677893777) (lf 131955757547606) (lf 106113677893777) (lf 106113677893777)) (lf 581699) (lf 108203214782563847118569510) (lf 3326241)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 139654083887216) (lf 29140078338083) (lf 29140078338083)) (lf 56630687899719) (lf 136904835916005)) (node (node (lf 918828892453707908) (lf 3228003) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 53331750395977) (lf 69826572574767)) (node (node (lf 47830433718291) (lf 85772107743256) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 136903762043093) (lf 1745077)) (node (node (lf 981871590655615122) (lf 16644522042) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 123710025195679) (lf 9482770506747171700960))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 99135754527527676485877768) (lf 132506789159081)) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (lf 90673421238059478307651620) (lf 132506252353681) (lf 1974385)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 9150593986187843240136) (lf 8389615707)) (node (node (lf 6375596059) (lf 1867971) (lf 6375596059) (lf 6375596059)) (lf 9298010295745849426076) (lf 123710025212113) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 1925315) (lf 68727060930667)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 14564368533) (lf 141303419363565)) (node (node (lf 84628054252200188107194376) (lf 12886278184) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 68725718605909) (lf 115457138711704186634747998)) (node (node (lf 53328528777233) (lf 16913129596) (lf 53328528777233) (lf 53328528777233)) (lf 1144019870952046750) (lf 15906709733) (lf 3424537))) (node (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339370061861) (lf 14027432077) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 3244417) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 118761685827734) (lf 1007715)) (node (node (lf 32437673631771) (lf 13893009460) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 9298167940976811344028) (lf 141304359002361)) (node (node (lf 123705863905425) (lf 15302656096) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 128108608413863) (lf 3326247)))) (node (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 53331750363153) (lf 110621361574202983892762670)) (node (node (lf 30238650327059) (lf 12886147096) (lf 30238650327059) (lf 30238650327059)) (lf 3691421747) (lf 123709622509721) (lf 7986798679)) (node (node (lf 85837127663781805736280084) (lf 15033958496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (lf 8412526040113757855876) (lf 8560262142083443769540) (lf 9150634525732254580904)) (node (node (lf 14026940553) (lf 3457393) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 5839167571) (lf 62129856946225)) (node (node (lf 6715326495144419672198) (lf 116558702215196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 9150593986187708924056) (lf 8523833403)) (node (node (lf 10671579287) (lf 17046683715) (lf 10671579287) (lf 10671579287)) (lf 12953542815) (lf 141302345474265) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3440973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338427555) (lf 5436448837) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 48934106488855) (lf 132507192074449)) (node (node (lf 119307280507017) (lf 15302197288) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719541) (lf 68725987057741) (lf 14093889002893308969054)) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 12953559217) (lf 57731273482311) (lf 3244315))) (node (node (node (lf 42334217707533) (lf 3162463) (lf 42334217707533) (lf 42334217707533)) (lf 89464347826477860678582280) (lf 15906611405) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 1572999) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 53332287348821) (lf 811059)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 53332690034775) (lf 141304358969537)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 11953832472922519257092) (lf 1071984270166769830) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc2ed4939873e0e4c49c4bcb8f061a9c3734bc7978e0272214c5ad0852138a5e4c09d03b62f1e3df88d50fd12f1633b8baa9787028404f83da95cb0e7c0798ae497831ccc3a544f9883e13e25dfc11302d91f1645b87c4977b128c17d86d097770c7c5834ba58e661d6a5c9cb931749104e1fa84129773187c35386ec976f06742bc4bb586e60faa5d9c33517631ffc13d4baf825e13d25d6c6550bb52eae11885da975312fc2674b8b97160e0a301c493091e180a5d3c13502d9204e3998812974b1bb4377847f0c9e116a5d1c033021d2e860e280a4973f15242784b9d88f211cc21f4a618d1a29825cdc0ff02e52e661e283c301492e5e10c895e949b0c7c5264b958b3213c25c9c3f507ee10fa54bc317152d2e4609a8170971f01b40634a2d88a628b25c6c493091a1bb25c5c175034d2e2625f84e6970f197c5024b8588b215d25c1c49d0da515ee12d86af0bf915de2bd84510aed2e0637a86f316c52b96199881390262b943a54b7f822615f427a4b7d84460a8c1624b7b8446095c151820e96f306340d54b7784b61aa42fe4b7580e20a3a5b9c32107260cda5b8c8d50f36000a41ec8cf10792dbe07780f303b52db612e87650bf92dae4d08707134d2da608a815296cf1c2c4d348738d4e17ea3d6c7ad10e52d9650887211325058605d802902c201da5b1c33316c3294c2674b5f8e621c143cc4b5d8e722d6e2b0874a86770db419d485d90ba11325acc50d01de2d5e0ab8b5590220cca5a9c31f068d2d4624f843695430d441738aa0969f2d1456d874a969b0e4c5574b4b80e611125a4c60907fa2d1c2f685e9049a1a3c5174b478ba2174c5174b458ab6133a5a1c6f9099d2d0618f8afc967f046408a8a34967b0c7c19a4a3d872628f259dc24106a12ce619a8b378e02133a54ec57d09f51ffe54e87fe966b1d3c599cadb099d2cc63a48b2f91721b4a596c25502812cae08e872306890c06188830101492ca60ea85b49643144459047d791a61f5a3e0c7c101392c9e4088156964b070c0cd47b18f621ffa591c12f01b11ff646987fc964312742da4b1f82760d4242bc85708992c7609a84f68b4f169c0a84b1181ae2c4258dc50f00ba055a58cc0ef09a12c5e18c86ee90fb18dc377421b84360a0242cc87d0f4b11343d28858962b091c1a14b1385c608341564b11837e066a3ecc8930fb12c3e1c7832114992c36307849d086d2c2e09a83509613107c30c8600960f1c841258342960b1ce43b6871d15861d22581c61b05112c0601e803f068d2bfe125860d04f921be0778338847f23a443742398472002411f4afd873a0cc257dc13309e92be62c984f095ef08441984a5594aa20a2473c8e711d2203a57aca3711b10c1e18380a495e709743004af1863a0c240524aef896a0292576c8d70f392bae399874895d30c841c9833715cf28fc3a44ae591a6237a571c64f05d61aca570c1c30a9a16823afc4bf09c902c621a80b108611d763af86f10eb92b7e39f838095bb1bd437d875a83db07ac0f6899e95b7237c434c8d310d12b6638e8344879f1bec3a543cd879a0f3c0524ad7860a2b56173828e95a71a4c3644ad1883e13ea3f3c85508991ed63da87e687ab0f4c1ea80a4959f206419b4acd84460a1a565c2a307152a961de8aa49593160c3ad4ac785fe029215ac3790c722ae2150c2b5057a19141504ac5894e173a561c75b158329ac46c4abf87920f2c0524abd851e08241484abb8ee6156c2da4ab98a6a1cc255bca53066d2ad6113828c956709741464847916e211a558c41f09ed2abe39c874a95330af454c8748955b09541a84aab8e0a26a2554c015154f0fd41fb8444954b0efc0524aa385c22a860dd80a4953f0c1412c828e953b1ec440a4a9b891a123c2234a9991c2201e4608806952f0c140524a95888e111423884128f5b1eb44474a93897e1342548c39f0ace1d3a547c41f0c0129be3e687dd91ae1f72433ca6f10cd2a361ba892e95170c2c116836d050d2a261bb8962950f14ac07d816e950b0de41b989a6950714d429589e2950326840fc89f694ff255c4b0879112c529f618c86e694f725cc4c18789130129e629a852313e129de18c86ec94eb1d5c539ca6b1115206e40d88e90fa529c604e844d0f82235c42a414186a207140a048919126224246dc8db14df237444648b9947222ea451ca6b1171209646988a28f6f1edc4124a6d82ea0e0a535c8e911cd29a645188d311d9299e30d85fc94cb06fc06b813e94c7160c2d74a618afa1d5a52fc8ed103f234c40f4a5d91da296e469887294b307042a748198f6e206252bc1531023204446e87d494ab23a446c4a5390d6205a528c5670e9528ae1e38a2a918b23143814a4f811a0b3a3e4c8490f5702743d587c8949b0864198492380da248a525c20d04d129260f381fb014928ae1b983cb063202940368a2a948f0c6c036828e948b1c1c4e349c38a4a270a521c3210e9e29061998a3f9452237a435c7b510d528f6190833294770b3c165820b055928e646e88da913f23a444f4a3791d2206a51ac003013a1e7446b87c08f43000c3cfc7a10f3d28ce18f8332946323744334a2f800611343cf88cf10ad28b622c857894570a3c148820904d128a63d68812944f1ce43a44a2591ba2042511c3ab07120b2a510c62104ba0a3a22bc4570029287e12786950bd5) (q (ReplayFast.packedGroup 6 0x2744009800b0022005233cca05139e19e4009800b1379310619089b283af075c2da4c3f907a0ffa61ec46709a930ee0288025050130e63f38c37899e11942684c358f3a1fd22a9c3f107da13422a3c4c10aa616042a34c33897e130c3e68128986306cc3ad4bc7978e0772617c3f107e62312616c73f0b0e1d6a615c73f18531a5c3ac4c2791de21842f44c25878a2bc2611ca1d0efe26a2610c57d183f1a4c38c8756983b03540864c1b8982154c2674c1982ea15f42a748a391461b2a60bc36507d60f141804c1589de0d42609c83d0f79304643788111635303e10c896a981b00f401d815298171ffc1404c05980a13da604c11302a5301e11f87d2980b04f424884f098071cfc5fe4c018bf6180417486b297ff1d5c24fca5d09c5125e24f849715d12b2638d8ac897fb1c64349875897f72eac5fccbed14312fde3d7884508352fd627587688b4f047425f850d101e205c11f87d910d6169a5f9c84f11792fc60778359066a20543d8805d15fe03bc1ac8335102e20543ec88530f620d642868a6500ba183c58d827d161a074412388d28b4f225c2d384ce97df1a342fe4bed8e0e28225f2c6230bf92eae3828b48972707040e4854e9207002c4814b7791960cd25a4c70d140d2ba62c0858714e1299602b81d902ad28ae02e860f0501081e14b85d3040d2706028827c937b004443f49b98986133a3bbc7890eee26aa4dbc71d048e1a5c1a18a5f0eb126ce0778332935f299427a49ad893629c24ccc649122b000c401829e824f033c0c18a6f024d243638e832706b22a7c1a188ff848e23fa483c8850b19240e00980111129240614a8a3491ff090c59f48e98e0a1c2c4c148dd87fa135246bc82310ee139a46ac7fd1179234e24387c90839234638e8342919f0c9c123829506861bc41c041bf837e035c0a1428587560234162416b82d60a140b648cd863e22dc19988cb944a2072464c3a507120f9c16548c780de12d406348c181f62c8a191c323064a1e8245fc311154922de18f8344915f0c7c1a148a585960b1433586770026002c11d489d8e422d2244dc3c91455226639c8ae8912f1c8c5bb4015921a005244ac9111131224e47f8896910f241c44a487f9216224a41ac915110d1b5e480887e87ef01241fb46b185d61b5a247c0470d61109624784248843123c2104423891e108a22dc90310691076243841c8837121c20d4419890e106220ec3ef0839106e1f7841a88330fbc20c40138026116a005c00b08b50046008845a802b26e400a4899937a005244bc999002922564d98014912726dc00a48879382005243fc9ad002920d64d7801488ab115400a43f787ee0052227c44f00290fd61fa80148f5320d43d44805906a20123fbc8350fed1fbe41a87ee8fcb20d43f247d1906a1f42226c88708990276443809c8007221c00147e3910e1f8a3e3c8b70f8d1e8e45b87a28fe3233c3f84845919e21123e1c8d70f851f9e46b87e68f3b235c3ce483b91ae20ea3d9c8d50f651f6e46a87da9083235443f483791aa2102404c8371011216e469885a909f234c427480b91ba202a068c8dd01a120ae46e882a8f4f224c3d34877912621da429c89310a51efe46087be85bb230416e40279182009a43dc8c1117d218646088a490a32304428454791d2151a103c8e9040d1c9646887248e07232c381485f919a1c0a42dc8c90e05202e46387028c9b22bc32645d5913617523f8c8970ba91f2e44e85d48f8f22642ea47c3912a17522a3c87b0a8d11be42f846e8f7f2184237444d90b6113216ec80b05b9081e3f8820681a31f2c068409d8f8e02723d9c7bf01391ebe3e1809c804f1ebc01347a78f66009a001c7a700051e8e3d180028f531ea400146d78eca193c36b86b296930fec5a444298a0a10a25a3cb8d17252cfe01e8b3e8d3b122c34e4ae387e62d1a553c49315c52a565538a9496ef140c5f24a1f8e42287a56cc61b17552a7e1938ad894970d8454f4251807e0942092c03d0249094e01f82528bab0fcc2ea43ff87da0ffa34fc48b0d3d164624485908b1b12242c6458f8912163a200c3ed0801017e01d805e883b010420e441b8082106a20cc0410831129624284a4825300f40944127807a049a25ec62116ed103e1fa840e80f3010c03c4075808601d203bc04300ed123624684bc8977123425d44b9891a12e20a1c045028504fe022813e8d630b8c5254267808e099a2d0c4930d610996023826484d3011c134449189221682208c3f508211ace24986b28b4712442d1442587ee1092210c3f708411ad624986b488470fdc211416180860582570c49115c129960228a6497d72d0c3a54be98f0a16642e44be7883e17ea5f2c4bf023a1392576c41f16951f163e2809c8f9b000c57687cc95cb159c5724be3864a0c8c10e87a08f3b1e740014be180c60a1a551c6c90da61a4417d8a70854b0a94163416382c6031a419c8df0e9120a641b88328fe70e0c407879b91d220a2060c0c11545088600182210f3623543f948c591d22312181c315060602925efc0030baa1ea441a889c97bb04ac06c48b3854a083a42ac0f50f3f060c001879f0fbd1a76226869d10aa235c4594bdb85d60292017c06d171e05cc240802f012d2f662be84f097af2cdc1994bd588fe12041654b3396661d2a5e9cb1102d92f460398172979f11cc23f86ea979b) (ReplayFast.packedGroup 6 0x1db44fd43b9800e003c11d40d78c4a097430187090e162bcc2fe835100920bac0e280a5029e084406b812d026a01b4210828f0a6a03045d18172829f0a2405e828c81af189412e870b0e0e2bcc2fe82eb0c0601241a881c5014a10ec3988b6d0e121c141eb8cc50776035c1868b7b05120a3c015807107ee04ec21040d78ed6044c1dc80d70d661e3c370828f009624ec4be899f1252053c286899a81af1164328838b01ae065a21dc04906a213bc21d8141051a0a3c003800f061a08f21ebc37f04ba18942fe82eb0c062bcc0248351038a0294383870b0e121c143b58b6d0d620f5c3c9879107c20f9c359828f0ca201c405b82cb126a27dc4ba8321127d25d63b5897914f6246c4ba8c6512fd24fe1c88925066e28a446f8b5d141124d648b893f126e251c49a894b01de197c44c492581e6039c492414f9a660754073814f0faa28e46984d33873e26a2698c9ab13522d6e3998b5a9a5f097431285fc9a5b08d411383f70c0110ee21d842090cf219c2d648a7882e1c6c2828583114e1bdc37e8bfe8fe70c8439c87f315f934ae02e851102ad34a617282e7041d349e06a854e9a4b2d0c3a34d2384820a1a690c49d0b59347e18b8b989a3b04b45434d1b826a339e28c84f68ab315646734ab386ce2aca68cc367026205c216ac2d705aa17aa68bc0e10665077e0f781de9a2b1a845f34d1386320db41444d118d4217f20efc1df014931de5848c7717cd343e33b823115b20b3c018871308fa103a577cbb915de343635381c90ed1342e66289969a1328e451884cd0df21d3a683c30f0dcd341639a865b0e91340e2ad8b609a031e4c0f983ea94af140c08e831f01de295c4d94cff86ea1e4c3984cfd9102163a51ac247048628d267dc41f156231e4278800f027f071c09f4cf9946e227c1a385ed0226105427b4cf787fa1342643c721023a142420b8cf509ce1c0437e8347190e17b267ac72110f221d43db8861068e1bfc2f64cf38c3a21ca655c359195531d6297878f096210fc223802d00ea02ec05e8c750b9a33c62a48b4699df0d1c38084e694e71d6c53985ae9147228c3ac4ced81be03b43ce4ceb95822ff2674c6350f221cc22aac55519cf1cdc3a54ce58e6622e63a388b9022129a63498a688f5b1eb42d64ce385ee2cba670c1ef17312cbe597875099bf18945794b6181de2d8447288df103221a45eb4b6181de0f3c3a589b30df22d8266ec0db02e5336e3b68aea99b313142c4871b0d26105c5ff4cd78c161a543684cd58cae1cd43a44cd38d2e1a445384be386722f8c1994b4f897e156c5a74cd1897e03bc5a24ccf805200cc1464765805a00dc14643d78eca0bac1eb4ccd87f610c25f9c05b094233245f986d094d32ff453485ee9997032c0924cc98c12105c21b4429912210a42664cc78e8e236e46d85ac8f5b1eb42714cc58e0e265221ec43d03ea05c22d9c49d0b65330e07f81a6998313dc27881c701a604fa656cbfd0dee17a240fc823103e21dc4768cac997f109429084228f771ecc3dd8086997b05cc069814290cf219c2664cb58e7632d265dc4bf09c532e60898170996f09fc0258170996b1cf45384cb38dfa17a2658c73d0ead26b625189ac995f04742838b2b0e021392608c0ef182132b627286f9159132ae38086f311fd169e18f80ef0b4e26ca569c49d0c1e1b42453c5e9114e209443b88ed09c61be464241118ee22b4a085c10b000e0442654c375194f2e640f7831707d5206e1a3881b02a5329625f84cf09c6328e518887097670c7c1258355176528ae17b8a2a994303bc4664c9f8ffe28aa64ec8c5101d326e0ea8150993311e42ed4c9794be2ff264ac22b046e115a649caf5068d1d363a688b90d9d324642d88de991f143418f80ef06ae2d145298332991b0b8c6464c6d965631b444b4c8d841a0aaa183c31b060d322e28e8b948833106442288568f9317ac2f482490f921062644c24b160e17bc643c86110410aa6154820e8d571aac2cc8a490b991b2e57588b90d951f5e3eb888e990b1c6c2c1875699071d24640c8b90d9131fe28584d518360fec5384c638726318c63eca3f169931ee18983ad07d531e630085fb18ef0ba41324c758f1e12c429785ce98e70e0c0678c7187020e0c32281830fca217262dc79518b531be32f82f7166131b643b882294eb29d42d64c6b82762ac2549c50315253176286855b18ba1d1a632ca5111b63192634c5031751076628684a303b22aea323c6471189319e0bb81cd033d312e3c28c4a98cb143c24e81d51575301620f85fb0c02301417484590d65318e1ad8c4098c314345a24c5f82f6151a62ec8df10d2135262dc4b10a36173a527c311149d31662be8ba498af06c40dc85ae94a31ce41cc8a5098ab06c40a94b15864e2c52629c32702320d12628c6fd0bd922c613085fc901b08543ce42fd901a0bf2332c665089a22c24dfc7dd0305244e48989bf14e1313e0e8811902a9216634887588ad721642b54c4d836a0e0a61dc3f107da1332580cc3b07fd23f658088fc981b121424586c88aa730342a98a70984b01640ab435f86be30941f5421b80a2086a47fc34311fe0d12625c5990b95312637c87410e8630dc42e4c47850207fc13f44838122120a622c57d0eb5310e30c8be68cf319fc33c4b3b85ea0a024e8c27d02262cea4dec05703a6055a33fc6730cfe))) (q (q (ReplayFast.packedGroup 6 0x13c2031c91100e2018c2118b8d1129273e506832113aa24444e782271732083c6018317052623cc1438829016e2b7c1c68393071e28644b686818d020b3a4e7cb1f13aa244444a823517320c5c5f0476593aa244412e8a4b0c36273c58f802b0bfa225469686b30eca193c2ed4b6d845e2f82588c9d5122209743138b9900e20c5c1474a8f808e2602525c25d0c4e2a3a20cc5830b0210624e7c227029e2e62301c61b0c010b561ad8980808f34ec69b870713420d4c4b8804705aa25cc1a889cb0e0e1c143848d35084e169435b8753028a0f0c501862501ae180c30081df014a0c5c4bb842101ae18941e183bb163e2db435984ef08a61164398857516220f8408681aa85ab34d469e8707136a24244e687090e0a277416a8a08808f1c1c02387298e0a2822182c705141d011e38389a10e0e1ccc4b8825d1a6a109c023842304aa1274288877106a61c244ee855b14061c64349860914ea33942be865f12d60c1423d89ea860b273c5c684f110fe1ca44b48b988057292c12c83051a7e00ac1444141939605026a0c049084134fe0508077149534ee1ad8d3c9a6b34d469d8d3c980b14846024d3b86b634de383895e99531e241da8ca89a6b05140358a4492e334ec197c98106ae263a16ac55b0e66127428887710e321a4c3048bfd19ca29d447588f111de195c32e8a3114722244430887b065e076436886fd05aa2ba24a8c95312e20d644a8495386ae0d6c4a94c1592be25f41aa898a914f18243498771114d2b065608c0297eb095c2fe4b2d801e2cb25c6c13b09f52db612e85fc92e707141a8453999be09740248c1508410afe38382bf134113ae399876f0ead0afe1a9877700d61c2c38382bf1a7e352215fc6350632352c3c88b8d0e620afc28e84211732337c4b984b71a6a0d4215fc7090c6a0c646a587910e6214e415f84eb09de25ce18c8d4b171a0f0c5cc834f051e180405f84ed8dde34cc37644eb86a225cc27d42bf8e0e1c1431a83191a961e445c6873109da13ac1e1835119be0f145cc8d35092202fc25780c308b20a441f586b50dce0afc3454ae189ce1c0e43b87028c9b1a3c14c864c955712fc2b380e916692a6e1e3898a93cb17cc3b4487390e61a9c5fa842093970114023835093371dfc6a14977851200ac1474969861a018c474c22f052101ae035896f0eef35441e38b6a80d701ac39988e91a920d5c4b4806b0e661dda4b4c06b0e661cfc66283bb155501ae6a4806b1a9d1dde382899088f7141c3b7847a88b71c2c69e406b80d6350a141c25d06a1052635b8d5682172794599406b82921dac6b38d490e1618e41a987050f22266c6b6850d07ce352c035877708f625a44bb82230216356c1a889cb0276116a085c231044635b4286876b0e1216943a98639050635c42908a9b155204ec5cc84f5013e0fa41f08ae1092203642a4810b011a06b24bbc3530c722db24b4c77712d225da3bbc79106a618e43828d410eee0a224bbc3530c721c143c8806b0ed625dc6b7821116db2db414449778c7225dc6ad870704aa08f45b6cb6d1a6d01ae3b583530c7201ac6b28291042208bc3bb896912fa35be28683211add1dde4c18777142925a61c9839712d135ce10b87a09adb1c246b04d418f220d4c3828983142a35043bb8b6c82930d4c3848d671a9218e439884fd0a4205246b6899b877633120a4caab133a1dbc38d8149133535b631c83530e0a1cc429084fd0e0e1c246b38d490e1635b44ee8a091ae325f41c980ef169e27aa6b7c0ef0ab635526adcd4b1ab535b638287070ede28226b5c7311ad31c1c29789f69acf357431c852f19fe350a530c41f17ce2984278432f8e66156c1974d6580d6328e11a8290911713fc2ad85830e66237c44788ed0e8e16b435e8c8488f71c6c0a4c5830291052e07485671665052625f8149029a052c6518b448293141c2ad85af1116223411f8a310ebe0524634441388f6104a6b1c0ef1ac31c1c4ee4d5f8e0e250a6aec70713ed308e3838a0293cb1c046aa493b96e60e4c49d49d78efe25be3838a0a8eef25bc3bb8c2292df0d4c555870913ca1dac31c8d4b0f12275c4b78a0f04ba356e1478071173125be0778211077633141908c0311e6206419b838f141208c44b747878f0e1e443c48a148f0f26943c389a89aaf1c1c6ab4d598f1e1e4c4d24d5793421e445024d5592760cda651cca30ebd354e4c28357132535466a48d4f8e1634ea4f2c99b0f122792172c2e5055535363b7893b16e5352e0218047051d25ce12e8cbe8d8f1c2c4b946c18e0a2fb2197cb45065e1d2a35fc7730e66160c3638c850d821afc66346c791d623c451c88910e8e1b1c2d64d498e0e24a26a3c99f0f2227ea6a2c99b0f2227826a1c7071341350602389d713060d5c5cc89909a7f262c1ab897c9a7734ec69ec70712f934ee1ab8d398e0e262a69bc0471732262638389ce92e725cc4c44d358dde1bb41748d338c9e1ad2698c327069525ce4b98357123d319631c8073052130061f883ed09a52db631c8a7b80e20a424ffc7c50fc229c40c18741070525fe075805302ad0a7642b829d0f5d01e603c8170805305b4014817092eb17dc211493f92ae0d6c48f45bb883e2ac45f384f10c023004022849305d2166c2dd8453014a111c21f8065082524ee40b8a2910d6237c5f549358ace31a21ebca0113fe) (ReplayFast.packedGroup 6 0xa8c565838b03122b1c166895f05820a8c1d5800d02c608a416288bf16ce058a1a4c8bf1341058e1d58acb05460b0416689a106922b2c1d582c105460e2c0c48ac70ce20b341e08163077630544be898b1406282c5dd87330eda325a1ebca6b146e2eec4c987330eda2ff21a4cacb002619ac1d582c105460f5a1a0c3490dea0d0223ac3ab15960a8c23a48a585460eac0b18acb08eb0b0416689a082c70a8c16083ab15960b340b18a06850b0d544c7416385460b041d5800d15962dec45f82c5045222940b182cb050a0f046808aa70e5617f21ebc2cd1409058e1d58acb05460b0416683c10ce2058c3998a0a82c7003415183ab058222fc162822915962dec45282cd140a285c0068d290012003c15183ab058222fc1628229159619c43a28b39035e04341e08b7b114a0b2c14283d708ea058c3cb86b10e4e17f20b1c3eb02c62a921ebca17001a34a4004800f05460eac16088bf058a08a456586710e8a2ce40d7810d07822dec45282cb0caa0a1416680130c9e2a941eb80c709722f9450343d78e8a0f5c025806f0c0a10544af89f71a9e21344e38b0d0a1627726a7ca390e8e156c4ee4b3997aa15d250bc00d077a077a408c0ef0ab614343a388e511be20644348b3887af353c1eb8a1682a320440a843d78e8a1dcc1eb4d5b8e3625ea338c3ab15960a8c16082cd1ab619c45044d5b8756003415182c1059622fc6ad89a896ff2dfc3ad4d5b8546003416083ab059622fc38289a69ab30dac5854d57987603943ce4ccb81de24ba3e6c0f501ca1f346654ac7801a2df41868ac69a530b041d58acb05460b341eac709140d0b3611583d505991a163998ac887b31adc4d5895e87ab19bc6ab43cd863e2caa160c2a3001a2b2c1d58091011a004c55283d5071607041e683d91a520bac16086528ce31a143388012914b0b2c33e88a49aaf1a0c0094d5192be280c3058a049a9f1dbc1eb49ab940a183c4e34285841208341428aa4933f149429a8d408efb26ac3be899e9a97016c5a84b8588a62e121e7ca2514720f3c1994d4781e20c8a565c3ab03222b2a69fc0ef099d34ee06f89b88eaf0bec1798ae88d7b1cf42c087570d7a16b269bc55b18c534d637684750dcd34c62ad84d49a5b0fac18e8abe9a2b28c451c8d249a1f28c459c4cf593161c1c4c74ba18e722dcc51f874e85c3010c1f582e1017a2e82672c0430b32173405f8abe99b31f143e7812899af1adc6a245398a721cc2669c567097e14045994cd1843a08543d04bef84822fba65fc2a70cd61a843294ca18aba03cc25f84ff16c52fce1b9806d02d10aae05082aa8d570bec5f9449389261aaa20cc35719410fbe1f7841898ff0c3c68745a786ae169a4ecc3f113b130362ad876f0e661d2c46c8a6b15912a8e6068aa28b77146c2dd4c01980231fa155c049055522761f6889c92eb0d844ba48ff86b223fa5f8c31f17e12086391882097e7183c5f946ab8f2a1aaa24bc489092d26b62458cd2890b12144d64a35807e28d2655c3f1195532be3918cae99131c8464446cb8eda1b2a5ffc71b17fd2ba62448ae8868f0d5c1a340638e3e018a20cc48908312d3e27f8b4e994f0d846534c1186b63042619c73d19b1276601e8c32922727644894aa193962a82659c61b1a592cb60068b2c80570d840154b5d87322d7264dc2f319ad295e1ab8a5698ef186463b4c758a1a334262fc63318e91d0e3a18c5e840f0cac10342a58cde0a922d0c3590b412db61868b6c98cb18c46b24c518e3a34c206bc36901ad1b1e0a286c697c30de463245478e7a151a527c3b1149d234e02088d296ef35646a342d585aa258a33fc61f1a2919b6336867e920727544814b55809232fa212c0490849108e0248422854b08ac1524b11841a099a1a3c31f01de2ddc1a3485f96561edc42f4af78a92168a500ca2515ed25c64b88a00959f18d43984a8f854e0e2a525c7730ea1273e08e85071935265e24e8609086120861a38cf51042139c4308c508f1f18d43c787308b43092c2d049718f2626aa3b2c09f00da050c0b845a18c1a321a29dc50916aa0542155c5a1084612cc2e685c503e228b2105c3bd0716082c15542e5832a003c22c82e507151086304841700c5101e05a80b30d9d018e11f889f1966139a023c971008e269c03183bb132d04ee3868a1880c7011c547897105aa258c5038911134e1dc42d2814506a61cfc031813b13e210843188b11141a109460f88eb1462101c3b28071088a1c4c29d47658eca269a203c3f9080e278c0778a928ecb24444ea8b98884327c448889c90842229c506814d84ba180a09dc0630e7e011c547897105aa258c50389a70ee21adc3a9814506a61d9450689cf0e321a4c60f824104aa23cc47588f111de20644148a311122218409d89751392144430485b30bd6053437e87130e1a278c6308a1892eb275448886311732145618b8a7a82770c841088235046222544b6813b071e0e0c0ba80d901b60cda031ca8f0642011c4b882d512c6281c48889a70ee21adc3a9814506a615f42c189f10eca28344e7825500c6084411a8231112a25b409d8b8d071e13d421185151806278c47980ef159d018e0238971134e27544888b99008e281c389804705aa258c4b883530b4a1dc454789a7140e160c4f881450ea61adc3b289cf04aa15f418b8063052218c448889750a7e)) (q (ReplayFast.packedGroup 6 0x26a41e3830493a3001c505497194221c7c4fa477d92e21dfc3be497793be1c7c4ed452f8a4214bc4bb49c58d4e17f24d2c1cb0aa22fa24d1ca030e42262a4c8c98b0e4627aa4bbc9f90e3e27a24a7c9f30e3e283a23acb97181e253a09fc13f09e1003623a800c85c311d4170497388ea33924b2c475152d258623a8d2c92bb11d468f495788ea32a24aac475194d22fe23a8ce0913711d457741df88ea077a3ccc475182d0c1e23a830686bf11d41af400b88ea002a008c47500210c0623a83008f1f11d445f401388ea004a370c4751731030623a80c08c2f11d455f430388ea0c0a21dc4751541102e23a8af086d311d4524434d88ea2a9219ac4751135029623a80a48337069c0d7854b03350c164c8872313e508a634182370816176a003c4750e3a001c4c78719141a0d344b1825d045225cc4e5871b13e22c7c4d38a97140e09966598b0284531c74003898f069a258c1b089a6800f1c7469c800709fa1c6c38c822913da145c28e89df13f203bc18287190de61bc43b7855b16660e4c3f789a28453001c1a6871b04ca14741148cdf12b5099623a8007028a0cb413283690c4a09743838af30bfa272c4b9843b17b50996382800709fa0d3438d86f30de2256c4ae89650a2e1dbc4ac80ef0ab62ccc1c9895707762552003c71d1a721c640038c228057099463040078056001c30b83690c4a33fc3c789a4800f11d4015832d028a1c6c1a680070e121d4c382861706d2337c697862504ba1cc44e5835112e61dac1758113014a053c108833513c228544fd879901de156c28683bb1276342a19ac21106d2097420f86251a5e051437a82bf0dc20a3c0258cd701de0cd440b87d902a6143428789c48c2f0d3401589610c3a255c53f83650e6100ae1a6802b0e0e257c3128cff13410506379850f1a7d035e05f80c5051d00ae23a86b7065a051438d834d000e1c243a987050e0e05041b48d2f0c4a097406b8c050e62272c5af8b1f12e62a5c01583e107d22e6414789770d6602dc0868b85035d05061a6895e800f11d44ad836919be189412e8707165a01246a0814117ca25cc00382eb014a053c038823d061a0a3a202c6250c2e257a1a6c405140e1c241a6481390260cc2202c713069b1c642028c23069a27743838404869b1014383840504d61c6c38e8753028a351c4e889eb13160d344fb49d188ea2b1435b89ab01de317c202835b0e3a1bc437a898b13ee271c1b2879300ba143c38289d113962824607876d15ca250c0f983b1182d351e62f8ac5080a1c743b8898b0e5234dc3f74c058c46301262fcd4308092b162028d43080a1c645628c2298b718cc3984ac58e3a10143828d39158a310e3838a04958b10141b2871b0f221874383873113d6147450489dd13ee156c3b78c630fdd27461ad86f5066a205c40a87d90f6227440a94a6f94a60cd2420cc43139110164f184050c872d2450c44058e3a263c4d384050b770e4c3f7440581de1c744c7871b13e21c6450689a706b609ac0a286f30de21bd44d9880f102e1e6c3ec886b18c227f42dd876b0eda284c20289c900ba143c58d8153170206c42ab85670c860e0c3f7c3bb1a15190e067818314de04a2202c41f0a36187c33f84b115f2351c4818447080a11e456280bb00e916ee5038643134e1bcc07786f506b626cc40b886b18c227f43788ae5129207cc51488df1782154457586550e3a263c38d89f10e3228342dd89c91a02316c635861904c2284c44a865f081225b411b85da8b7711d438c8a0d0c861bd41ad89b31452237c5e085570aa22bac23486550de22b944a486f301de205c4358c6113fa20543d888530fb21c744c7871b13e2269c48789bb13a601742878b1b02a62c640d8811307f216ec2ed821109ee13d43f780490b36164c5e381dd05a21fac05287e70c82196c481896d095a120a321c9a70de603bc37a835b1366205c4358c6113fa1bc45728a2911be2f042ab8aeb08d2195440a87b110a61f644078a6b0e3a263c38d89f10e3228344dd89d309fa146c58c89c907f2017458d8a0702a606c42dd85db04221fbc0ee87eb0fd21f9c42086430b1a1d723f7c475014e02cc13c82410c0201245cc45bb941a26ec4e986070c2a284c66a885d0fce1fbc42181dd083a02d421b434d98be188c28e8d4f0b761cc41a68ab08b77188c38487070b75353e20f86230c01317e20f8c5e9a8f187c258843e9a53143c4e44d138fc2060a680ca0d13e227245848a068a730da429c481f8b06207a031c609082e142408e8062932f105c4cb41d78946075a64bc0f50f3921263d488489777037407587a891731274304855b0e661dcc45c4b67823a106259cc077050d2b6e20b84e2959719743a84ac78cba15a43a84aa78cbe1d2250bcd470671275664b83d693271be460f426595b61d1a106c20d04c900b601680749313086419c48d184960d0219dc22d0675229619388d08ce314642784475931227521ebc35517750d2631682331a250b361aa8a4c858320ac40e42298a5e14746a0400d914a00320b1c9dd01de24a2006c3ab05820a8c0068acb059a0eec4d0400d82c619c41d5800d15960a8c16082cd08ea22fc1e08b7d05960b145ea867d042208a455281ef035e036c4c5895f12fa30545028a03063e0cd41eb880e82c70eac0068acb05460b04166816306920b2a0b1c3ab0582) (ReplayFast.packedGroup 6 0x263426d876309fa148c4e4849d0e4a0c14277815d02be04cc09789a90e962ccc47288df11c603cc40c884f10d222444a484cd157616b41fc81b3101a258c30d857b0c06029412b803911292036024890f13760a144e5880d00b61fac5b743058e4a136c2ad8007009224bc5b586f30de226a43a58b3311ca237c40c884f060a01242ee8007125e24445b5804b1396258c03686168e4b136c2ad87530bba001c024892f16d61bcc378833d142204d41dd872512c6342c4238393169a107459988df01b6213c0b4804b16191d8e3b582e116d61e14024878314261de450c894f08ea26344fe855b0de61bc44d280db0ec6272428589a9166526965b58049000e24bc1e389110de21bd40b9816d026604bc4d289c9093a27444b182850c1e2b94343894912da0ec41e08617016e066a4e8c61b0af62a5a4e5c50b0092243c4dd8285161a2034421841c934b18645848be700de0ba4052498d96d601242184967873e25224a7c3e516d51d8e20f86190ec51a1e378839d18dd11d6024897685c31dac0038049125e244448789bb13a62dac37986f514361c7438d898f13e20d8c09a83bb1a160b8428f81f90f1a05b40b8802914321b8406d8393014e01bc03683511392258c130889501f603dc4f1894914a2159c46c88e511be1e6c40c886915be2dcc2698201043a0a761fd829c85c32dac0038049125e286c38e898f06c61c6c4f883bb1a1604d43b589110de61bc437a89fd05c213f428c89e3087a28642ad839317822ccc46c80db01e61e6c4a481eb02d21b8405b83e1171510f63868049140d0c1606d816885c301244fe8b6b000e24bc50d871d131e0d8c38d89f10776342c09a876b0de61bc427b841f13920fa40b6802901b60d44130889501f603dc4f189490a1615741c88b330c8504ee0fa81e3014901265b58049000e0b8409d8707060904ee4d2813b0556263429281350e62272c58e86e1087a108a170c4750d0e0ddc4a785250e622794360868706ee253c29287310c461874312860708ea0f1c3848707065a1bc437a89c712be28144fb89dd182a142c2ad849d0ee62b944a181eb12ce2e0463780db12d605cc0b683b105c1259e1c983c11989253e23a870713a11a1e3838af288eb001c3838aef129e2bbc00389a50e0e1cc457984930d0d01265b580070efe269423a813b05562634292813509ee012421183e90dc201bc0b84475800e2dac3bf870708ea2b344a7c525125111d65b58af10e0e001c3bf89a50f12282449484750d0f262c38e8a0a88eb259c3c4877f0f221e4c3b5894f026a0eec6ac86e107d213d46628263013e0f9c1f0816d02e2124406d80b708a211643438a3b08ea2cb644c8b8712d52bce003892895e31dfc577c707159b27ac38d8a0a934b0ddc1b289a4958b18846834abf8cea2ad63338902954b167c3b44aa1846a089c44a4a9b8d0619bc481437986f214943984a9782da05cc099806d01491d8e3b185fa94ff002c008801310fd1d8e3b184f0949307a40b48a1581fe03dc44a429d8de21bd41c1838102f205ec0bb87a10539284609a8282941f2db41868acd112927ee2ad89a293f30984300408984aa2ad201cc235011200e2406c6f506660cc401080e5101927b6030817293bf01bc052498d96ca1c6438e898c934b24cc38e891c85070d9c141497180ce00a40b780c100660a1a4a7c25d1ab124ae31286390845124e6ac85f716390aae4b887190e3627b209dc9330e3224aa003c32d000e0aac09d832f0926286a297c7850ed1124e1e389a688cb27c438f8a0c886327c43918369878e263a0a0c465086104ee4fc852f129e124c09d82ab1222269407787850de61bc437a83c707820f2430b898f1a160da43908723072628f450689f1101e205c2cc879b10d61da41c186ad02ea27ec2a88b63028213f44ef89c893f7166462584ad0a9e240a09dc13b13f30aac50349df883e2e524cdc391129504ee155813a929f14bc15580070de61bd450d89fd133603bc2868a070e1a253c50c49a58556268e38989e293370aac4bbc77713c524fe18e84b5168d1dde3898a068a5f0aac4d344938556001c50d42ab800e051438382ab0eee282a155c977127e0aac21189fb1916266a182c3c713450aae6a18977127e1c2438282ab09fa1484182852e8557350c4bb877f127e1c24382899b13f6259c2cc861709e21da425984930555266e38389f70d82350c4bb87090e0e1bcc37a89dd01de14344a7c55b13522d8a182c305129d00ae2ad87730055259e022804909ed24fe0038145065a27ec49f86251a860dd44cd87310a4214e44b387771aa5259e4fd893f1a860dd4312899b0e62147427e8707000e282c3608d6d01de26a44fc8d5c92a71c244ee493f800e05144d2835b12a624fc1e38966934b27ec6a18977134a14741e387050e0e1c2450486f3131627dc4ef8c8f13b926966a189770efe283c4fd87090e0e1c1437986f50e62188c504895f138e01741e389a513152796645859913c9283e38287070e1205144fd872d0e56350c1b28cfb1412001c50586f30dea262c4af89c700ba26964d489dd01de143c6478b57170226944fb49fb92ee1c1c6a189d193d61c8c54d430593520c124cdc99b12ef1c1c4e8494f92ee253c07789f98ab62e024f4c79d1102164245fc8bf0f31277e50489a113530e4c1e08d0a860b)))) (q (q (ReplayFast.packedGroup 6 0x16844c54b858406094a5c0c05d04fd2db651f833896cb133c5afc6fd0bd50c1e0348b9a830f18dc1838a7b04b20a2209bc137030e036253dc637060e29ec0524b37826605c2588c06d02e52c36306896295f312fc2808ada95e7155c3a546cb8cbe1a4c3654993946e29ac4c988a495e30c9c68540318062103a56ec03d19b1297652e8adc956b03b455a4725846e1c92577c6770ddd2b365c48c0702a5006600c87ba956b01440ab4ab38986231229cc6250a712a1e26084c3030529065128d0e8ebb0c943ae49b186460cc239ec73d0b021d6a1f8c3f107da26c458c8920942f0fe41088bac9423016c51a49ff8d26227c5358cac91b7236c4a0499397de1d623aec0e51325122e24584890eb9279643d86d08863160c282843093c328dc5358b7f116d065e0cb838a93bf10242ed49d1903a22dc08984f49397234c66649b9935a32d43ac49a981ca26e20cbc1c1032d26960c68a8f0021121624286d09327130c5b1498d84962292222ca95006e1112024c0f7009126160798a3292e700c42084049825e0122424c8490835256e30689c892b3036c5df494f89fe278a482c6351209251e4c984e4928b2a1c08383f6927b097430d8cb315652416183828e91e3041c44a408980e60d9c3188089088e11142048aa9025a05c4061843a8daf229c36b48db928a251c453893c908f0a4c107447588ea0c9468b43cf8ac20f3a420c13502de05b405d843a901b07fc2f647f5914e27823e7c8a700291de634c85ea84a31e743fa825083d301b40f481688ec71be462284fa85a7159c169474d81e6328437d8b4e8e4b19dc18182ce8deb28945188bd68de30b8c58841258f9e0492021c04313bd1a1e2ae80f3175111d666884748bef160c65d4487890e2fda297c03d00822e244824475942e0cc221ec49109f5041607c8105112910c63b88d208853256c606895886d312fc47588f1146221dc214434181ee03fc44343058a4a269a169c0f30e662b943808b3283372b940798b3682b731346394061800e356c4c24049831a036201ac4350162017a003cb6b00920da40038049125e24445b58061143600d41e4813a806b012401a8a06807312d45dc40358336136c0248061143610f450c8039000e24bc488890f1376274c5b586f30de21bd41e583c10c2e342c053839302b6284c01a84fd14f2146428f89c913c627f42ad8773093a2ccc3a580f301ca236446f88e30f3621a444883810706133455d85ad07f606cc2a289ff18e20b4c16d874c82b724442058778806b012421e8a1916d6018450d83c11a160e4c48886170796066c0ad8007125e00d41808965017a25b44b181730432197c06d889917421dcc2a88340806b012421e8a1916d6018450d83c11a160e4c4888617078e066c0ad8039000e24bc19686f10dea0fac38989e3060a04bc21889fd0b322fa44b985cd0aa205cc29784ad01b606942bc810f076e2be411b80350bf217cc2ed82650caa258c3a78285148110c602480611436066c5b58763139210f450c83c11a160e4c0ad86f30de2156c2858773134a036c59943058092001c49780611436066c5b587631392056c21e8a19007205c44b989fd0a161dcc182434197d227f214ec3a71a15066e0248b6b00c210c450d415b8092281c0248007125e2dac1b1898f0e4627c40ad851913c610f450c851f13fa156c53c89c902ce13f4542896306a6018450d803912221bc437a83c10c2e0f741f18d0b0ef20e4c5098b810bee183c3b9849d01e6236434389490f3625b40468b8a82b70124503804912222dac0308a1b0c2e029c1e08d0b07c60f741e58475000e24bc1b1898f0e4627c421e8a1900721d8c4e4877914261c94089812f02b620344fe8be90aa20a742cc85cd129202e40cd429d872601245b58007125e0d8c4c78a8512c60d4c48789bb13a61bcc0798a3d101e205c51b879b10d60d04269824307fa0a72406c049000e24bc54289630c1e0d4c37886f50ee612745728687129225b4046819a8ef31a9c30a8aa50dce34d455a47258092001c497806114362dac1b1898f0e4627c43b189c9087a28641e08d0b07260f8c23a87250092001c4978b6b06c6263c39184f513e11d8e30c841f0ec62f9a392c57d0b3227f42ad850b0ee6127446d85f78de21d2c3a787730caa284c30a8bca80c3012421e8a19000e24bc4888b6b0de61bc437a871d0e36263c4f88363026a0eec3928d0b072617dc27e85190a3e278c4fe876f0ab62d3459988d901b61e6c0b486e1070601840ba835104c2036444a45f7809210f450c8b6b000e24bc38e898f06c61c6c4f883bb1a160e4c09a87250072244448789bb13a61bcc37886f502e200a40b686e1017a02fc036806f01b6258c4e4835104c2225406480fb01ee278c58e84f5129217e42fb857d0ace1bb4509876d14a2236447288df0f3629ac40c886907061d745b984d302f61a4466883fb10ad1d8e3b384f08cc3198404282bc8e4b24442bdc1f50dc113be18e86ee807301245b5803906d3283438c872105c30da450d4039809200e4503415d84ba2574147403980922dac170878513fa1de450c84750ab61dac003892f12221bcc378803903ea07ac0f180a512921abc079839f169e2ccc4f8850b108100e60248b6b05c21e144fe8779143211d42ad894f0f06284c2ee876b000e24bc48886f30de2) (q (ReplayFast.packedGroup 6 0x26e64dc895c82bb05744ae428385062572202c40512b91bc62ee86f089f313e44ae426584ca257229cc53912b934162ee8d50997f32fc4ae4ad195a225725bdcb7b12b92986530895c8c07180c4ae487390e6257263fcc7f12b92d562ee8b549137226c4ae4be797ce257263bcc7712b919fe33f895c9a0734444ae4cf39a1a257263cccf312b931ae63c895c979731ac4ae4b0997962572458c8b112b912f625e895c95b32b644ae4b0396062572558cb0912b92886558895c84bf097c4ae426384c6257212dc25b12b917e62fc895c84af095c4ae426184c2257220fc41f12b91aa6354895c8beb17d44ae46af8d5e2572356c6ad12b91a86350895c84bb09744ae463d8bba18f22f9c5f312b90cd62ee83348c4318844ae461b8c362572312c62512b9189e313895c8c7f177431f46238c46257230cc61912b9187e30f895c891f177424742678bba099a134c5dd04d11816302895c8bff17fc4ae45fd8bfa2572300c60112b917ee2fd895c8d4f1a9c4ae44258bba109235ac5dd0d6918ee2ee863a8847177421149119442257230ac61512b9187630e895c92172444383890a8dcb199c3724cff863218b437742138aae084a67dc391130911de23b848c99db004c15640d581aa2c92501c7391405339617586b499c70e7c2b386f499c30e7432f8cda99bf01cc2bd8b90819b0cc439f80cc99b302bc21b4cd789460bec3694ccd94d61a1265ac1eb06e601cc2918172996701cc1b982909723148c5c84caf8f1e0faa431c73710c532b61ce865f19c532a619083930661329e1d381df19470fac18e834c98e70ddc6394ca186e6127a64ec4b5014218dc3768d3310f92a9e0338ca294ab0844409438586420e12506c3770a5a1cc23adc73f0eb5280e1cb8aa692bb280c3838a0c928b25741f5450790d2141a09ec38314aa1d2206ec0dd02790a36039862705191466039851906ce04d468d8aad128a05ba579cd0515e611f442b49df8c62277a592c54d16490f364328a370799322e00383210e7e231261cc12f09ed2bd62b087731871127e1f581f5069907fe0ff87610dfa127a480c73f07062b7c0bb8179120101e61eb8af5169900a6014807898e718cc55c4c2783ea0faa4cdcadf1a1507fe6138760819b301c0108adf07061d643248201019a2452065cc0700422a7c4528adf0eb2032c0ff8998930718c450349398e121dda49bc9371272266a49bc983073224da5cdc32f023a2e6a4a3c24112e51c6e38d823f14d6251a630c69518bf09242f74c5980b6313617d827e98971cfc3ac4c45843209ea410c4171041237639c88c4903f1dbc40f40ed81da23725c0c60d1701223e4078a37160d13b605e80a1096a13b2283c88f0a0d0dae1b585250e62187431984231639207e38e881e85e70bec1798a709873197c1d0875097d728c451c8bea984712d43764bb184320c7c1aa824b17622bf2423c241108d2ee61c181b70eb51a3e3478bb8982f0a9c3c782ca83bf0ef40ef4c0f8a1a340a603c38105b61d62602c45108b21a2a020c4e509c6048c0204bf7863e2b92577c62d15dd2fce0dc88b6975304ec5b546758cea1bba29dc11d0a7505460a88a32953b053c5d482888b672a742d94bef969a28fc51e4be983fe08825f2c70b130f1c54503493581d224d243ec4b510f919e60d0846d0e9d19b618f8321130d19a633686790cd228125ebc0710885217e39c8bd68fff1ffc13c452f8afa121a257c1b90b1d122639187390a0612fc26d811d064e0d14636885f103a208c24483f3105628c443b8381070614bc2574b7f8cea18ac37244af8a8a06dc32582050b1e22046768c38848b0c845b142138982133a103c213048a081a18ac4af062a2dfa44bc80f047e225a5edca9b12d92bce2b186630ea12b2e2b18aca88fb1cdc579432b86560a5c56f403188fa00c25ebc321193a28f2191c323067303d410f833886471e84191821715f9298e1a18345049e093459f45078a0e298a40fc11d0a0e207a52ec00d1a15207e2c1881e815b02b40d0481f903e2cac52e8cae964f2c9c19c42b98c920ae25dfc6630cb62172431c55709822cca252c7b310c612925dcc5d10bd1264e38e89929737039c4664b7f8cfa1bba576ca6b146e1cfc5bf8a9e8a87150c26284e28cb3001c4078a2514d6316432c48f181f623c23d1c3211a1504963d18124942301545084a6991960f5a083c107002927b608389ec93ff154463449d1942a2e6a32cc71d13a1066e2b3819a807703d46ab401980760062326c6590c991a1e27f86868bef13fc2fb49b98c4e2bb2245c48b1371278600389e090bf1c8c42f43698a0a0da235ec7710d791d8e38c8a688de71bcc3b1415d86c205724b8c71913fd0066054801885a70e7c169474d873e1d32002c00512e1124e292849288431c7c210464d8e8219323f9c3970fe52e861c98d6e919b001c4664725800a1c925adc76f16b517de38d85f695db148c5764b678e462d9a1a3c007068d25863c1896095f30e4c5d0488b8eda222a20cc0070831121e38f8af88083010424349a587562692342c76f0d092eb60fa8bf2916f001c45b4973800e22ba19dc3ad06750f6621383d885c711f44b9420d85c60832192c0e5027b0c941994045808a04f40524ba985fe02925cdc1af011e22525ccc8e718811fa60c187db0fd12e5618f89b29717) (ReplayFast.packedGroup 6 0x1e540fd81e71aa51b9635086e49b2702dc1434877907a215a2c2c417093a214c43b8cc909ce13a402984c70b0a1e843d74d9186420ccc4078a371655332e25f8501099d27be190839101e60cdc407881714d621ac34389ef0ee22ff24e6c77115a506e60dc8760920327344804c35939a30d2579c9cd15e50bce4e682f2977f27345df4a2f939a28ba252c9cd0949298e4e68a62942327345084add939a2b7200cc9cd00312f264e68bc8946b273451a4cab939a32aa3ddc9cd0f75056e4e6815a98e327346384c01939a30023e4c9cd0f9131264e68c48978f27345e348ff939a23fa538c9cd14e119964e686648ad727342b54553939a154a226c9cd08991e964e687a48fcf27343f3485d939a21723d5c9cd0f551f164e687c48f8327343e0409d939a02723d9c9cd0f65215e4e688568f5f27343d7490d939a2432571c9cd15c522764e6889c967f273459f42679996278a104c20904cd363e25585ce829b053412e8b1f1a8136360fd86e0993f03bc1ad8c9f066d049601e81b50249362e25984408b8f165c2e34d8987d60f141804d878a3e13c2491c3170a2a248c1484d85826625926c1c4b303f617326c0c41f0a3610fa6bfc5230b36029402184b3088d35f60fc816c9af7102c5a340c38b92030c2e24d6589621bba0dec5c50b9e06f40fd8d53814a102c35486ec99bf14c40fc85ce92030e544804a638e42298a40fc71d15d90106391804088f711ec40f43cd86ae0f325cdc32d173507fe38f81fe827b1ce409e4c078e7e301a5dcc73f177105461ab815098e70e7c6b24251807e094242fc00710bd318638c8d5296a314445a84adb8e3e2b6a62cc60b18c130e63078c5896230dcc58849458a4630e20fac1f51289312e38e8c4a8eb71c743ad4b7f86c6337a485c361121512a62548b7e972b0d5c5ca4ba98f2231ca49bc0a117510dfe1bf8936978b18b45e249f78f162daa3cbc719143516962d287968a6f169429b453f8b4a14fa2bac5a50ae912ee2d284ba8973169425c44918b4a12422bbc5a50aed17362e689f68b8f171c4fb45cb8b9627da2e4c5c913ed17162e289f68b9f173c4fb41f783ee27da0fdc1fb13ed07860f089f683cb07944fb41e783ce27da2c9c59313ed15be2b789f68adb15b44fb41f983f227da289c51313ed147e28f89f68a37146c4fb45318a6227da2e0c5c113ed170e2e189f68b7b16f44fb44ad895a27da25bc4b713ed12ce25989f6896312c44fb45b78b6e27da2cdc59b13ed16762ce89f68b2f165c4fb45958b2a27da2ccc59913ed16e62dc89f6895712ac4fb45738ae627da253c4a713ed1e063c089f68ae315c44fb41f183e227da3cac79513ed16fe2df89f68a4f149c4fb45338a6627da3c9c79313ed1e163c289f68a3b14744fb41f383e627da3c6c78d13ed326623f8c989a3f107c300413f8c46148409f499f8c3a1dec63c899f0e6131ae40a887b0d99274e1bb877f157127364e9870713992b9e1ce8ae697c70e9468f478f992a1e3c16349b197c6334407a89b0861b0e940ef8cae827f107c007cc6b001e04fa17fc30d05fe02926bcc231058d330620f8cc081970c841c98739000e2d345f7881311b228dc3cd8a6b019535de51c8a310742159c6724d7584ae0a3246ec32711b92c460fa8b1092c325846b8c1f50c2d226e205889a9adf2eb43704d6788f211cc2244d6581e6159c5b14d5d848218026adc615138927f61bb8731133e18024fbc9f70e0e27f26acc39f0ace1d426abc1310051289e1c98a269aa71ccc305865f05ee1a4c3b688a296ef1adc5bb4c39883e30e26a8c6a70ed1353e20a85e892030cac4804d1b80da05c261ac15702a6074c59f4253914a2a7c12981151869146628c84231a352446190839106610d4612e891106a2012c6044d478af60d8c1f5831d0dc1311617b8c449a6704c40524d2f87220cda19fc33f0bdd34b612d80a483ff1cfc34d81fe96a301645a84d21873e2d6a3c3c787168a2dda68fccaf093e078c1804945862e2e3a0cbc00f054600340cb490b9216251266fc90b19bd15ee485857a995f242c65748bf921622fa653c90b194d328e4858ca29943242c6504ba992162ea260bc90b182d077e48581de893f242c24f4a9d92162a7253dc90b14f5061e48581868113242c04449059216241209dc90b02752a5e4858a9682bb242c0ae4965921625924b0c90b12c1255e485895690e7242c43949559216255244dc90b11351e664858798992b242c64a435f92160d7a180c90b06010fd648583f488ab242c22a4aa992162aa222bc90b08ad1e3e485878e889f242c22746e192161b82060c90b0181185e48586168607242c181440b9216102a1a6c90b06990cd64858334814b242c0524d178e0e284a480c3951201288e1aa8a3293130e6c4c44189921611fc04781890602288a618c587186216ba21ecb1d026a147c21e4bd78c6e12d45eb4d1181ce343e1cf8a32827f04fc27b4d0d8afa1d82683c56701e60e7c3808337102e28a443588df19cb2d0c3a747018df61c0459a4aff95fe29043fd4c9d85ee2ec22eec5dd19c925762ee8c9c89db1774276428d851a25724e2c9c512b9264e4c9895c97eb2fd44ae414d829a257246dc5dd11b524f649e895c88cb17742324a6794ce257201cc03912b92b16562895c855717741554493892625724fcc9f912b9))) (q (q (ReplayFast.packedGroup 6 0x36c11e812d084e08440ae84d70f261c24383870b021e1c1445f828394162814504876d0505135e44a82270c75095644a8227140d08f61b383c3027611c40b8823d13e2095429389e3097e0d9c04483c3027611c40b483c71436243c4dd84fd01b6084437083bb014e342c50382330462089c4c0896d14920c841c78949066e203c40b879b10d633dc4804255847a0d9c1e1813b08e205a421384d70a6d08f627e84710a5a14cc04483c302760f1c1b383bb1a162ab4108816901b600cc12a87911a8e1c1c3858d610e0a0e3411e88bf14160aac4a0897b13e615746a642ab981a282212ac3c702ba09544ed87f513cd09561b383bb1a162ab44b7815d084e022401983410dae157415580db0e7e095420b858319490d066b2834101ee1f3a36bc8db1299095604480330422057444389f501f227bc4bd40898112346c1b387110af611c40b880890e5e1c6c0b480db09fa1b5c12a8241078e05741dd86e10a4a147c6858797143637545098a491ba2300c3498609129223ac477855d146221845b2472f94f2270c4e4471b86ce11c418c829101f718b431a8a06811315ec388836708e205c4044890b01f614cc1ef82910e36284c3168a068e3711c41b3857b0e2205c407d85330a4e278c2388367011215ec485815d078e1b5c388816902e213f407d81e90a660f7c148860707761b8438f80db04aa09041c684bf1376243c50d89c9020a29246858693082e26044a4873f0bde0c8445488a1103220a4518880b066e0e0c2688c370ba617440128dac83d301cc298817081f70574044857b12160f1c07d81e9056a1b841ef895d142507a607d84db0e2202242bd890b06ce07a438d86e107be01b40b882910a6e18d4502471b8e2215ec1b387070a6e2bca0f4c1e90dad1c461a786d7811215ec48583df1b9d07a6384857b06ce095447881e900ce0d3c0b441e983d2225207dc3c70112057407d8707056a282c45389c688cb1b5c41a40fb8dc205741e38a1b114e27241b381451306248a044c3c714de1194397825504b22a0c09d8c651a36057421280db0ed603ec3c9878d020a375450a8a1913022524399839f19a627240448a0681f71194397825504b22a0c09d8c651a361dac0ae83670b0603ec388878b0f1226044788dd5142a284c4a78949114e1a1c4e4886500e632e438d40fb97f21194397825504b22a0c09d8c651a36346407d81051baa28544c08967181903ee06d879101f6351427f84bf0f0e33344324d1988ca1cbc12c813b18ca346c0ae86b7114e169438389c700e62f8468c89649a3727c438389ea98cb0d9c09a8af39a361b82541c13b06ce2c44699816c8e5f0d9c1f38af28bc71e54509446586ce1cbc039846507ce0a1a232c72f150629e40ae853516fe119429880730af613f41b382550bc604b4098889512ca319450345e384aa12fc3b5815d06ce0f1c0b48a1b020a28544c089490d0e21942f18c8b0fdd1cbe27e876b02ba0d9c2118d230dc20f1c1dd83e700da342c143829104aa0d3c3978a49175a286c4a480db020a23c46ea873f0aba260429b83911bae28645968b331bb323ac3794dd78f161c3431d4d2382ba14cc28f87850f2a1e344e489f11436284c50c84170e6618243b5815d06ce1b841f3876300da348a6eac8f113c52cb62b38bea82bb11c40ae428392fa2824596899482bb05743128283140d374e50d876d1431374650987711435373e1b38af3850e11c603686e0882313642388713082107960fb81e501490c8e51c832315e5373625980a49b9707dc25985cc9b93095c68f45e18482181c34685e10bf9041e0898b5281f703ec0834dc78962173a48dc91b072624c26e1cd530b95321617a8bc697a314c45e844e599a21eba263c4c7024213922d7cdc3179216ba323ca6b0e76191c64248458836211442b4dc584ae11526e1cdc30b5d178e535823f0b061bf427186f70bc63212295c0730a5605ca6e1c0b50b5937063c68dae9b7f1e546d749078f4a241a4e9c62313a536f6147829104b6084409d8cdd066d36ee3be85330e612e0e3b98b8294fb1e5453e41e783f6079c05286a904b6299a6dcc21d01d62cf26dbc7931b312d0e046834c94df25bc50d46fb8a1a156c07788110df629bc5a14db586b635be1ce8c0e96a7001c5a94c4d80ae313263dc70514350b7e16f8268926f1e5463d443b972204d449b843a81f303e40f4c12d1add04de09680f703d204dc0524323864a0c8a6b2c0ff01ee20d249ec51d09e11f7e3198d64809b013414043878e7e0c9c48a87a1070e2b7c3ef85450722060a141c283025a24f20f8c1f1014935462ca8d509b67079c2cd85cc86370c6c4ae4db1814e298a6b5c5c908e61732366c6391ad5128625086cc9b5f1b840fd890a9b5b05e40bd8a2e9b5735042fd4da9883e2e7a6d3c51b0b890c0e18186ea89db079c0fd80a4887f12dc2e6402d896210fc22384ed005934360898d0d09e9366e3b78d9a9b4b12dc37048bf876222fa521c7391485368e6b689e29b4307cc2b785ca9b3f18dc6b24d9d80e20a2a6cdc39f0ac2204a6ccc3a5195e07ec1a64d979ad214746a045c78b8e35fe29881351562107c27982631afd355e04f8d569b2b04d41b181f902e219fe03786e08b8f187c29884b10cfe107c6c08ab118ee111c201825f0026010c5cf81e50b8d12462a684909aa7) (ReplayFast.packedGroup 6 0x1f3e1938ade8f2f2f340af478d8e7e263452f87608e3f156c3a3400f801e13dc08988d08b0b105c4298b510e3e321c08e824d049e16123c5c77b0c3a0f24679889b10e51e26189815e8f0f0e940af477791da237c38e876d174a1d1c2be85510b911c6e04f81e3038e00a218ac31502bd1c4625886330f220c4c3ef86ed0c9e0ef435a46f39b06185a36bc4ff09991a063c88c5a88030dcc6b884008ce712c430f8d8087231e4c1c8440187d60f2c4b243ed87da21dc200415580b210dc05a81548c771e8409187ae8af71604658452d8a262bb20f8c1e103e1146619682d5125d135e197892e89730c8414c874107011246288892e88e3026c4c744658e7e264a231c3270e7e0e0c60c875a888b14c40fc8172887b15845944411989a29c21e8c4ed0b92173c2ce8dcc876b10442e743b38e6a1cdc42b432986522aca1c8c1f307d50d9e2b18c3c868307e42988d9507d60f1c1e286e1018a372c57b85ce86371e546cf430588ce118c21c429d958e0e7c2ac847519aa215a141c5d5118909763138dc884b3156c407886511b22cf46988a171a4909561e68c7484a3092c5a9422d86ea2b3a112cbd914e9061e51f8a4a82bf25b4383896a829b149c6be40bb8eda097204dcbe512c6057c0a68225134e026c05d89768297144c27840bb9302090449780ef1756286405d8a13078e286c6e981870b7608b40a5850f13920eec6858251076225b432f8899140e08444ba4251876e281c11889748297052c4a483b112da097414e414b8e661a4c07780070ace2cb40a5808911421bf450382110bd618244ba89c8845b16ec6d783bb1a160c8412e822d12d9061e5098dd3143628644c0850d0b4a011c1698c0f12920e344aa414f89e215f466340bb878e2eac50c892f130203bc1b08a1b0e6602ec3b587950a1a156c1e2834f0776342c1c98ba1181a2ccc5f5821113e223ac0c384230de502ee5d58a19125e260407780bb0a1a286c3b7855b0e660d3c37083bb0636342c2118393181a2ccc5f58dd913e102ee3708255140d026e4d38963140e026c4e48631029d026e4b18225134e0d840af814d17ca1ddc4f1898104ce1b844978259078e0eec6858283140e09444b680a7013602ea128c2311b260c1205dca1313020c8450d890f13760e3c1a083371b82203c40b83b50f362524480808107fa014c3d3409b92c6053411289a717ca26043bb89e302be099c49782590506284c304850f078e0eec6858a0714361a4c39f83210dc2029c0038361067a243c4dd8211050e02ec05b80bf060a25b41c7821f042e0d046e0878d076a2524480882d105621a447587610afa172c04d85510dfa34fa04dc82510b617ac25f84c109861e841288883013616321a0cdd1008e2e64601430587661a02141c6e106c20a0c503425993020eec68583c70dc20d8450c8393060a27242878341140e18b412a8259051208445d043419432286c39f8a131ba60974601896d11d6281c51c8b2d04621d244a48655149d0c164c1814e850727dc316867301ae1bba116c3c714361ccc1dd8d0b0ed60f843ca8a13045a23cc475882914720e043a482930caa35e450342558f2a095212ecac11405096650d876b0ede1db450982558c5a12dc11ec6ed0dde193c2ee422d878e300c50d422592c6269c1e28964829b269c4b18225029a2722112c25d0c4e053e1b083c50dc225945ba414d92c6109c503836104ba186c0a686e11542053a0b7c68701e62ada0afc963002a269a0aec7e719f904de34685fc806f2f5c01b8a7a81b31bfc37b8382818301b40fb8170800b057400a8305002a05741b38135155a04dc44980c1000a09742118b1c81830d9c0338b9101b200cc00a80c117c2269a09bc15d06ce04dc039843a826f00540ae8367163e09742118305163903661b38135155a005409b8893163e210412c825d0a46108c06c4137802a04d41b38067060a05ba06cc3671082147c09a813701b22e340e0854d09220f440cc415d802a2672096c06711d1042e25b85ce81f325044a68c0d12950226399810a802b03e4044801514890226044815d00e62dfc31c87090e0e14d4212844481f30224017801513922dfc4f88073011208441b380f91a3a04b44c089e3078604ec0f4816901b603dc4a4868710da20643f78105864234ba00ac089042205741b384270846005428c813507760f0c2388aad1a1604ec0b8816909fa149428f80db006626ec48789e3020a285444a898112920f1c3708b8d078a001c19083910aba286c053843d0afa0cdc39f8541101e205c3cd8a6b10d60e0c3b084d502ee1a6434d83fb14e10056044823d025a0054017caa1140d005611e802f02be04c40968427011205741b38533078e08941168235044e00542328886845b0d9c11e8131005e057c112815d078e14cc08089ea844b0d3c48241019416229c502402f88e215ec370808906ce05cc019823d02622594096842702ba0954017889509ae2af2017c02f04aa02241b381730066036c108815d0e0e0f1c1dd82250202255c1a082230505089611e813112ca0224019812d084e14b41168225089e12e2296c089006608f40968709021d12e625c8097171d09561b3817319d20224019823d025a0952017c36702e608f40988965025a0f1c1dd834f051e14b46df87950c6a12dc50785cf034a00ba296c0890066)) (q (ReplayFast.packedGroup 6 0x18c41188cb284eb182c349849d0946126c2c185870f92174457483ef18b109ce4e4883513e109c620e88d31086016c18287e684df195c179848484b312c42988d5302af01242a485cc803f007c22d827104b2007c6b1801f0e0e0c341388259028a007c13a826f04e6092c123833d04d62cf440b87d910a621ac4da89dd062614344f5815702a6313c532813f022a234c51a8283138d0c361388259003e09bc1398707070e0c3459e4387828a058a186c8170fb2203c535826b067a092c00f82710e0e0c340038259028a09d413986070482277418989eb027e14744e3870517da17f428787330d1a34340a94313823a140c0a9428381da0ff42d5843284e31c2400f4259803e1c2418682710496007c30382410626096438389ab13ba1c1450486010bfa347c20a868d050627aa12cc6070f260962189cd43003d0c3600f83d112dd09c600f82711a850b064738760850712fc399876f0b0613fc5ff42718482092c00f86070f2209664fe8d48803f007c503422999e217320efc4bf023a2cac28188d6809312c466f403f8e660c9c1cb8a9f05820e0a00fc3d1143609bc139824b0486090401f826b00922fec3a28733003e284c6e9860f1a02077c38a82291301077e50987451ba6286c0af81df1a161c544dd8981072632a43898a2913c6237c25f8cd50505077e50987451ba6286c39989a7067a09642d2827112920c340ef871506f9077e006819103be0e9450a8b43034d09c638a8981063e366a12cc71313c609644a48bf7115109661d281f30ade06445a181ac803f2fec024824b07a2269c138826f04e6181c1218247048200fc12c8795070e342c00f815f0cee0c4c150c6ef037312dc1a6401f9a16286c39989a70c0e007c38a8981063e2bf41ce88151452201c46f82bd0e9e01ec2a887130bfa278c3548a9109da25240c883a70359007e35b8a1b0e66150438e89bb177e196c331880510ae1a743f8871513020c7c57e839d101e2054535880705421c4c4f183290f5201f400f8a71037223321c3cbfb04de09cc37983d114360c9c4d382590f2a1adc5fd873300921504125871d137609d4138826f04e6181c1218247007e110451b879b14d62a7c235815f0e2a19dc18989810dce0e4c654868d15be0e0c40a8761019e06d423d874f0c8a199414f838708ce11b440180270fc603c40c1447b94d61ccc4d3879502be19dc18986e70d1a1d842be81750aa2153a235ca37153e1e6c19386b70e66150438e89bb072e1c5456f838313020a640da8ca9102a201c23d8663057a11ac3a7447b94d6215c34e87a50fe21d844428c8b09c21632220cbfb04de09cc407844084b30f4450d8bfb0092092c137827304861c543898981063e366c4a4876f0d6e1ccc2a089a70e3a181c120803f13c6156c2538813073a0e4c0af8d0b03be064423d850b069a17f4046868d034e1d6406d8a6b04b111ee4f189bb1a0218444a788ad08f6039464b447b863e12fc38e8b3d101e205c11f864710d617dc61b884480931c4c0244229863e226a024c48307a2286c38e89bb0496090c120803f13c62fec2ad80491426183c6808583111612fc4a7886914b6133c26685f7098e008c4244049849609cc1e88a1b0906278c5fd84a70ede269c303804908f63034497871513021d341c9839d1292342c0af81eb197e00344818a15045202440d3818d089d0126125827304de0f4450d848317f6181c12089f11562340c481871513c6156c3b78981063e366c409894907260e74685815f04520034227804904ce14fc32cc6591679129e2ad876f0e661c741c6874b11b21784535875889070f4450d827504e209bc139824b0486091c120803f0e26278c3e1860f1a02272425f84830e2a26045fd831f120619044d389bb0e661db444d8bf702be252454d83b10506342c15389a50f1d0a0e399831f0e3a032c65485630aae0a0c40744839436129c201870d1432374c39988a9063e2fdc4a485731136057c54d84829137197c5738afc8f87278c4d3871d0c0e284c3ca8abf1a06240c25586ef0626057c44d84271a0218445f28bfb097e22b44c08733063e2bf41ce880f102a231440387c30cb6192c15b489b8f2a12ac377831302be102c6a989e3137627243868a1917ca18044c08d41063e2bf46d9859b102e13f428f85cb0fb221ac49782670aa215cc0768c3512910a0e2268282845708ac0af43d191361c1c1e840138026002c00883f687a3092c3038241113617f46ad826f04e6284c4d3860f1392229c49783d117f6284c3b988d11345061e32f839d030e2d02468c55b0e2a0f044c08d0b117f31f465446f391ca2064220cca911510f46357813b0d5a1e1429883d10de6240c25384410b9a167402146f38f0a165437948a78482226c1258d5b1426183c68087230c0e180420a827504e61c4c4f188a711531c544c048a7823a03bc2818acc9137281c125827504e6181c120833d04d6268438489dd1136274c494813f13d62644281811d0e16180469e841502c62b3244dc607138a26aa390c72119f1224e46a89cc8d970bdc36544bb8462057a06bc6ed1a6a12ec06b80a1017e221e55e826888f3113c22a8574888311e46b385f3088119362e8864c90ef02d466c487383ca173241ac3630cfe10ea3facd3d130102be24e87e714e2210c20e80b1086e00740578abb07d9) (ReplayFast.packedGroup 6 0xe8c213803706a21c1c48489eb08b603bc2098943194e342c214898b0362257c18c823d0a7106c6190805d0c1a0d6c10c8b0f16ae180440b881504821f643d8827902a60bd417781b1178d0d4638383508753052415f895086a3116c2098d430f220c14398851d1b2e0e8c01c86c1029200dc4f58943194e342c214898b06a20afc1ad895e86a303bc2878a3d102e20543ec87b107520c641a8823d9b4a08f21d4c9b51212143c4af8b9700ba09f41d48d5c885303bc1ab8d90882703bc6a18791060a1cc428e80390a1e1b041d180f90e661c1c4f58935155621b41e686551032262c1b583190882257a182c0390a1e1b041d186070c5218d430e895f121226d402e830508b60ea6077835b172e2c9c4378817102a1f6443587b102a6084c13e8057036209243d58bc7177e341a182c0390c6a18a44af805d136a181c28786c1074603e435b8d430e1608c41c88d3d1092250c077835b1a16159c63986f51366290c260884d101e0c14332879b0c8a2b7a1d1c6c11a861e441c6873f198a08b61a681fb194503e601b896e80731b046a18149006e29143408039045a14a46b080f9126627d43858d3d04aa104a07cc6c11a86291434085291ac208b42ad84fd00721d143c88149006e1dbc22d83a301de0ea466280f9073e0b4c15f835b085103e6653894101f2141c1c681cb19450ea6077876f0ab6052439f8c6317de0afc21443a3865a350c34085291ac208b401c86c10e8a1e440a48927181a246c1cf8cc5194e245a1c8cd430f120ec41c8436b9b4a1bba118cd430f221c2c42287a31a7908b61188d4282931c1c22d81490c6a1e2c6a18791045a0c645068d6106f214cc360836b071a0e4c6508cc486d730344f541498cd205241b5803707521c141d18d0b141628246b686e38dc61cfe1c9845a8dc7156c3b7873f067a30343a589eb11b214943858c15103d0e8e3828d4306ee0ea41b58037100a1c246b085dd0746282a2eec49f063a0d321d1c33d071a0e8c69e831f172e282460a876f0ab6204a2bcc943194e33121d4cd430a660dac19e803706ee07e4398861d0dc60fac384877b096e2f0c2e685cf194e0ea42a48a2d0af217745e7477b86ee14cc39886e31ada07e41f5838d0c3a0dac19e802902261c2c69e895f182a0f5c466881d01e628944a182cd07610dae6a1887d0ef614cc5bb86691a860ddc0fc822d0e3600dc25b85cd0b9e15241b585a290fb1b844c5471b813e071401446e383f2102c371871b0b991dee6a180370f2235b43828cf51a8e0e3415587910ef51e2e01b8a0a8ef727ac1b5c36b131519a65d48d4285570aac5054037806e350a1e7c0e7079d00de01b831d0c2d0cd64f58b8b125100de3838036851f221c14740398a421a0201bc335125226d43bd83c10c2e0f1c1e48d0b014e262c193803912be0dd4116870b057e2fec38484fd0f162d5469e83931ac200dc0b18c4116ce271c407881713d628dc435851d14c60ff469840398782342c30b83350ef61adc13588a90d4e187401c8709161234d43768aa51ac2195425b8a7f0cd2133c504855b0e1634f443e8b9715f122a61e3898b0782342c193892906b22c1c40e8a250e1634f443e8a3d17f50cd61bb899f12c20e3419a83c712be262c454845a866b0ddc4cf8635066922a65348355059a288c43e870906ee35844b089850762250a43ec70902c500e663c80391a81169e4f585a712511bc600482ad0591082637882090591104e5b58d390e0e0f1c5054037813e21f45eb80370825229e3b9846690e70c84003879b118a192c1c24827857e026a001c003104d21661938c570689215661788651875141e2838c688faf2c843eb8d2a846335a4340415f8462057a096c12d02bd1c46388815e86070c0c0af48499b6e057a422cd9902bd20165f1815e832f065c0af42ff85fe057a3f8cd8902bd1f8e56c815e8f932dec0af47c3958a057a3ccccaf02bd1e3e63f815e831306240af474d982e057a157c2af18091cee459815e8e4b2bbc0af470d953a057a381cbc502bd1bce547815e8da727440af469d8e4a057a006c00d02bd0cee19d815e854b0a940af420b855e082a172c2af05c91a2e4b4815e8d130abc64646838f32057a33ecc9502bd19ee527815e86030c040af46779192057a337cbd502bd19ae5be815e8c8f2a2c0af408d811a057a045c08b02bd025e1578096854f0a9c0af4611855e1a22161c2c302bd17de337815e8b570abc345408f811e057a151c2a302bd0c2e185815e812b0abc04a44e39476057a164c2c902bd0b2e165815e812302440af44e18d06057a11cc2af04710b1e163815e859f0b3c0af43b7855e0eda267c66b02bd131e33e815e894f19ec0af422f845e057a111c22302bd08de11b815e861f0c3c0af43118622057a1d8c3b102bd0eae1d5815e875b0eb40af405780ae2cea06fc0df16d1128e18b834c893736c41a6448d8a3e1722242ca5d02bd120e0738357119911ee072885488e714cc236c5cd0b9211cc246446b83d603dc292812f02d9119e68b8a0488830d6c4c442c5858a057a1f7c73b10b10f460a1809f0699034e0b880d302e50e960fc836f05fb24dc0af42fb896218ac377409d813a0bf214eca39053909c624e8d4b05f609c436943878e06138a189c4b10c3e354a186c67702bd0b5e36982d70d910a0e25888728463))))) (q (q (q (ReplayFast.packedGroup 6 0x262c18f8133136a24244b280af073a36f4025815900ce10cc54b887f07fa0b440fe8bf50f421a3420387ae815f04b443f825704461c32006c707138e142c0078a050e1634f424e8225000e26d4484872706ee156c45387330cbe0034185812d0476236453580af0d721d6211dcb4d1a160d343e4806d01a621fa057c6570e6623640578a6b185100360078a050cae197c32a89c70a1612741128007136a24242ad88a7028a257c1ec800d03b61a5c057400d8e661d2c5a68d21071a342c19a800d069a19ec046823b0cee330a057c65d0e66236446f88e314d6213c448843118621af405742718a1612742ad87330e8e331c46f88e10b0e160c2c0884f10f62a8c13889ca83b712742ad800f114e1ccc0ed8c810e8d076e285849d0ab6003c45387330cba195c38587f5000e29d42c385830b021d5c3f386d110861fac45d88bd1186107451c884f1122352c69081db157509be64d865d04dd144639989d4844b072c0f58abb066a223451c8d20826f1c1c1bb87310c0e35b45fd855b001e229c53787330e8a132450289c70a1612743858d3d000e04043128405195a201468581370dc6124c4c54101940a271c24e8a6f08460404349822513d5141e2e78af70b9914161ce82191025040e0818334898f19742af8a4a894f0ec419a446191b228dc457444186ea2122209c8b50f5e1a7c5de43f1881226e21d4c00d06690976291825c874715c419a439986421ce444d439194720c521bfccc70b6a06cc5e4436b85ee197c1b5437b8a0a265a14ec39f144a0a721b8c2f7043219820f9c1f306690dae3078b8286a30e6455743359abe2522116c795045905062a1856b08c205020afc30b02bd0976313807304ba25145544315864a11f45658cd51362215a024c79500910c16173826884530a4c1634189801e259a0a4c39d07260e34005c00f125e342c0f5800d029228541148895011e069c0c881890016133c3a64229831a069c046834c8293003450a8b790da504de50489eb13ba282c39f8c0c81f3225c5ca40398b9e172c2c9853c806f146c6d9402d8d4229f200bc4ab0ce9003e6a18709026e357c383814900720dc469e8d61001e03e428680ef06a600dc1b2802d19ea0c1418a8335167a205c43583f10fb229944078a370452001c1ba80170e52282c1a2c76f1b69005e006834d11fe19ec00b823a866b084410c867b06990c5638386550e52003c6b0855b01f2143401c83711a7a03bc01b8365005a33d4114800706a629bc399876f1022215468a821d103a1f5453288fe860b00dc0a4800f00720d941b88d3d005a358467a822906a6342c182893311f6248438289310ab61dbc06582191236204a182cd0b0292003c01c836506e234f40168d61026e33d4114800706a603bc2868305172a203c40b8a370f361f6443588fd162a314c5328c1b07e21f043d587dd18920c5454f8383022a060a18ac00f0a1a03bc5ca881710d6306c003803906a6203c51b8c531452237c3cd803718f628742ad8c8f19ca2a1c1b383850c8a244a182cd0b0e7e1b0217ac1830fba1f02118c76f1a6d08a618f8cf4826f003c01b814900720d4c1b283711a7a358438281370d8225bc0d8c76f073e303a09bc933123a24c418f87330ede2b92016c70700720dd44af400f805a06c42588d690c66003c6a1878916ee0c4c1148136805b003c6a1878916ee06c43ef830d0e1634f425386330962131c26786551ad208c401c8353029200dc01684250e12282453f81630e22164c6858da10b8a0dfc2a88a4283631c1c11881b112bd08f60778567073e13545298b948363350c3848d6101f2271c287805d0e1634f401c836513160c7c077800706a606c408981530fa628dc1a241b180721cac0d8851d001e350c3c48b7709ee13d4211859b0b2608f42fc86e71a6a133c53f423d801e2ddc2fe8d030d5229fc18a80a4836308c44af80f90e1634f401c8d4306ca1c246b08353000e03bc4f585031a82262c4e3831f0b42047402e881b0c3a3572007cbfb0e0e00dc0078a0a826f350c18981b0801f00e4396800f047a34f41ce80f906a608c43838b970e1205246a18d6110de205c43580ef06ca2ddc09b89c7027e12c418989eb13fe173a09bc7070072003c3848d4306ca262c118895f0e661cb411e8d3d073a03e41a98b971ac221bc40b87d9101e29ac51b80ef000e187402e850f14ae054c4f5811309ea15f44b98761048204da15fc7ab177d08f611e8038801f08c401c800f1a7a08f61b88d42846300e41ba8d42801f00e400783651a85003e01c872b02920cb401c837b0e0e2e5c1ce874501f22ddc1a98037046214743848d6110de203c5148a3711be003c2588db308161f7c3768655055e193c5a386b5036202841a681f31a161ce45488942801f257c211800f131508c60a48707084a00b44af8335138d00b65bb8149006e35a401641b196ee35a46e34039807203e60a48d48807303e436081b10ede00e42888d430f221c1c38587091a7a35842ad823118c60d6c66282d3194e250a118c0f90d8206c43b780390a22350c3c881490e121c1c6b0895f0e16156c15f8d3d01de0b4c5f78578836335b438381b10e1634f41c882311a861e243c883050e62147401c850f07461b0407c873313d6250c25f8aab18e619541b583a88363350c3c883050e6214746cb80390a1e) (q (ReplayFast.packedGroup 6 0x18ce38c878c84b31e5412c4473801e11ca0efc72303bd18be1c98a428abb0d5c68840e98aba03a20ddc1bb0e350dc61cd8370850714c41414483873e120a1a0c363068118a61ad8db88c4f18646bf4125819e049230ec0f319c509461aa825086370c6418d46178a623652306c5311b9517fe30a86e4865b1e1c3cc40ed8a1e03b2187c30f0e490afe19682be8bf3003c55f400d93a600322e3c23513bd171616c8b8488ef003c45340b9817211da2ccc6c7134d1186003846085b70b6c4cc4391944a0e420f8c1f1066915a62b48678829f053c5a645958b2a29ba2bdc92f001e24b20d0c39313c6099c2ad8a42819b29ac3cd83210726001c0668a3c81d303a40ea81a086df0d4c1b1836f06e6263c3fa857b12c5055e22d8531096207e40ab41e389b6109c039872f150a32cc4b281e3166d0ce619c83251ae60cc21d5c48f05910c161d58334836b0a4414383050c49049e0da81268ad71e04537446999221d221bcc59914dd053e51384690ad50016002865d0cae25f40798561001a1d4c3b989b508021dfc3c382b5132a271c39c8b5d0a16127466988e310c622443d28abb0b5a22140d98590800b25f40798561001a1dcc52588e511be2064434868713d60014292898b063e0cdc4d0821108020c2c3bf8be10f0e0de44e389951256142c24e8739029d16ee502877308021d1400a898b12fa0c7c0a28909170e281c006877f0e120ad44ee89c70ab6142c24e8a4b11b2238c3cd8891157616b40d983c1132a0edc39c819d0c2e0e040538295179110062008753001a281a2d4c3190f2a0c1a200ca6f08021dfc503459b8ac6198c3a3457b873a293217acc0705ea0e0a2bcc7f5131e0cbc51941af835e0cd22b8c723064e216a2afc6a905ce17fa2a1c6e107be12dc377453d8ede303a29ac0b702d114a645288cb19f513be32f84ee889312cc22444ef873a2db466d44b58a36164c2e6435f8f2a36341af4189896a13ba0a4c14502920622291c7170fe9141e399821911350836106865289d70e5c685448d93560c4e0078a0680eb12c41898795083e146c2e384470b9e01d46d4893e890b166c052446b873a0b3214fc5d3101905661c08383053e05ec0ac400b865a003c1c6839d073e0e4c19a8d0b194e002c0a2837c85ff0e4c17f8ca888b7003c3ca89a68877164c24644318d521b9a1ecc5931b4d0ec607480e712f10da62cb8a58857f003c28c835b057d0c8e14b8299145d07960f2851f152d013e02787a6862b147c2cd8afa860f07e45da42ff901e1e6c3e742d1801e2d2215fc827065d0aae512832284df03bc28184bf0e022d8a12fc2ff045e0b1211dc739105a237c1c083830e9e0a540bd8177057d08962ad8a4a84471a9c36e850683db35445374159889a200a09bc377100901860f68334801b1c2c6b6800d0a4a01842998535001e29bc23387710e0e271c4f585830e0a2824399855b06d22b22006c00d1a85044640788d9062900360068d6d14de04445fd8133817a0ddc3c98ab90c461a4c38c862f0d9a257c30387330eda1c2c69e806713160d046ca838d13d612fc36588050762342c19a832114a203cc2b38ae511b22394599889f14d6206460f810509ba09b42f7411188b629bc6b6800d017a1dc41bb84c9065a001c3838705141204dc4f58111066a03cc690839f11b223945358819044a15f45d7813300e601a44af810f144621044c54133975e0cd453783770e0a2824399800d1ada04cc0f1843b073e03cc196898b063e2fdc19b8c1504220562099c335065a0ddc2648b9102e605c44c58ba302662fdc60a815992ca2f82088c0bd0e0e0ddc3828a090e66001c3b884c9001e11ac0f5830710fe08ec12f88d911be238444f8a6b10d221ec112811117fa188c20f8a948223161c2be89b5121201cc0ac895f044616a427c87710d2634142bd826f0221097e2ad871f169a197c242423b86ee11ac0f5830710fe1c14504816d02e632d409a81330086257c4c585110c46107c12f8600844b1ccc3b88c1f09d6188c20f868d0bf5088e0b8816d00e6036c5a286fd144213dc3498d051a9d04de504800714de12fc27f85830556222c1cf886914b60cd45a2875f03d6256205ec00f188500360078c431a8604dc5378bfb0eda00343998d6d001e0ddc0fc87930e161c1c3988d3d138e189420280bd0dc2355c24980a10b7635044f584bf0a02088c2d184590a921acc2e78605017e0d3c0b842238b9217342a880bf19ba2cca05ecd3d000e0ddc3c987310c0e26d448481f90eda1ccc007898b182a2fdc19a80bd174a15f42e485cd08e6154424a80c5195a0ec41f540bd8eda23cc4758223103228e4089831502e200a41c680bd07d5088e3b688f311d620643db8a39153e0c54685839d100904de5378bfb0eda00343998d6d001e108c349870713422a041bb87930e6218f405789a1001e0ddc3c987310c7a005454089c713d612fc280841717fe15f4239810180da034c3b240af8eda1ccc278857d0b36307c4b288eb07d628e41c687491782197c2b384a680cf1db4288400d9a8635b45fd855b001e229c537873306ee04dc38587071a7a1c9c50289c7000e12742858225020200343a38cc711b2239446f88e111c615f42c38583146e2064427886910f622444f589a9157613d45d784f1022604d420a898b00ce305445b4067826a) (ReplayFast.packedGroup 6 0x262c18f832d06ee0d4c220895f001e28145d58a0907821ccc4db86151ad22eac50487330af625f44c5831f1252257c0078a05069a27546c1813f0afa31b44f546158af625f44d081f3065a0ddc0b189dd12520c14341898b06a611044af89b51212271c1a680a70aca1b1c5e38b1a8acb0c7c00387d30faa28dc512862911fd11be3278be6855b0024156825e810b159404283fb186e1264434846e8b8703bc2e145a7867a003c4af857b12fa34142468709027e169c4ee45f583221c141a645c3879a31a22e0c189075916de6c687f08b57102c61340b783f21b841dd80b7034e06bc2b785bf17a50d661ac85ce8b3319d42e5457b8e16281a2b6c5cb00061baa296c091035d148e0c681a688ff1fc40f786e087ef14b44f543f1837e069a1e4c1f90f2a17321d7c6a3041a18121d2c5fb069235021afc70914310b7e0048ccf05be2a9a12ec3f104b90d76036834c8447095c154402383f21e5400180151a8e04d45858d570052088c173840b096e008c1e383e10dd6114c357861486b3000c2e686eb0a92168c33a422383f21e54001800f1aae102c01183e1179e18fc2fa8b0b044507d600186e70b821ba204bc19d012e0d3425b81f486930de4354414b86f2052a001c00f134e000c50340e382460572001c00f05a2286400186550aa20c342fc856d0ade278c1a480e30fe90d261d080f30c5e342c19d8a2911be1d3c39983c0867728cc4c4847085fb003c4f180f30d6e15ec0b08701136631cc51486f911be2a42161c2d1001e28643ca80030caa154435b80e30fea0c4c18685f90e260e742a4815713c6099c2bd862f04de342c4f8851b1b060d320b0c00f0d6e34a42bd40e3801e261a001cbe502c21b6436d864f0daa038c001835308fe0b4400784d7134e16a4481856f05fa07d403682c3052216ac11a809685fb003c168834d033a0c3450342af85d61abc147823380da0eb20b0c003001e269c1ae833b0846003c071816109ae000c168847f06be269c32a85511432240c4e487f50ada15bc4f180f304661ccc54888df10d2332c4f8851f173d08ce2d482d107820eb40ce84b7058607d20b0c2d108fe0d7c0b08b6b0e2a0e920b0c35f0676038c001835308fe0b441ac8795063208cc27685c30dda0b9c0b0423386ba0c643ca82d105fa16ac316823306920abc173800904d10eb61e583c901490d7e333831286bb18dc258879514ed0d662cc891e86770c4c001862106a611fc168800f061a199c19d8233134e1e5418c81e707d61bb425b834d033a15bc481433b80060cec22d83530c420a2412d86ed0b6e12dc2de84b10e4602920f6c4f51a81004e2b581ed00250cee001831916d50abe3768291096e01da0ccc26b0135038e001826b001e026a011c7951a8e07e416883c70dc20f1425b85cd0a92168c42081a5176e149c0fc8795078e1b841e283bb096e27b40cc85cd0b46185c58e8b0b1182108c13083f68007003c4d3800f12c60abc001835517ca1fd2001c1f908b6003c48789bb05a228640a286550aa2263c6a3838d078e1b841dd8733096e342c19d85cd09fa149c28f89e313e212fc3a78b3511b2237c3cd8869099a281c011830d0bf20cac2b780f301c6000c1ae433b801e152416ac5f9140d0abe168800f06760ebc16a896306b2269c4c7835f055e0eb21d7c00f125d0cee007847f05a20cec5db892f001e0b544b1800f06b2269c4c783af06bd0cee00785190a45058631b83490b560cec0b086468e4b003c35b89f10a0615ea38ac7150b551c8e0e284f51b550abe38a82ae89d70f2c20544318c2a0c4a1c7c4eb1431064e685838f0fe9004e00985fa802300440c98bdc86130c24218471f86321c6e1b981eb07d51c5e3108b168c3f187c61147118ca21ab2289c51306f213d2386c3790b911c1604681ac8de715f40898ad08dcb239440c855c8dc7105c28484348dbf1ccc5fe46dd849e2f1a36bc10307461362369ca37047e33ba365c49d0a16156c12588b90d261ccc4db865d0cae29d45748757112630e2363c50f00ba315458d46c19526163235ec18d0de51ae625f86d680d301a407f81728d6b1a8c354860506f23502359c51d06f21df4398892b09e115de03884b3011a031a1dbc4b3018d07861bc893c8187172406181e1014906760ce83b6821f06740874335833a15da04bc19d012d024e0ce8092833306740cc41a7834e0cd20d6c1ad066906a60d48334835706ac19a41e183c20cd22b9c573066915be2b78334811b023419a41a383460cd2047c08f066903fe07f83348213042419a41a5834a0cd20f7c1ef066907ae0f58334874f0e9c19a43af875e0cd207bc0f7066903f607e83348123024419a419183220cd20c5c18b0669063e0c78334831b063419a45a58ea616921edc75307b51abe3a986b48d5b1d4c35945a38ea6168a354c76914dd16762ce8a6e8d4f1e1453746a38d5a29ba1e9c3d314dd0f2e1e58a6e87930f24537459f8b3e29ba340c6af14dd0f061e08a6e878f0f1c537467b8d4629ba33cc6a714dd19d63b38a6e872f1e0c537423b872e08ea334c7390eed11861aa84608ccb0d5457f42758e3209d2296c71d0a590aae1ce82aa84471b7c111447b81e611ea01ec03d0f99150e19e8b9a87c30f842a145078eda141a330c7951b850f3e1cf83ce8ca71d0443943f387e62f7a31ac60b0d95))) (q (q (ReplayFast.packedGroup 6 0x436015895f019215ec4be8a07001e281417b89a106b624a438489dd175628245c381eb007e0d4c1ce87930a661cc430383c70e661db431a81331662124c6ab84950b9e17342b785a28193043401980c90af625f45d58a0900560e74503800f134216ec0a6c929181e254a086c0c9017600fc2bd897d17562824015839d140e003c4d0806103e600543c988e512521c24485881913ba0e9c6208994819300ac2bd897d172e268450380bb007e00ac2bd897d175628240078a050eda0e641dd8994817700fc038c3c7134100fe2bd897d17562824015839d131600fc0388c1506ae26845038929001e16ea038c3d50056262c064803f017626842bd897d175628241ce89dd037614f403840bb8af604344be403f87aa15ec4be803f125200ac064898b06ae0c7c5d58a09073a27744d98a2911be0c4c030c57b12fa2eac504839d140a2e1c66d403f819215ec5d58a09005600fc1a98c151342281c2008793017a14cc1d38731132a02ec312403f80c203244c58bab141200ac0b189a106e610041d389950376040c29383a3029a14ac26c811305c600fc0ba81a8837726841d3899513ba0c4c4c580c90af625f418f8bab141200ac1ce89b5121228145c3876d07322bac582813d043e085c4728545036e2064192879e82c715ec4be898b021b0c7c5d58a0912be141c0dd40c9931615ec4be8bab141200ac1ce80c906a630541ab89a1140e24a40f5800f0b7614cc6dd892b03c2043407b8765075903264c5857b12fa2eac504802b073a032449481630066303c0dac953140d058e1ea8a07125215ec4be8bab141200ac1ce831f13ba26cc51488df102e21ac0b189a103e61a9c0078b87036a0dd436689c70a1e33942a883c1132a10a44f5851d0e1906d65d58a090056003c5c38a05125215ec4be839d063e27740b189a103e61a9c4af8b9705ee327c4e38d690782265431784290aa21c344f540c987aa27742bd897d13162eac504802b073a032406d8a331452237c0da80330ab6281c3a8800f170d06d60da81bb862628120dac57b12fa2eac504802b073a036c5198815100e1ec4407823f140e268435380ff01ee21fc0f5802b06ee14cc6dd8607036a100415a8625125606944e381e10b9214bc4f541b59756282432f857b12fa0e744af8b9704720bdc6228847056d03264ee898b140e26842bd897d17562824015839d001e2814064855b0b7606065cb81868193003c50289a106ee07ac01585331b7605cc303804b0192043658883ac819315ec4be8bab1412257c5cb846b05ee302a038c401125100ce5d58a0908ee281a015c3d5175628240dd83050ede27742ad89a10af625f4503800f140a13cc019892902c6011c5f78d0b07d215ec4be803302c624a40078a0513ba129c0dd8bab141226d448483e507ce0d341de83bb014e02344c5825513d606d40ed895f0056271c31c852100e20a3c660402b8ede156c0238bef0a1a1ccc003802b0d2e1d6447988eb0f6e28c452089731a7603b45f4402b8ab61ccc3b7850d0302029c117802b080a0324345810c830307442c38a728057156c3e287e1030200ac32b865d180229c42a38864805714343b787330ab600ac68a8c5d098223ac1fd848a845f12743b787330ab61a4c5fe88b914ea23ac32b8587146230020edc909175628242bd897d1252262c12a89eb063e003c50280470ede1ccc4da8565136e27540ed89c70a4233020edc50d09c906d60d781a70a960e2433785748067003c5028bab141206ec3b789dd0ab6129c2bd897d000e24240f58377006626541908393169a303420088d911be27ac3cd8a6b10d214945dc8c2b036a305409a817102da1b8403780db07de029c60089c6836b2eac504857b12fa26d44848bef0196036c5d3898a80670ddc0f584a70af60eec1f3834d006602340da8c14806707ac1dd8377094e0f9c1a6808d0066257c0dac66b00da06d4117887f01ee148a019c34d011a0f9c2bd897d03d60eec4c5831f028a003c5028bab141206ec3b7873313ba129c4da890904d626dc4ea800d138e12340ed869104e2195433b82cf05961c140d383b900660a8c23c44f3801e28145d58a0903760c143b789dd0ab626842bd897d09e626541c98b4d181a23644f586151252011c29e4615975628240dd876f0e66129c2bd897d03d610042928683182a27844c544f3934213cc27cc1ef069913ce0dd89dd134204dc182857b12fa058c2538683065a0dd44c5800f140a15ec4948047175628243b7873312fa0c7c4af89b7121209544f5850d136a0d344ea80a7027e15944e384e580ba1b1c5f880df09c90c164d08a07175628240dd89dd0ab6129c2bd897d08ee275c1e0899507262d344728819060a24a46078b9506a611fc4c5430593ae129c0f5837707d60c061e583008377281c0dd8793134106ee50383051342265438489dd094e07cc341898b175628242bd897d07261ce4190800f140a26d4279876d037624a40b1835708522e5420c8bef13d6203c51481150232155c2b1851d0f3631c433441bb97562824200853306ee04cc1f581bb060113ce25381f30d06262c5d58a090af625f41c983cb06020fac1a9837706ea24a44af8c410852106440789eb022628dc28e837907ae13e40f684f2860b281c4d08bab1412003c50283c10eda1c244ee857b12fa0c144d081f30d06) (ReplayFast.packedGroup 6 0x8920f0c3190c6e076e56a828e837709041a541b58b3e2b4207fc0ff01ee22520c9c08f1129060616782c7011a023c2478b38818f029402180c682c70234463414d9a1627c43fa898f13c6064c21441438e0a30740d7413f93e21fd44c785c313c5030e28f81e5034a030a09bc1fb0a4e04da06ac08d0e0a03540d7410584d611c408e83c11a160c9c39c83ad03f60d4c1b683dd020a1fd440e83930a862d9c466882b13c6036c1c183a302ea06aa09bc373020104ce2598cde821b02340d7870501ee059c59280c2820b0f045788b2a81bf044c08e851313e102f61938158815f0de4353851b02c5028e2ce85c880e30d8c23f406b849a28ba030c0730a6232f40f4403f83ee10fa019cb13059100ae387835e801f028c01f400d85ce0292002c57b12fa2eac504802b073e0184006806b134200cc503800f017a011c0028928806700ac5d58a090af625f4030806b073e00cc494853d036900ce4d0802b175628242bd897d00c201ac399800d006600544c58bf7036901ae2bd897d134201ac038892906ae0f1c4c54071801a268450380bd001e01845d58a090af625f4015839f000b1c242dd800513b901ae4d0800d175628240158061006615ec4be839f140e01ac4c58015029901ae4d0806100662eac504857b12fa00ac1cf89d7029a003c006806100662eac504857b12fa00ac1cf85bb00d50036503802b175628242bd897d00c201c469088e110f6239440c88d914d6227c39989a112be00cc4da8909001e281405789c701be30541ad89290e1200344ee860b0d26307c1dd80f304ea265436882770209037e0158bab141215ec4be806100e20e7c06f89290a7a254a06fc0af138e003c502802b175628242bd897d00c201c469088d914d61ccc4d0803317fa0032057c00f140a00ac5d58a090af625f403080711a42238c44888e110f6237c43488d914d61ccc4af856100660e7c00389b512121c244ee80f30a16084c26a82d3011230c40eb83fb04ee26b4569407180e2281a040c3970c3e0eb2038c9a113ae01c41e3800f140a26844af8bab141200ac0308561006615ec4be839f136a24244c58c15063e0a743ea808100d624a42d380e70aba273c607880f145227ac4ee88df0a2e04fc3a5824b0dee1c82040c57b182a262c5d58a09005601842b0818112f901c60078a0512be2eac504802b00c21584019857b12fa271c038892903aa039c1ad87d680e30184019800f140a257c2468bab141200ac2b0857b12fa271c24e8cad1342275c1cf89b512121c2409b89dd132a03cc2858739165a218c599893b169e22342618cd10b6a16b444181cf0b2101860308081140e04344d0406192be281c4d0808100c201c45d58a090af625f4015839f001e0d943c98d69140a1c24398876d13ba188c2b381330c6a24a42db8c630f0e2652040ca07005615ec4be80610102268400a892901ce271c5d58a0900e21ccc1cf80bd0f261db4384853913ba108c669850f13d62cb428e84f111d63082040c57b12fa257c4e3808112520d6c503807100562eac504857b12fa003c50287090eda02ec4ee4081940e15ec4be8bab141200ac03889a100c20d8c4e38733073e003c3c987090a6628144ee87310eda03cc669863d092627aa030c9a10102050c4e38a070102037c038898b134200ac2bd897d1756282400780af00c21b9449440df9342020406f8143940e04363c983750d99037e040898b138e01c44d0802b0af625f45d58a09140e02f4220876d132a02bc49483570aba02ec241880f13ba04741fb40af9756282403880bd0eda0dd43c987330af625f4015839f0e122a0429989dd0e6203cc6698625125602bc4f54081940e15ec60a807113162eac504873312fa00ac0078a050eda2fdc4a9407180e202044c540c98b3a050a040ca07010200ac2bd897d17562824003877d13421c241ba89dd0d9a159c07989c70d6627ac2e18ccb0a0224a44328a810a6636ec11f8625090e105c2be8b8908e6044c060408193420f1c503857b182a262c4af8bab141225f4015839f136a003c502870913ba159c4c280f301be032440b88151452109c5cb8b8705ee21ac40388df15220af41b886f901020ecc61f84d2819303242bd8c1513162684353895f175628244be802b073e159c4c280f3101e205451b87b101be35a408689290b8627ac1bc81639b060eb2086cd69001e28142bd897d175628245408377026e00344ca860b0496094431781130d8a32da06fc57b12fa262c0158bab14120e7c60a89851452237c40a87b1102e21ac3ec80f30ace03240078a051342257c4da89c7091a332c4f5810d1252017428786c701da037c4de8ce5146a1b1413f410d801e1a9c1bb8dbb0c7a0d242f981e08193003c2bd897d1316257c0158bab141203242358b871452237c6ac8952819315ec60a898b13421a9c035892912a615ec4be8bab005628242ae8a2911be29441e0899481770e7c2b3850f16c101ae0158bab141215ec4be8709026e27744ca873917ed00fe2ce8282805715ec01f80c9021a00ac05d89a1002a281c4948047017900ae08680c9007e2eac504802b01761ccc4d08015140e01ac00780bd0f2614e4030876d19d50436064803f0af625f45d58a0900560e744af835b1342281c494800f0e1228145c389dd021a0894470887b06d6271c0068635078d)) (q (ReplayFast.packedGroup 6 0x341c34382b882031fd450c804f0102284c49c89e301320d4c26b810703ee001c2bd813b0cbe236411f88df10d2238443d8195051a0f7c08080f704ca03fa080c4eb09e615ec09d8939025e350429b84e1020205ac12b80a502562252097c12f09d60ee2146ca190fea001c0278081142602641a984d70af604ec083865f1272278c0fb88d9047e237c43488e110f606544c7831f09d60a3429b810107590a3650c8a1313c607dc47188911392142c3b9855b093a16b455d81b311be21a44d4839d1376243c26d828d1aaa0ae6431821f042e27a2146ca190782342c39c8a1313c607dc46c879b073a036c15c828d025f00bc0978bad07590a3614682aa857329b40d542ab89e215d2146c45108b218442018031034e152c0d741958ee613ac135893913c6156c213825d00e627c425f84ff0d722d141fc80db02d2044c5c48415083617ec22188370d1a125445586130d91041e27585ba81331fd44c781950102284c3b9857b063e09ac49c89e30ab626ec487839d03ee061c32f82ab181e2394108881d111a22ec169892f1032202409d8a330672036c3f688b5020e2724285849d157616b40d98b6f0132101c17c80ab05721a7a083c28d00e609040838168810313ac33c839706320204373852b0bf6150c6a0419589d624e44f1855b0b86284c3b9819506e616ea0cac7f51272099c093cbef04e1013e4c787f5063e001c275893913c628642ad89bb121e1dbc39982e906a60cbc26b804f066a3484079839f11b2239446f8b4f0f3629ac40c886913e20cdc12e82111392142c4d488631a620fe401283fb0806049c10b8365145e342c0ca82d507de284a093ca190ede11e429085a508c62014685404f94321ccc3b7831f000e24e44f1855b1376243c24f839d181a2f044f888d911be238c12e879b14d621a444889c90a1626a439e8c31024e0e9c68582f506560e0c3cf847b07fa087c03e804e824f286449c89e30ab61dbc24f839d178223645358007181a27c412e89c90e7a238443d879b146e1ccc18f84e51426169432f849d0e360bb44b28b830d9e0efc2f08d0b0696049c1c144e593e20c7c00384eb063213cc3ac868d09ca2fd412080ff112a0d2c0978127175a0e0c1a68d0a893f129c0af827f091a1692174ca190e661dbc3fa84eb1272278c2ad898f1376243c5fb82e9073a0aac29e8bc1103a24bc46c84651a160e9c24f42e9931e1fd450c87330ede24e44f18bf70ab626ec48780cb1a16169c32a830d0e8e169446c827f125e04fc174853f13c1171e33c84310bf9170e33c8431072e0c343c486e68b770c2c25d83b88af71a042bd41f78cbe07da251c9650b65099612b8264893f13ac1b985bb0b4a128c24f45bb86e60d344b98241148d00ce49c84eb09760c2c1b9851d0b560a240188453006516de0c684568b3b24e425d830b0b3a14721d0c373063216ca0cac733172625942d9819505ca153c1d08b5b0afa2b0a105c4590416100a2d9c4eb09e6371413245ab82be24e4275830b06e61474279840e8b4f129c2d1c4bb06160e24167459f89f217d2174c4d905d111be237859d80620b3a2bdc25b09c90ad635a84d905690d6604f835887bb35041ee43598f2a12dc18e83588acb1694690807081f703ec23345478d4e0c022a1c59f0d5106ee3db81ba8a73086451544858f2a10c40de85c9096e1212299c18f035106b61d3819103590b961d382e485bf13e4196400585be001212ec25d000901d603a80048a5f33fc0024017802e001211bc237000912ee25d800482bf057c002452b8bf20012292c67d000914865ed80048a3b1f8c00242fb85f60012115c22b0009079e0f380048a2f189c00245138bfe0012279caa7000913c664c800489d7186c00244e594ce0012270c6030009136630c8004899f31dc00244a995620012249cb03000912363c780048917171c002430f861e001223fc4a9000911e6381800488ef1a74002447393f60012132c26500090a96152800488df1e5c00244418bee0012113c227000908d611a8004887f176400244358c560012204c409000910362708004880b103400244038bb60012186c30d000910062eb800487ef100c00243f18c6200121f4c70700090f76356860487ab001430d84bb06160dcc1dcc23305210ece02a843486bf0d7c4f8439584220234167422d894e0d341df822c871302341a6425f8cfe2e420cbc1f912c6129c04d83a9077a0d3407f81e5011a0fc45d6408f835e06ac047818d0322065c44a422d811a1c140a1838904bd02b63c985e2813b319c04e81d30159064e1be822d14250426090863a81fb0ea407e81ab035e06340c940fd81fa04221bbc4cf0d421f0a1bac39f0a850dc6342872e85530aa435642e997ce11bc68f82e90d590db62d185ca86d70124161831a8217042c0144365872a0c8c3e7435f94d628dc3ad86f3153d0c963ca8d4706270eec0ce4305981a09ca0fdc39703f5042608488948603129c16441ef894e0e5c3c481ee85c70c441a642d384aa2a3448c42c9860207ba0a3c113028e16ca15ac6a30bf90a0e6d883ac80e3129c038427f894e0c2c38d40818cf20c640404277942609d633c84eb010109c61e08d0a84ab0dcc54442398c9a2094347422f864e298a0f7c3eb03de0eb2112c26713c614342ad8ce483f70f2c2d583ac8377044c0dd41f7873a) (ReplayFast.packedGroup 6 0x5ae3c385210b3903e60168a1900221db4275898f0fea0c7c399893913c6269c487804101f2342c1c9813902be01a412e865f140603cc4f88899027a236446f84bf0ae2087c10b81790f360fcc32587ce81f3286402080c303f20dcc298825d00e607a406983d08187263c3fa831f1272278c49784d715ca030c32f839d0e9228fc5ca40c38a42169a016ca1900221db4275898f0fea0c7c39989a7005a272407c80c31a160e4c09c816b0cbe2c1460c813c82d7269c1b98d0b07262724228876d0e6624e44f1898f008212ec18585ab0066124c32a80f319a6096c58285b313e207942be8d268273263c3fa893913c624bc26b8b9508ca203a07cc7f5131e24e44f180410ade1524079839f17ee334c1a984d713e2147c5d784f51b0a16ca061c9c908b2114435b84eb04d61fd449c89e31432263c02080c30cbe0e74308874911ca20645ca892f05a607e407c80f319a627c428f859317262ebc25140f992720e9c0d681910062082a061c4eb0fea263c49c89e309760c2c3c3859f17ee0d4c26b835d052100b650c80110eda263c3fa831f0e66269c49c89e30082030c0af892f09ae2b942b7802d1a160e4c620842906be203a061c45908a2004435b826b0fea24e44f18a19134e263c020865f073a184466d848b11ca20645ca892f05a607e4034853100e60654222402d931e1fd418f893913c6057c3c384d715ca167a008c4eb0fea28644d38041142602b418c81e7002e03e40b5802d027200441a984d707d6025c27980c30ade35042af83db013e165c0c580950b9206a407f8165157900b62758041015a284c18c8017120614ac01640118fea286402089a7142603e40b5839d09d602b449c89e3131e00442a8856f0006152407980970e2e233449785bd022613d409f403986d20f6a008c9a70272342c22c87f51432010450980f902d60e7427580ad0632005c0f3826b097a00e404b83a107b603dc0084039931e272449c89e31376243c020892f02c200e45ca8b6708321254407881713e2044c51b879b10a6164c27d87cf0656105414a825307fa014c21941399272278c4c787f51432010450980f902d60e7427581bf125e2e5440b886b02c2099c05684bd03e215440018549027e135438b83f9096e16f420180a509ea04e401741f1942601042758a190fea03e40b581bf03ce02b449c81b9007106fe04b83a70b5103e65098319008202b4275898f1272278c09584b105f60dac1ce80030a5624bc33083d90afa03e44f841b38a8a11ea0cac0d3021d004e33c84310ad6049c258847f0a26004a0c6c30d08dd002626c800882d70c2c25d84eb12721e5400b830d08f20ddc24684bd0062103c3c386f0812f0dcc3ca8319002e16a4279809682871a8c220814281ab07cc35385c9094e07cc06a83ac8287083415a413b8d7a1492097c243042a09ea03ac3fd07650026267800900e904ae3ca84b10f120c3437741278cf215ac1d2410780820f042bd81f112720c2c25d84a70b3a0f2c1d6840d0882023416282ad19da15bc0a1403386e613ac019830b097609fc358849304b617ec1ed83151a81030e25e83db0392030a080c3a7035606fc5d6834c81330c2c2bb83ac80d307cc27583730a6201cc06980691552089c6ba40818a362982027c3a70ade167a020cbab134e2f9402789631272278c50c855b131e1fd41aa8041010208642358187101e284c51b89470b8d020650c804f008202044b1898f0fea0d5449c89e30ab6170c5098773013203cc09340999432170c509877306aa001c49c89e30ab626ec48780991392142c30783c11a160e4c45f811107221d7451b888d1176334458a885908261ebc32b8cd6813328642e18a130ee60d5449c89e30ab626ec487842709b202646858739117e2d345f7821d042a237c07287a910d220fc08089f1097e15c435c83f308960ffa080c4a90482118204cc1eb020d02064b1898f0fea0d5449c89e30ab624bc133850d01020e7410c846b191e1bd40c3880f102e28a437c84c1103a1f54509879b10d6237c53282751a621d3c1e089c907f6196c68586c7119e154a040c93913c624bc4b185c314261dcc69b82708083013c4b1898f0fea0d5418f893913c628642ad876f013214144c78a190ede013c4b183551272278c3998bf7063e156c4dd890f0196129c685804113920204509812b020227c2095c49d0c1e142c399876f000e156c25f858311161afc42d8867198e1eb43fe886907fa195c21689a9188e0fca080c101045608dc07f8895031a2c8a080c1eb127204ac048c4a7011e0404290857501220b8c1674107820e04ae1d480fe820f129c0478101055615d411582370122148c2274101894e06441c481a6810324e4218830d0f12052452a846e808326ec4b1898f06aa1dbc487893913c6156c0658d0b0e662fdc18f8427010227c425f84ff0b0630340a48a13111626dc52d8041014e0d3204cc98f0fea28643b7804f12c60d5449c89e30e662fdc2ad892f06fa099c6078d371b6a04fc1c68d0b0102272429f8099142616943eb81cb0659026649c8431061a1e2423782110cb102061d484ce809f2f9449c89e31432156c4dd890f0fea001c027857b0102284c3b9809906a6135c09d8107073a07dc32f88d911be2384471823f10d221ec44881951392142c24e89a9157616b40d9810101e6)))) (q (q (ReplayFast.packedGroup 6 0xe7410c82f708d620543d88807188a04bc14082bd0482091c02a805b056a240c22e8019010e1ef43d080e5023e2332034c04103f2002435383c10602129c0a180d502ce14b4481402d808207e4004802d009b13ac1bc8d410cea17ea016c00900821a9c354802d0b9500fe01389c90082006c0fc87f500121a9c0098a13131e16542b786a90b961a3434083c1075a125405c803f12c6183c026865f05ee31ac235404d83f21a9c18084a7021900fe02081f900121a9c2ca856f0b960eb405f80c509d60dcc55e85b301fe14ca013c04100361fd400480131426263c0348963004e197c1ce846b1452237c01c85510e9e1ce413840398012010435381330759009e02080090d4e07e4298801f00d20f040a1808f01a9007e2ca856f0b91006e4c787f5063e24e44f180410012004c50989bb121e24bc26b801b1392143c00f8567073e157405d861d047a31cc3ae8a290ff60fe41fd83fd0df2130446f874f0caa1b1432f86c30cae1474517812f12c5007e00d87f5125e135c00f893904ce002402086a713c6004c509898f03e60f046858393085227c41bc80270cbe18bc2a885cb001201043538349005b1a8c1d684ad1205009e00480410d4e0c04083837c8037002402080af09b2109c3fa893904ce135c497898f063e001c4f189f1027e12fc281811d079a158c58c81df082a106c3008843048220ec1a3881b00360ffa00fc98f063e0024020893913c626ec2ca83c1075a342c053873907261224620841913e2203c40b8113146e1e6c43581b512e60e041c189c905b2080c0ba8b3f0a9e1544076400997560022008c35512c500265f28a190e6624e44f1898f1376243c3fa831f0022258c1aa8009005a342c1c9801f0eda141c0888ae5019628dc3cd80cd0aae00e200fc963007e263c1c98355063e1ccc49c89e3134e26ec4878041142610c405a856701e62614294862f101e205451482470486007c3cd87b10f9e0e0c322817902f601340958159122a27241fd808300aa0874013404d843208ec33182b3009a0c8a05aca130a5610c44d38041016a03dc2b980c3120503de4d38041015a284c218852b0612258c399898f0e3a01ec6a085fb0d1a1a8448184ab002e19843c4857d058211aa05ac041015a284c25880490a26023e2b98902807f263c1c98355063e1ccc38e893913c626ec4978267188210645b3880f102e046408a8a370f361f64429886b162a22941c18241003e34042878b1b042600fc20e88d3108626f44df403f8a1e01d443b890c805b00243fa898f12c60d5418f8733134e24e44f18041005a1db42838ae50f0e14840f9803f011e15cc48182a705c604ec163408f8f0e023c17180ff054608ac163403f8082269c3fa898f12c60d5449c89e3063e1ccc016876d15ca07cc00485070a421e1c497837d065a00cc2a885730b7e16e409f8903054e26bc1c54033865a1e1c1a6808d0cee1c12016c00912c61fd449c89e3134e263c0208a13015a10c4295802d0066272401f846b102e21ac07b89030956005c20580b50ace03cc66589f10a3e36ca05ac52b006603dc4818041074e15cc05a85dc81ef10c4061c6a1041a340a05ac041086214ac18484ed00f635042fd86a1120612ac6c780170cc2059c20581c3035501ee276851f090900fe3c482a0806710c42958189069900263fa898f12c60d5418f87331272278c4dd890f0a8200cc685839300121db4283811115ca032c51b879b019a00e62b18a9f1452056c4194009931e342c1c9896306aa24e44f189a70082284c0568431001209644e480390ace03cc4c28529119a205c120811310d6332c30089f10a3e164c0f640398082269c0fc898f1a1615041aa893913c61c742b7843b13e212fc01c846b0432203c17f87f3146e237414b8299153e1f1c09181211a2500e62b78431061a0c2401c4009931e258c1aa89a71272278c4dd8041125e099c6208b670832203c40b89f10226046408a8a370fb2214c004859309f622944e48161082a284400f8b1b00ea10dc05a890c80671fd44c7896306aa0c7c39989a71272278c02080330eda141c572804e80671fd44c7896306aa1ccc49c89e3134e010450980ad0862002c0168259139200cc2b380f3130a205c514886b11be332c54889f10caa147c2c98309007e0c54052403383f210c42b783a7032217740d58167037206f2016ca130fea269c02080ad0016263c4b18355063e24e44f1892f04ce064c5ca83a7101e205c2b38a370fb221ac09f8009139205840768c73137a32aa008c7f514321ccc4d3898f1272278c4dd890f008213ac008876d005a03e403d8d0b072604e40198a51147e06b2019c3930eda09ac18f87330e3a00cc32f8a03160a04f446c88e50a8a06dc51b879b14d620643e7832b07de11ec19b821f0f3e033c1948c510f961fdc2e2407b93921db435b84eb131e1fd418f87331272278c38e89a7121e010406181f906e605ac32f839d0e92239446f8819101221a40d683a702020ef42a885731206190407b81e513e212fc2808ccb08d226a407a83f303fa085c10282bb056e01ec17681a709e616da07bc0f701fe00bc11141ad9392263c18f893913c601040798cd3066e27c4108831506e613ac4b28291092601b469641018082269c27583bd020203dc07f802f04ae0aa45fa410183f20ef41b981e50201) (q (ReplayFast.packedGroup 6 0x1cc1f88427181a0dc44f8805b81a600bc0f140518002258c039825503c1006600087f5143200240af89390032258c4f1898f0ab60144509877300b60f0403c8d0a80b7000450c8a130ee61442028c30d086a01341cb85c0809b00042ad824b0ede1ccc0a484610e9500ce1b1825e8033002403880190b4a0f1a00cc1eb0f12058c370400997ca00044bb803300120cf400c890f1376286449787f51a160e3c04d855b01de14341ad8b0f048a1d7437a862f101e130425f87d50cb6198c5df8207145e1f440288ab502a607440944019801200cc4bb801912c6286449787f51a1608c41e3401987e212ec1b085150dc1002601989770992135c00489bb143224bc3fa8d0b071e263c2ad80ef0a1a001c33687390342310464786f50eba198c40784c1103a1e6c6298c708013135c0198977143224bc3fa8d0b01de14341c98009147a14f43b58773102e0c04509886b06fa006423c403392ee00cc50c892f0fea013404d8345078101363fa839d125e135c29e83c080870b940218227046a1152021c19108b20fc41d3834d062e3674344838a80670eec0008977125e14343fa80ef1432156c1d384c909ae263c016837d12c6010c29084f905be00cc2ba848100b60132021c0010a1a03bc50c855b09f20cb43b5804300b708445208055903a0f5a021c043063e001c28680ef1432156c4dd83a70992024419681a3009a195418686fb1a2a284c10e881d111a076447f404d87ce0b3a016c3a90059010e1d3859e805b000425d830b07e20ef41a682691b3900061f4800080330fe46984013873e0222004c55b17dd00065f28bab134e00b450c87f50032002404d8219000224e44f18043002603cc2b383251426197c57c87ee80271fd450c8001003200b4021839d0012026c10c89c9000e24e44f1890f07761b841e38d0b014e1ccc19080131426197c30782f70eda336c63788a311322a6446c84990d2e03d43cd8a6b17721eea009c0090dc207e41b1843108b60c7425b86ef000614ac00986611a8215344fc860101fe0d3c29a81a880870e74004809b04322724135893913c626ec487833d125e099c28c850f00ba3044437880f102e20543cd87d910d61ec440386c702a6084c29c8a130862049c3998045007e09e41dd80431a16198c190815a808b0e74437881710d6159c68389350eba2efc3e8812880870adc15e82d901562f1a01fc2ef190900664d3802d000228643fa80071272002404d89e31376243c01f83bb0032342c50983210e720e4c02180f30ace1b841e380a70eda0d4446c88e50f3629ac40c8c0717720e0c5b987af02f23342021c00900320d8c25380710d4e1b841e1808d008603fc130822b0e762c2c1ee404383f20d8c05b81af0b7e05ca01fc009078e002404d8001139224bc02e893913c6143c3fa826b0a32099c0168a19067a1ccc1dd86e11a16029c190839318822d5c40788170f361f64435838107061b1c0a98213019e00e42b38c73126a03b456e829b13b100e63f481dc805b269c00483c714321fd400483bb1a160e4c39c83210002272449c89e30a16156c003890f0ede2f0446c88df0f3629ac4348c07185a26a437087590e7a2b7c053864905ea03cc6004001934e000450c802d007200241e380090cfe0d8c29881f902e204c4069851709b21b84050803f087e10241fa826111620d64388820e8073269c49c89e30fea0e7400484270072010660683c6807309cc004402d800200b401c89a6807f14c40218449014900e600486e103f200e4050809f062212cc04580c680730024298893906c619fc37081f902e6034c050809f062212cc087808d018d00b60008a190fea269c213893913c600241dd8d0b078e0e4c1824001943200b43fa8009013609ac28c892f084e24e44f1800104320e74437881710d600e449a89f11a02107c28d8bcb09ee098c1308895008a10240328d8a80731fd41ce892f1272278c004809b04d6146410c886f102e21ac4078267134e00e427783c6807300b43fa89a703e608fc49c8267125e109c00389e31376002450980ad09620eec685803913e21c9463482130aa2172c2be8cbb0ebe106c08d811710861f740c184bf186e194c3f340398962144c25a867307ee240a000c02d09b2269c0958a1300120eec68583c70fea002404d826b0a3224e41338a3d1452237c40b886b101e29ac1c98739064200b449784d9084e001c4f189bb19b61db432b865d010211f442b844d13e220f425f8a93118a0ffc00085d4805b1fd400489a700721fbc4d3892f0012026c49c802d13c500e64d3892f0012026c49c89e31b6a0d143b98276805b34dc11887730b86284a014c1830709006e2578b88803310c43ca830d07c2351a009c363002a04d428f807b014200a2004cbab134e2f9401689c914321fd400c839f1272278c07985670036001c00480410026284c4c789bb0782342c39c803912c60d543078a230c5e2fbc40788150d8a197c32b865d146e1e6c3d88b15025e02f201cc3cb07821a9c1ea8965033a0c1a016ca190032010400d800912721364298802700722edc6b3806f0759009e35385950c1a0eb200cc00900821a9c013803f003215cc48186a30d520d240268d410bf610041d74019807e009c4e4801b131e1fd400480410d4e24e44f18013142626ec487802d12c60d5430780690cbe) (ReplayFast.packedGroup 6 0x2dcc07980f500761cf425c85af0f521f045178497177e0fec03f87be802700042ad876f073a2f044728819000a27242858a1300620dbc46f88691352238c44888d914d6227c3cd87331376243c38c898f08d6258c07d8319009203cc0098863166634c4108821f042e1bf41fd8289145e090434c85f1085617aa024c001063e1c64618873d0082342c195838308f61e7c10f8336808300041de835d051d00c649782bf16c1009e0008a1312ee00144e4850b1432156c3b787330fea26ec4878719061a01040a48bc1181a236446f89f1113e21a44d48027002a0eec018809b161a342c079819b0e86004c5998d3104da087410a86fd07f61de4517402794261324013898f009a258a020ca130f120c344bb80051392142c50c855b0ede1fd4264892f04ce0afc5b081b117de0e3468580190776000449780051392258c02e87f50992099c4c78665072a0d32018c00107761e241b18015094e1b841e183c5011a138c1048477054a2c7c22b4027800200141b9846701f60c6425d8479061a0a2401883aa8033001423383190976119c07d818c8023197c1ce8c82801f000418c8005094e0c3423c84bb059e1014163808d091e01dc145400597560012004cbb3000100161f48a1917ca006402487f512720f1c4c780050022000400c80491272278c01389f1097e010400487f5073e001c4c78005063e26144b18c73101e28a4305824b146e227c46f825109be17bc2f686f715ca1aec54840058002003c0fc853100120fc41b98004804f003c35381f90a6200241bc85c91ad6009c5db40498002003c00c853100121c6439987f5073e24e44f1856701e60104349876d1782236447288df113e29ac40c8869183e0124025842513e212fc2698b3307f2137402b89630c1617a42f786ff04da0cda02bc3f11695012e0fc84db0c2e0a1402d404981e6159c5f78bf71a160eec4c740418002003c50980ad00920104212400580e62f4400281948093003c2988009009212c421a8b9d079215245db401997ca0062020c4350962146c6d9840b0dde0b0c1ec852a803324e40078009003224bc3fa89e307620e7c2b3804109ae0d6c04d404193c61fd405789f10a0612fc1228270803300040048733009600643b687f5073e33ac5e040198e6624e40078009125e284c3fa80ad13c60ec400c84b1073e0afc19d8817145221ac46f8935152227c432a851b1b660102025c9390012159c4f1404188160bea016c92f013615e2007c3e9143200b4007800913e22f943fa839f009624e44f1868701e621b440c8a23131e0e7c020404b873e258c238893907e2057c18f89e302de1a1c10888691966237c18c8af508cd00b650c8be50012003c3fa802d12c6012c41a898e8097000449c89e301e60e7c5348a22805b0024007893913c61fd4079839f04d60fc4039815f03c611c4108831f066e28a446f8d2115ea119c0008373002a07ec18c819d07a60a3a00fcb5d064e324a007ca1917ca00240078939003e1fd41cf8519125e278c29e83c6803f0664007c0010012158421384d712721fd41cf8925137624bc4c789e303aa323c2bc831f0a1a08f437a8b590df2130c26088171452054440e801d0f6a237c08c80e90ad2067c1ff80a910721f6c117818480130fa45f28001001200b429881f314321fd402580af0d4e007c0078a1300ae01a4030860b05ee2ec417040618d4e02bc29881f312c6095404d8bd100c20694051406980021a9c1a0898f00d2182c64e40698d4e0d044b182550796018202bc6a703e6129c16483ad07c601a2025c0010a6207cc037839d00f218d450980ad0092055c258843507922d1c176840b1b66071c21284470096015c0008219131e0a1412587ff08d501e60f9896304aa026c02d81e909b60714030406f83e6057c00c89631426019c03886e107ce01a6046806f076d019e000876d0e6627544c7405786c60d040d2816c801f1a9c2988049096210d40078d7a805b2f94016404398c2000201bcc03000100b60008009084e286449787f5005a0e74021835b043200dc509865f05ee18d430580af13e224e44f1826710de09bc40b88150ac621ac3d888071526086c02b82bd1602304c0434037805a1fd4497804304320d6c1ce800703e624e422d84b113c6099c437880f102e205451b886b0f62019c1dd8d0b06421ce40348551000631a401b82fa80d3000411f890f0b9e172c27e851b0afa084c4f88cbb0ebe12fc08b88c5186e2b8c2ef85e71381019e00087f507ae263a01bc9f1006e102a021c7f5073a11c404d80431426197c49c89e3172a28a446f8cdb078202bc0a640438136258c0f9893908b612c418d82c30a56172c2c98043029900b63fa892f1376243c21389390032278c1338a13005a01441dd8d0b078e00041ad8a3d1452237c40b886b07260c8430580070e661db463181110722155c2b1879b14d61fec5dc8c1f19aa0bcc42b87e7107a220458086c080a309ac3fa898f06fa151c0338000805b000400c8a1303e6258c238809b01320d5c016876d0d26342c625803391ce28f200cc435025500265f2800903d628643fa8019073a25dc0288033008227c2028c98f00a20004032ca6908d5016e4b1807307e209544f88a7900b501460f5897712c609541f88073073a014450981f711b229ac0328ad700020a3c1e5896480cb))) (q (q (ReplayFast.packedGroup 6 0x15740168063101d003e00087f5131e0c7c26b892f000a27244dd8467001e1574073880f102e28dc3ec893913c6058411e801f07fa298a007c26b08ce1ccc3fa898f063e135c4978007000a27244dd890f0012003c1ce893913c6099c0b08b95101e205c40a8a370f3621ac403821300be342c54f802918a60e0c1958115030600e43cf87e500fa02cc10f8bbf0579017e0008b95102e1f644078a37063e0d3424d841912e6029c4bf81190db9009626b898f125e00144e487f5137600243b580ad00be072c0f980e7073e0094016405f800200144e48009015a1a4c3b587f5131e0c7c26b892f00be27c420b811d0a121084619880f11b2157467084a700c2077c4f14061937613241d180fd1a160e4c66a814e80bf000400480ad0ed6135c4c7892f0fea26ec00284db005a24e413380331a160e9c02d830b09760f9411681810ade148202dc7f519c20e7447288190af100ce0198036805b0004399855d073e203c5148a3714d6237c60f8bf30059016629386d702060e8c20283b480af0de46c3405383f203ec029846680ab00041d682830686029c36e897e80a70c6435383ad096e14bc37680030b31012e353830f096e0eb2011c79503f2001428f81350046042a018c0010f120c343ca80fb061e003c00a8373097604b400b84b70512024c1d5402d8ab233545638906803f074c612401d85a203ec04b40138caa08a2007c795061e12dc07d827f094e1b8400740118002105c304833f084100265d5800900621fd4009801f005a00040088a190ee600144e484230782342c5ae88d911be2384471889f109e21a443d889100a6000423885610ee6051424e8609000e243c2da85ad03ae073c0258687082e33241bd857f0d1e00741f6805f0cba1ee416b87b2809700042be839f0ee6243c4f8867113c603cc4318b450b221bf44428a1f0f8900460008a19003e011c32f839d0ee600144e4849d0c120f046858a030e72238c0088b3111221a5417c804b00a7142c4bb404b828a243c239837e808f0084016c3c7050900864b1809b008d007e1708001143200b42b0839f0ee600144e4849d0c1226ec4878021003e2bd432f818711b223944718b2f043e085c51b881911220bc417c833b01c21e743e081cf17e616c2010c00114321dcc4dd890f053a015200fc001063e15840038005139226ec48784230782342c5ae8739117e2fbc46c8ae50042038444f89e30442093414f801f082e044c67389f0805b0f1c016898f14321dcc1e0804b1a15013600086951911012e000824b08c211cc5a6402d8002263c18f8a190ee600144e4849d0c12258c023839d0cbe0f046858a030e720e6446c8b310f360ac41c0400997560022014c0010fea11c418f809b09ae24bc4dd802d16ae203c02c8053146e08ba012c31f0a75002600983c7000200c450c87730fea00144e48491125e12740098423131e135c025802912c609c4000892f0b4227c41258a190ee6124430480071376243c1c980091046238c4008c53162a131c66a855508210026000805d0ee6127430487d910a622446278439001223644728a37103209440a38a3280131dcc60784c719aa15541f682f301d60094004404b879e223421e402989ae00c43fa802914321dcc4978d6f12ed00a6000826b000a2724018842309760c2c253804b1a16013450c87390fea0e4c4c7831f09ae1dcc49780071376243c411883111c6205c62984c719aa155401680dd066221745dd87e5040200a2026ca190e721fd41c9898f063e1dcc026880f14521e6c46f8a270caa0b1c1498380809b000426b87f514321dcc49783930922263c48789bb0c1216144f888910e720c7c01680dd066203ac0a38221049a08045a9881d10560e02025c0130781011e000830b09760dcc25383ad00da0234143848f058900c65d5800100261fd45098047078e00c44b1898f050a0c7c4478a13002628643fa8047078e00c44b183970016012c142898f130a00ea025c001078e263c142831f0092223c235404980020c7c253830d0f120eb41eb808d103a2804167404780260f1c0008a130fea24bc15f8005139212440098a191376263c18f8047073e039c0ea855d16ae203c0298a370505011e0008a190fea004c5098019073a263c18f892f057e00144e484911376243c1e08047101e205c51487d910d6237c49c89e30a7e099c0a682250092156c3ae8c8f01da084c1b3865b0dfa01ac390404980021fd44e48491125e108c4f1853f04ce0534698842f181213da023ca190fea004c5098019073a263c4978b95007724e46d1403180020e5c002837301f60c6406b867b055d006625381ef06fa03ec007c00f0031004e5d5800112ee1c64002890f137628643fa89c90e661dbc2ad850b00261adc3498609093a22e42d2801114ea197432b85870b0200c401d85650136238417989e4807700043b78005139226ec4878719131e0c7c01d8963050a1b2a01dc0010ede1ccc13f8ceb1a4100c60008a19000a27244bb80131172195434987f50e661dbc304849d00221adc2d2855b099224bc133804703622fbc68583bb004f0b7c25385a306f9004e0008977000a27242858a190ab61dbc39987f51376243c38c8a13004e0e745e088d911ca237c47088e30f3629ac40c8869112230c44d48031028a004c1dd809b1a1608641908207180e) (ReplayFast.packedGroup 6 0x155c2b1823f02ba32ea00ac0010c120c7c20b804d0496140441081230e720e4c07a80150ff2203c61c8ca9042a042200ac001097e0c7c003879b047e231465d85d303660362009c001001f108c02b400b80022eac50c898f0d4e014c509896300160a140248a690599003600183c70c86000449780051392003c4f1850f001a1fd44c7831f09ae000c4dd823d0c3a0ff440e8282801f1fd4497800d131e000c00480df090600aa006c7f5131e0c7c26b892f0012000c0038005139226ec4878bab078228646858393001a278c2878012801b00040048bab14321fd400183c11a160e4c4c784d7000a27240068609125e001c4dd890f084613240a580df13e2168420b8963002a197c11c88cd0002142420b87390726001c075800f0fa6212c46c874f028221e43db8155045d00565d58a190d4e0414180400d800224bc001800513921fd44dd890f0012284c16882bf1432003404d80251272256c02e80e7073e278c0b080bb0ace18743ba875d0faa1fec47b88f90d8e26f466887c5049209f2006c7f50012284c1688a19125e0afc0018005139226ec4c7800d073a0054073855d102e21ac00b89e302c202ec11e856704261dd41fd82fd11ea196c3f3401780021fd400482d11432000c002842302960dd44f840158fea002450982d1143200341ce898f063e24bc15f8003000e00144e489bb121e0f04685893913c60584009cb95101e205c51b87d918a60152007c001000e28dc11f86d318a6139c274824d098a163c5dd8888801b00044c787f50012284c1688a19125e0afc00186a7000e00144e4890f0846012c00c896306fa002c073855d108a1684125880f102e205468589f1146e1ed43d8814b162a2e044f185670139000e3fa8009001e000c0068bab077628646858393127200043b68733000a1a4c04d895b139226ec48789e3002627c420b84bf0a022ffc35589711866162c46c8cd5159629c412487628027000400284230a3e2c72006c00f000600243fa80ad14260b446a3800d0626000400a836300460b440fc830d07860f1437084b706b20c0c29386af08a611645db836c801b000400289c9002a0d8c509802313e2105c1688a190e6602b46a3838d0136256c19e8145000e26ec487893900e20e9c4f182191a161404190800d16e6203c40b879b047e081c4298b8900ea04941c1400d80020c8428084bf00e2105c3998d47071a0cf40fc8145000e03d4072800d1096219446c83c30dc20f7c05384b700262b6c0ff838710f221c42e988290f3a1ea41c187c102fe2b8c5df856307f63422009c0010a0212fc20b87330afa162c2c480130b9615b42a886af099a1d3c32083fb18e229c4191882f05de092416e401380021ccc34d86990eaa2f042cd84cb016229c2006c0010a02105c003823f040e121c5c4858b0079000e004800f0fea0034001864300021fd4399876d0025000e0008003131e2eac50c87330eda27545d58a190eda0e7c399831f000e00144e4896304aa24e44f1856701e6334c5e089f111b2147c5358017006e342a00bc00109760c2c1a68bfd00da030447981bb050d003600080090fea003c001898f14260b4450c800d003a01944b1400d8002000c50982d114320e7c056898f063e00144e489bb121e00c4186878912c62c34142800d1a160d343c383bd077e12dc1eb8303103a1abc51282a706620844163400d80020e7c399831f131a2074512882b1a1e11d448887cf070603c40708883042a0b6c0bb817b0c66322420b858c800700045d58a190e66000c3b6800d002733ac670400d80022eac50c80030eda1ccc4c784a700ce258c12a830b0976065c6858bfd072623cc475882914721f3c0098cda8007000449c81f9000a02b4509801f004e258c12a80fb0e3e0c64279801703b6103c0368095000603fc0d28165044e172414481c90019000e000831903b601b400b804103f200a4017802d0352000c2b781f50a5e240c35285bd07b607140b6402d8382063c052852b05d629f2014c4030512000c29582e70352062c1ed402780022eac50c8065131d007e0008a13015a2eac50c898f063e00c41868789094e258c005828507ae2074512882b0662084416782c7011a0a4c1a6899a801f190c00087f5125e003c04d835b1376243c00f876d1272278c1dd8d0b07260e4447586de803f000449780051392003c04d805d0fea0d6c4ad833d1376243c0048a13004a039c1cf893913c6058430e87d50d8e054c00f82190676011440b886b0425007e000805d06b6039c30e87d5003e054c36388a1073e159c3ae833d000e0eec0138d0b15ba091434d824916bd009e0008509082e0e7c07380ad00ba0d6c003830d0f120eec6858321147a2d5c4078817039a074c44f88530dc610dc24a845f0dd612943468c5e804b0004509892f000a272404d805d0fea0d6c4ad890f001224e44f1826702c200941ce8219164e21bc40b88150fb21ec4363803f050100965098009015a0c343c484a707760f0c1e286e1096e023418182cb0ca2138a007c64309ae263c497800513921fd44dd8009001e258c012802900860142012c00100121fd44c7800f12c6009418f84d7015a284c0058a690665009649c8266801f009426b898f125e00144e487f513760024007876d005224e4133803300b6342c013804f0a4100a6000876d0d26)) (q (ReplayFast.packedGroup 4 0x544f180f3001e27c432180010a0212fc20b865f0ace35dc0428b35194a21c439a873701c62e22007c001001a0024001800e802b000400880051392004c30486b7131e07e435384230296149c3878a190032258c12a8233026e05c406980c908d9004600080130016263c18f81f90d4e001c00289c908462eac50c839f1272278c0798567002a27c425f8501199631cc432886906a6227c00888df100a342c39c8a510d762cd200ac3790a3e17246b58b9f176d004e000800b131e00144e4842300a6284c4b182d1050a286401d839f01e6159c4c2881710d6332c02b89f0801700044c7831f03f21a9c0038005139226ec4878bab1432002c3048013073a197c00a89e3002e27c420b84bf0a0200644b1825504660f0468587390472007459a85570ac61e94442801b10f221c443a88190f6e28c4405886110f62dcc2688211113a0484068817d0696090412785e5050e29c417684a08037006c65d401d8002140425f8417028a001c06d80f501ca05a40898b8915c221c443a85d3147221445b8874f0f72132c01a4019993a000200bc001001f0014007401583f2001402c4013800200144e4800b0c122eac50c898f063e001c4dd890f078224e402380211a16278c1258393002627c420b84bf0a02208409180151446217c122880f0ba2) (ReplayFast.packedGroup 1 0xb6b17ca0fa400183c7001a000c3fa8007000a27244dd8009131e002c00980110736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h60 h95 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3514,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4152,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1737 u50 50),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z264,Z3752,Z264,Z264⟩,Z996,(R u101 Z1940 101),Z2797⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,Z1210,Z2225,(R u57 Z2928 57)⟩,⟨⟨(R Z620 u5 5),(R Z4031 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1469 u31 31),Z2385,Z3298⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u50 50),Z1813,Z2680⟩,⟨⟨(R u71 Z321 71),Z3786,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1049 u5 5),Z2030,Z2833⟩,⟨⟨Z509,Z3946,Z509,Z509⟩,(R u57 Z1242 57),Z2257,(R u57 Z3014 57)⟩,⟨⟨Z678,(R (R Z4073 u32 32) u50 50),Z678,Z678⟩,Z1520,Z2432,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,Z1866,Z2700⟩,⟨⟨(R u71 Z368 71),Z3830,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u57 Z2070 57),Z2869⟩,⟨⟨Z541,Z3972,Z541,Z541⟩,(R Z1362 u31 31),Z2276,(R u57 Z3123 57)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4102,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R u95 Z1583 95),Z2475,Z3384⟩⟩,⟨⟨⟨Z178,Z3675,Z178,Z178⟩,Z958,(R u37 Z1907 37),Z2769⟩,⟨⟨Z446,Z3877,Z446,Z446⟩,(R u95 (R u71 Z1163 71) 95),Z2183,Z2894⟩,⟨⟨Z583,Z3995,Z583,Z583⟩,Z1425,Z2345,(R Z3237 u31 31)⟩,⟨⟨Z788,Z4136,Z788,Z788⟩,(R u95 Z1636 95),Z2601,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4156 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1754,Z2653⟩,⟨⟨Z284,Z3757,Z284,Z284⟩,Z1018,(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨Z484,(R Z3927 u50 50),Z484,Z484⟩,Z1217,Z2232,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z628,(R Z4035 u32 32),Z628,Z628⟩,(R u95 Z1487 95),Z2394,Z3303⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1819,Z2684⟩,⟨⟨(R u7 Z335 7),Z3792,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1067,Z2049,Z2839⟩,⟨⟨Z519,(R Z3954 u50 50),Z519,Z519⟩,(R u57 Z1251 57),Z2263,(R u122 Z3092 122)⟩,⟨⟨Z700,(R Z4077 u32 32),Z700,Z700⟩,Z1530,Z2440,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,Z1870,(R u37 Z2716 37)⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,Z1125,Z2117,Z2880⟩,⟨⟨Z549,(R Z3977 u60 60),Z549,Z549⟩,(R Z1366 u31 31),(R u101 Z2304 101),(R Z3180 u58 58)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4111 u60 60),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,(R u95 Z1588 95),Z2484,Z3390⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,Z969,(R u37 Z1913 37),Z2781⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,(R u71 Z1174 71),Z2195,Z2908⟩,⟨⟨Z593,Z3999,Z593,Z593⟩,Z1429,Z2349,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z795,Z4140,Z795,Z795⟩,(R u95 Z1642 95),Z2615,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z4161,Z864,Z864⟩,Z1761,(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,Z1022,(R u101 (R u71 Z1999 71) 101),Z2808⟩,⟨⟨Z492,(R Z3934 u60 60),Z492,Z492⟩,Z1222,Z2241,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z635,Z4048,Z635,Z635⟩,Z1506,Z2408,Z3308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1839,Z2689⟩,⟨⟨(R u7 Z341 7),Z3816,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,Z2054,Z2855⟩,⟨⟨Z525,Z3958,Z525,Z525⟩,(R Z1310 u58 58),Z2267,(R Z3103 u123 123)⟩,⟨⟨(R u7 Z710 7),Z4085,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1540,Z2459,Z3335⟩⟩,⟨⟨⟨Z155,Z3656,Z155,Z155⟩,Z938,(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨Z410,Z3855,Z410,Z410⟩,Z1129,(R Z2141 u58 58),Z2884⟩,⟨⟨Z569,Z3981,Z569,Z569⟩,(R (R Z1391 u89 89) u123 123),Z2329,(R Z3184 u58 58)⟩,⟨⟨Z765,Z4125,Z765,Z765⟩,(R u95 Z1592 95),(R u57 Z2499 57),Z3430⟩⟩,⟨⟨⟨Z186,Z3718,Z186,Z186⟩,Z977,(R u101 Z1932 101),Z2788⟩,⟨⟨Z457,Z3885,Z457,Z457⟩,Z1186,(R (R Z2217 u105 105) u123 123),(R u57 Z2919 57)⟩,⟨⟨Z597,Z4017,Z597,Z597⟩,Z1433,Z2368,Z3272⟩,⟨⟨Z799,(R Z4144 u60 60),Z799,Z799⟩,(R u37 (R u1 Z1677 1) 37),Z2620,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R Z4165 u60 60),Z875,Z875⟩,Z1787,Z2676⟩,⟨⟨(R u7 Z305 7),Z3771,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,Z2023,Z2817⟩,⟨⟨Z499,Z3940,Z499,Z499⟩,Z1226,Z2253,(R u57 Z3010 57)⟩,⟨⟨(R Z649 u69 69),(R Z4066 u32 32),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1510,Z2414,Z3314⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,Z912,Z1844,Z2693⟩,⟨⟨(R u71 Z364 71),Z3826,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1100,Z2058,Z2860⟩,⟨⟨Z532,Z3964,Z532,Z532⟩,(R Z1314 u58 58),Z2271,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z723 7),Z4096,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1552,Z2464,Z3351⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,Z948,(R u101 Z1901 101),Z2757⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3873,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1141 7),(R Z2165 u105 105),Z2888⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,Z1402,Z2339,(R Z3233 u31 31)⟩,⟨⟨Z776,Z4130,Z776,Z776⟩,(R u95 Z1604 95),(R u122 Z2587 122),Z3437⟩⟩,⟨⟨⟨Z190,Z3724,Z190,Z190⟩,Z991,(R u101 Z1936 101),Z2793⟩,⟨⟨Z469,Z3890,Z469,Z469⟩,Z1198,(R Z2221 u123 123),(R u57 Z2924 57)⟩,⟨⟨Z605,Z4025,Z605,Z605⟩,Z1440,Z2380,Z3294⟩,⟨⟨Z803,Z4148,Z803,Z803⟩,Z1712,Z2639,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z823 1),(R Z4153 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1750,(R Z2645 u123 123)⟩,⟨⟨Z265,Z3753,Z265,Z265⟩,Z999,Z1957,Z2798⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,Z1212,Z2227,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z621 u5 5),Z4032,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1470 u31 31),Z2388,Z3299⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1814,Z2681⟩,⟨⟨(R u71 Z330 71),Z3787,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2031,Z2834⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,(R u57 Z1244 57),Z2258,(R u57 Z3015 57)⟩,⟨⟨Z696,(R Z4074 u32 32),Z696,Z696⟩,Z1527,Z2434,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,Z1867,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z3831,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1122,(R u57 Z2074 57),Z2870⟩,⟨⟨Z545,(R Z3974 u50 50),Z545,Z545⟩,(R Z1363 u31 31),(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z746 71),Z4106,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u95 Z1584 95),Z2476,Z3385⟩⟩,⟨⟨⟨Z179,Z3689,Z179,Z179⟩,Z961,(R u37 Z1908 37),Z2773⟩,⟨⟨Z447,Z3878,Z447,Z447⟩,(R u71 Z1167 71),Z2191,Z2904⟩,⟨⟨Z586,(R Z3996 u60 60),Z586,Z586⟩,Z1426,Z2346,Z3245⟩,⟨⟨Z790,(R Z4137 u60 60),Z790,Z790⟩,(R u95 Z1637 95),Z2606,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4157 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1757,Z2654⟩,⟨⟨Z285,Z3758,Z285,Z285⟩,Z1019,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z489,(R Z3928 u50 50),Z489,Z489⟩,Z1219,Z2234,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z629,(R Z4044 u50 50),Z629,Z629⟩,(R (R Z1498 u89 89) u125 125),Z2401,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1821,Z2685⟩,⟨⟨(R u7 Z336 7),Z3793,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),Z2051,Z2841⟩,⟨⟨Z520,Z3955,Z520,Z520⟩,(R u57 Z1253 57),Z2264,(R u122 Z3093 122)⟩,⟨⟨Z701,(R Z4078 u32 32),Z701,Z701⟩,Z1534,Z2450,Z3328⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,Z926,(R u37 Z1876 37),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1126,Z2135,Z2881⟩,⟨⟨Z552,Z3978,Z552,Z552⟩,(R Z1367 u31 31),(R u101 Z2311 101),(R Z3181 u58 58)⟩,⟨⟨Z758,Z4117,Z758,Z758⟩,(R u95 Z1589 95),Z2485,Z3403⟩⟩,⟨⟨⟨Z183,Z3713,Z183,Z183⟩,Z970,(R u37 Z1914 37),Z2783⟩,⟨⟨Z454,Z3882,Z454,Z454⟩,(R u95 (R u71 Z1175 71) 95),Z2201,Z2909⟩,⟨⟨Z594,(R Z4011 u50 50),Z594,Z594⟩,Z1430,Z2351,Z3264⟩,⟨⟨Z796,(R Z4141 u50 50),Z796,Z796⟩,Z1658,Z2616,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z865,(R Z4162 u60 60),Z865,Z865⟩,Z1763,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),Z2811⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,Z1223,Z2250,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z638,Z4049,Z638,Z638⟩,Z1507,Z2409,Z3309⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1840,Z2690⟩,⟨⟨(R u7 Z342 7),Z3820,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,Z2055,Z2856⟩,⟨⟨Z526,Z3959,Z526,Z526⟩,(R Z1311 u58 58),Z2268,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z714 7),Z4088,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1541,Z2460,Z3336⟩⟩,⟨⟨⟨Z156,Z3658,Z156,Z156⟩,Z940,(R u101 Z1892 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),(R Z2142 u58 58),Z2885⟩,⟨⟨Z570,Z3982,Z570,Z570⟩,Z1394,Z2330,Z3211⟩,⟨⟨Z769,(R Z4126 u60 60),Z769,Z769⟩,(R u95 Z1594 95),(R u57 Z2503 57),Z3432⟩⟩,⟨⟨⟨Z187,Z3719,Z187,Z187⟩,Z979,(R u101 Z1933 101),Z2790⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,Z1189,(R Z2218 u105 105),(R u57 Z2921 57)⟩,⟨⟨Z598,(R Z4019 u32 32),Z598,Z598⟩,Z1437,Z2370,Z3278⟩,⟨⟨Z800,Z4145,Z800,Z800⟩,(R u37 (R u1 Z1678 1) 37),Z2626,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z876,(R Z4166 u60 60),Z876,Z876⟩,Z1788,Z2677⟩,⟨⟨(R u7 Z314 7),Z3773,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1034,Z2025,Z2824⟩,⟨⟨Z500,Z3942,Z500,Z500⟩,Z1227,Z2254,(R u57 Z3011 57)⟩,⟨⟨(R Z651 u69 69),(R Z4070 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1517,Z2415,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1853,Z2694⟩,⟨⟨(R u71 Z365 71),Z3827,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,Z2059,Z2861⟩,⟨⟨Z535,(R Z3965 u32 32),Z535,Z535⟩,(R Z1335 u89 89),Z2272,(R u57 Z3116 57)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4097 u60 60),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u95 Z1580 95),Z2469,Z3372⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,Z950,(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨Z440,Z3874,Z440,Z440⟩,(R u7 Z1145 7),Z2170,Z2889⟩,⟨⟨Z575,Z3991,Z575,Z575⟩,Z1408,Z2341,(R Z3234 u31 31)⟩,⟨⟨(R Z779 u32 32),Z4132,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u95 Z1605 95),(R Z2590 u113 113),Z3441⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,Z992,(R u101 Z1937 101),Z2794⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,Z1201,(R (R Z2222 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z609,Z4026,Z609,Z609⟩,Z1441,Z2381,Z3295⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,Z1723,(R (R Z2641 u113 113) u123 123),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z830 1),(R Z4154 u50 50),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z267,Z3754,Z267,Z267⟩,Z1004,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z480,Z3923,Z480,Z480⟩,Z1213,Z2228,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z625 u5 5),Z4033,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1472,Z2389,Z3300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,Z1817,Z2682⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3789,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,Z2035,Z2836⟩,⟨⟨Z514,Z3951,Z514,Z514⟩,(R u57 Z1245 57),Z2259,(R Z3024 u60 60)⟩,⟨⟨Z697,(R Z4075 u32 32),Z697,Z697⟩,Z1528,Z2435,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,Z1868,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z370 71),Z3833,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u57 Z2076 57),Z2874⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,(R Z1364 u31 31),(R u37 Z2291 37),Z3158⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4107,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R u95 Z1585 95),Z2482,Z3386⟩⟩,⟨⟨⟨Z180,Z3707,Z180,Z180⟩,Z964,(R u37 Z1910 37),(R Z2776 u50 50)⟩,⟨⟨Z450,Z3879,Z450,Z450⟩,(R u95 (R u71 Z1169 71) 95),Z2193,Z2906⟩,⟨⟨Z587,Z3997,Z587,Z587⟩,Z1427,Z2347,(R u95 Z3246 95)⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,(R u95 Z1639 95),Z2607,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4159 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1758,Z2657⟩,⟨⟨Z287,Z3759,Z287,Z287⟩,Z1020,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z490,Z3932,Z490,Z490⟩,Z1220,Z2236,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z631,Z4045,Z631,Z631⟩,Z1500,Z2404,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,Z1822,Z2686⟩,⟨⟨(R u7 Z337 7),Z3794,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1075 u69 69),Z2052,Z2843⟩,⟨⟨Z522,Z3956,Z522,Z522⟩,Z1288,Z2265,(R u122 Z3094 122)⟩,⟨⟨Z702,Z4080,Z702,Z702⟩,Z1537,Z2456,Z3333⟩⟩,⟨⟨⟨Z153,Z3653,Z153,Z153⟩,Z932,(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R u1 Z392 1),Z3841,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1127,(R Z2138 u58 58),Z2882⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,Z1375,(R u101 Z2317 101),Z3182⟩,⟨⟨Z759,(R Z4120 u50 50),Z759,Z759⟩,(R u95 Z1590 95),Z2486,Z3424⟩⟩,⟨⟨⟨Z184,Z3715,Z184,Z184⟩,Z972,(R u37 Z1915 37),Z2784⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,Z1182,Z2203,Z2910⟩,⟨⟨Z595,(R Z4014 u60 60),Z595,Z595⟩,Z1431,Z2356,Z3266⟩,⟨⟨Z797,Z4142,Z797,Z797⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3471⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z4163,Z866,Z866⟩,Z1765,Z2674⟩,⟨⟨(R Z296 u69 69),Z3767,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,Z2011,Z2813⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,Z1224,Z2251,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z644,(R Z4059 u50 50),Z644,Z644⟩,Z1508,Z2411,Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1842,Z2691⟩,⟨⟨(R u7 Z343 7),Z3821,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1097,Z2056,Z2858⟩,⟨⟨Z529,Z3961,Z529,Z529⟩,(R Z1312 u58 58),Z2269,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z716 7),(R Z4091 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1542,Z2461,Z3337⟩⟩,⟨⟨⟨Z157,Z3663,Z157,Z157⟩,Z945,(R u101 Z1898 101),Z2753⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R Z2143 u58 58),Z2886⟩,⟨⟨Z571,Z3983,Z571,Z571⟩,Z1396,Z2332,Z3219⟩,⟨⟨Z771,(R Z4127 u60 60),Z771,Z771⟩,(R u95 Z1595 95),(R Z2511 u50 50),Z3433⟩⟩,⟨⟨⟨Z188,Z3721,Z188,Z188⟩,Z980,(R u101 Z1934 101),Z2791⟩,⟨⟨Z460,Z3888,Z460,Z460⟩,Z1194,(R (R Z2219 u105 105) u123 123),(R u57 Z2922 57)⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,Z1438,Z2376,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨Z801,Z4146,Z801,Z801⟩,(R u101 (R u65 Z1692 65) 101),Z2627,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z878,Z4167,Z878,Z878⟩,Z1791,Z2678⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3774,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1038,Z2028,Z2829⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,Z1228,Z2255,(R u57 Z3012 57)⟩,⟨⟨Z652,(R Z4071 u32 32),Z652,Z652⟩,Z1518,Z2418,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,Z1854,Z2696⟩,⟨⟨(R u71 Z366 71),Z3828,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,Z2060,Z2862⟩,⟨⟨Z538,Z3968,Z538,Z538⟩,Z1341,Z2273,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z740 71),(R Z4098 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u95 Z1581 95),Z2472,Z3375⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,Z952,Z1905,Z2767⟩,⟨⟨Z443,Z3875,Z443,Z443⟩,(R Z1151 u31 31),Z2175,Z2890⟩,⟨⟨Z576,Z3992,Z576,Z576⟩,(R (R Z1417 u32 32) u60 60),Z2342,(R Z3235 u31 31)⟩,⟨⟨(R Z782 u32 32),(R Z4134 u50 50),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u95 Z1633 95),Z2594,Z3443⟩⟩,⟨⟨⟨Z259,Z3746,Z259,Z259⟩,Z994,(R u101 Z1938 101),Z2795⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R Z1206 u32 32),Z2223,(R u57 Z2926 57)⟩,⟨⟨Z611,(R Z4028 u50 50),Z611,Z611⟩,Z1444,Z2382,Z3296⟩,⟨⟨Z811,(R Z4150 u60 60),Z811,Z811⟩,Z1727,(R (R Z2642 u113 113) u123 123),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z833,(R (R Z4155 u50 50) u60 60),Z833,Z833⟩,Z1752,Z2647⟩,⟨⟨(R Z269 u5 5),Z3756,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,(R u37 (R u7 Z1971 7) 37),Z2800⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,Z1215,Z2230,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z626,Z4034,Z626,Z626⟩,(R Z1473 u31 31),Z2392,Z3301⟩⟩,⟨⟨⟨Z61,Z3586,Z61,Z61⟩,Z894,Z1818,Z2683⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,Z1058,Z2048,Z2837⟩,⟨⟨Z515,Z3952,Z515,Z515⟩,(R u57 Z1248 57),Z2262,(R u122 Z3089 122)⟩,⟨⟨Z699,(R (R Z4076 u32 32) u60 60),Z699,Z699⟩,Z1529,Z2439,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,Z1869,(R u37 Z2712 37)⟩,⟨⟨Z386,Z3835,Z386,Z386⟩,Z1124,(R u57 Z2080 57),Z2875⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,Z1365,Z2299,(R Z3179 u58 58)⟩,⟨⟨(R u71 Z749 71),(R Z4108 u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u95 Z1586 95),Z2483,Z3388⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,Z966,(R u37 Z1911 37),Z2780⟩,⟨⟨Z452,Z3880,Z452,Z452⟩,(R u95 (R u71 Z1172 71) 95),Z2194,Z2907⟩,⟨⟨Z588,Z3998,Z588,Z588⟩,Z1428,Z2348,(R u95 Z3257 95)⟩,⟨⟨Z794,Z4139,Z794,Z794⟩,(R u95 Z1641 95),Z2610,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4160,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1760,Z2666⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,Z1021,(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨Z491,(R Z3933 u60 60),Z491,Z491⟩,Z1221,Z2238,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z632,(R Z4047 u60 60),Z632,Z632⟩,Z1505,Z2406,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1834,Z2687⟩,⟨⟨(R u7 Z339 7),Z3805,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2053,Z2850⟩,⟨⟨Z523,(R Z3957 u60 60),Z523,Z523⟩,Z1300,Z2266,Z3095⟩,⟨⟨Z704,Z4084,Z704,Z704⟩,Z1538,Z2458,Z3334⟩⟩,⟨⟨⟨Z154,Z3654,Z154,Z154⟩,Z935,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z398 1),Z3854,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1128,(R Z2140 u58 58),Z2883⟩,⟨⟨Z568,Z3980,Z568,Z568⟩,(R u95 Z1384 95),(R (R Z2325 u105 105) u125 125),(R Z3183 u58 58)⟩,⟨⟨Z762,(R Z4121 u50 50),Z762,Z762⟩,(R u95 Z1591 95),Z2487,Z3427⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,Z974,Z1931,Z2786⟩,⟨⟨Z456,Z3884,Z456,Z456⟩,Z1183,Z2205,Z2911⟩,⟨⟨Z596,Z4015,Z596,Z596⟩,Z1432,Z2359,Z3267⟩,⟨⟨Z798,Z4143,Z798,Z798⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3475⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z869,Z4164,Z869,Z869⟩,Z1773,Z2675⟩,⟨⟨(R Z298 u69 69),Z3769,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,Z2022,Z2815⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,Z1225,Z2252,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z647 u69 69),(R Z4062 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1509,Z2412,Z3311⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,Z1843,Z2692⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1098,Z2057,Z2859⟩,⟨⟨Z531,Z3962,Z531,Z531⟩,(R Z1313 u58 58),Z2270,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z720 7),(R Z4092 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1551,Z2463,Z3339⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,Z947,(R u101 Z1899 101),Z2755⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R u122 Z2159 122),Z2887⟩,⟨⟨Z572,(R Z3984 u32 32),Z572,Z572⟩,Z1397,Z2335,Z3232⟩,⟨⟨Z773,Z4129,Z773,Z773⟩,(R u95 Z1603 95),(R u122 Z2578 122),Z3434⟩⟩,⟨⟨⟨Z189,Z3722,Z189,Z189⟩,Z981,(R u101 Z1935 101),Z2792⟩,⟨⟨Z467,Z3889,Z467,Z467⟩,Z1195,(R (R Z2220 u105 105) u123 123),(R u57 Z2923 57)⟩,⟨⟨Z602,Z4024,Z602,Z602⟩,Z1439,Z2378,Z3291⟩,⟨⟨Z802,(R Z4147 u50 50),Z802,Z802⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,Z1799,Z2679⟩,⟨⟨(R u71 Z320 71),Z3784,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),Z2029,Z2832⟩,⟨⟨Z505,(R Z3945 u32 32),Z505,Z505⟩,(R u57 Z1239 57),Z2256,(R u57 Z3013 57)⟩,⟨⟨Z675,(R Z4072 u32 32),Z675,Z675⟩,Z1519,Z2420,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z916,Z1865,Z2697⟩,⟨⟨(R u71 Z367 71),Z3829,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,(R u57 Z2067 57),Z2863⟩,⟨⟨Z540,Z3971,Z540,Z540⟩,Z1349,Z2275,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z4101,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u95 Z1582 95),Z2473,Z3382⟩⟩,⟨⟨⟨Z162,Z3674,Z162,Z162⟩,Z956,(R u37 Z1906 37),Z2768⟩,⟨⟨Z444,Z3876,Z444,Z444⟩,(R u71 Z1161 71),Z2179,Z2891⟩,⟨⟨Z581,(R Z3993 u50 50),Z581,Z581⟩,Z1421,Z2343,(R Z3236 u31 31)⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,(R u95 Z1634 95),Z2597,Z3445⟩⟩,⟨⟨⟨Z263,Z3750,Z263,Z263⟩,Z995,(R u101 Z1939 101),Z2796⟩,⟨⟨Z477,(R Z3910 u32 32),Z477,Z477⟩,Z1209,Z2224,(R u57 Z2927 57)⟩,⟨⟨Z615,Z4030,Z615,Z615⟩,Z1447,Z2383,Z3297⟩,⟨⟨(R u1 Z814 1),Z4151,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1735 u50 50),(R Z2643 u113 113),Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
