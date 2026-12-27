import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s1717932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 87650737709102135901454371) (lf 13422559304) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015575691422) (lf 1062977070778040484)) (node (node (lf 9887797121271134814221) (lf 3449251) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 57727649128487) (lf 8560226109437932765320) (lf 15906726117)) (node (node (lf 86321931657349) (lf 10201333784) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 14698569875) (lf 16577798329)) (node (node (lf 10404224882845128286226) (lf 117659824472116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542185) (lf 14967070875) (lf 3522841))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1695870) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 8560118005452542083208) (lf 1794243) (lf 1958125)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 972894631594852500) (lf 8389501021)) (node (node (lf 85837127537679366701088780) (lf 125356540198966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228341787) (lf 121510666338508) (lf 3408169))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 15301836900) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 15638257865)) (node (node (lf 7674638256168252833928) (lf 1105984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 13758931085) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 13892911144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 9076798002144061472918) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 12483280954) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389091373) (lf 53332555735073) (lf 3473717))) (node (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 7449960547)) (node (node (lf 29139004497941) (lf 1032199) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 12396576851988690042896) (lf 2023543)) (node (node (lf 84628054252200188107194376) (lf 116559775957036) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642841255) (lf 14564384969) (lf 3244303)) (node (node (lf 53328528777241) (lf 14227767363) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 8634112179769926238370) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 13422805064) (lf 11476983971) (lf 11476983971)) (lf 4362543137) (lf 61029808365639)) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 89464347826477860678582308) (lf 647245) (lf 15906676909)) (node (node (lf 117108257235077) (lf 10201579544) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 46734814781461) (lf 1777849)) (node (node (lf 87421711769747) (lf 12080611380) (lf 87421711769747) (lf 87421711769747)) (lf 11511056563710617616424) (lf 53332555817045) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063587) (lf 126458065109076) (lf 99517145063587) (lf 99517145063587)) (lf 46734143692805) (lf 57731273498697)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 1679437) (lf 1941713)) (node (node (lf 84023517438318590189256710) (lf 126454307012636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 47834326425623) (lf 69826975096895)) (node (node (lf 720662262378037388) (lf 12482773050) (lf 720662262378037388) (lf 720662262378037388)) (lf 138001528610971) (lf 1826911) (lf 3522857))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 8412526040113757855906) (lf 1032316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412670172896167502018) (lf 15638241481)) (node (node (lf 3422740499) (lf 13422878792) (lf 3422740499) (lf 3422740499)) (lf 1062946280693858444) (lf 663631) (lf 13651140118577370775602)) (node (node (lf 18143619768341) (lf 125355600674856) (lf 18143619768341) (lf 18143619768341)) (lf 34638441930775) (lf 48934106603593) (lf 3449251)) (node (node (lf 14966595743) (lf 647232) (lf 14966595743) (lf 14966595743)) (lf 8389140533) (lf 12986944727638820388896) (lf 3408183))) (node (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 57729796874309) (lf 15906726115)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 941365585509941392) (lf 7986798679)) (node (node (lf 119307280507017) (lf 126455380754476) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925158) (lf 14564368537) (lf 3178773)) (node (node (lf 53330676293657) (lf 786499) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 59930430971973) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 14362992726) (lf 29139809902627) (lf 29139809902627)) (lf 565315) (lf 108203214782563847118569510)) (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347826477860678565896) (lf 876635) (lf 1957999)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 12544182333624451366932) (lf 8523849851)) (node (node (lf 102815008776339) (lf 12214362166) (lf 102815008776339) (lf 102815008776339)) (lf 12416639145) (lf 53332555767837) (lf 3457315))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 125358687682646) (lf 125906229436579) (lf 125906229436579)) (lf 97926090784102505085681668) (lf 1621353597059760200)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (lf 129205167038635) (lf 5436448781) (lf 1712305)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 3557187621) (lf 103367511432038939215052822) (lf 14093884496544902398014)) (node (node (lf 990879889489035404) (lf 12482895930) (lf 990879889489035404) (lf 990879889489035404)) (lf 1126004372998013082) (lf 53332690001951) (lf 3211569))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 1630279) (lf 128108474212521)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 1712335) (lf 2023603)) (node (node (lf 31337759301641) (lf 98967589650476) (lf 31337759301641) (lf 31337759301641)) (lf 93696104730989123407855654) (lf 48934106505241) (lf 3522821)) (node (node (lf 12819095703) (lf 786496) (lf 12819095703) (lf 12819095703)) (lf 8389042221) (lf 6778806307) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 15772442795)) (node (node (lf 83418980732527781374738436) (lf 10201071640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 5704933395) (lf 2023639)) (node (node (lf 119307817394313) (lf 102266661453876) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 6376087635) (lf 3227927)) (node (node (lf 88521223381137) (lf 15436636262) (lf 88521223381137) (lf 88521223381137)) (lf 69823216705567) (lf 13134568226422340206628) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 15436734566) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 131407143297191)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 128104447402121) (lf 1794253) (lf 69826438291503)) (node (node (lf 30238247673875) (lf 13087506460) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 121510599237781) (lf 8523833403)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 68725718556701) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 15301640288) (lf 99517145063557) (lf 99517145063557)) (lf 112713432342661) (lf 128108608659625)) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (lf 95119232770189) (lf 14027432133) (lf 974931)) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 9076798002144061571270) (lf 3187075)) (node (node (lf 6375612447) (lf 12483035194) (lf 6375612447) (lf 6375612447)) (lf 4362559533) (lf 122609909481630) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 98531217821735768159698950) (lf 15638012073)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1712209) (lf 1859795)) (node (node (lf 84628054144109948558278664) (lf 11543273516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107957927) (lf 53332287234073) (lf 3326217)) (node (node (lf 35736342749209) (lf 1032256) (lf 35736342749209) (lf 35736342749209)) (lf 11658900732827557789724) (lf 15369789603) (lf 3195197))) (node (node (node (lf 6198790635083801870468) (lf 3473779) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 11879702701) (lf 14698586323) (lf 16577650871)) (node (node (lf 7969822190145161576596) (lf 109963242962996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 16846135515) (lf 3408153)) (node (node (lf 2617548835) (lf 1597566) (lf 2617548835) (lf 2617548835)) (lf 96114251527134608856825886) (lf 130307497681093) (lf 3424585))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (lf 4362592313) (lf 1044961022799544484)) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 8560262138234951729288) (lf 15906726061)) (node (node (lf 99516339658901) (lf 125354526933016) (lf 99516339658901) (lf 99516339658901)) (lf 11879653521) (lf 1744981) (lf 16577667257)) (node (node (lf 10404368998033204142098) (lf 12080382004) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 14698569883) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 117661971955796) (lf 55528894275589) (lf 55528894275589)) (lf 46734412161093) (lf 9076870068535266164902)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123400) (lf 1925315) (lf 1958097)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 990909030104334484) (lf 1711436586065690716)) (node (node (lf 88521223348365) (lf 126456051843126) (lf 88521223348365) (lf 88521223348365)) (lf 94905178124557991190806554) (lf 121510666338460) (lf 3424553))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 15301853284) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 15638257833)) (node (node (lf 1204243) (lf 1597447) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 15906611405) (lf 811091)) (node (node (lf 7896026205551489900678) (lf 116559507521576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 99517749035156) (lf 9076798001593970114710) (lf 3293443)) (node (node (lf 10805829787) (lf 548928) (lf 10805829787) (lf 10805829787)) (lf 8389091357) (lf 12986944728738600517712) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 1646665) (lf 7449960491)) (node (node (lf 46731190542357) (lf 1106046) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 14027432137) (lf 8523800679)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 14564384921) (lf 3260687)) (node (node (lf 53330676293661) (lf 14228676692) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 1876069) (lf 3440961)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 14227767375) (lf 15235113123) (lf 15235113123)) (lf 4362477601) (lf 108203214782563847118798918)) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (lf 89464347790445215167578120) (lf 630851) (lf 15906480301)) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 48933972254741) (lf 15638143161)) (node (node (lf 102815008792731) (lf 12080627764) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 68725987057755) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130211) (lf 14228095060) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318609451) (lf 5436448837) (lf 1941681)) (node (node (lf 84023517546408279781031942) (lf 10469998620) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 103367511432038939215151174) (lf 69826438225983)) (node (node (lf 990879889489084564) (lf 12482797626) (lf 990879889489084564) (lf 990879889489084564)) (lf 855786745484361882) (lf 53332690034775) (lf 3195179))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 15638241449)) (node (node (lf 10134659219) (lf 1105999) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 647239) (lf 2056439)) (node (node (lf 13745439023113) (lf 126455112319016) (lf 13745439023113) (lf 13745439023113)) (lf 31339772698647) (lf 48934106603545) (lf 3457285)) (node (node (lf 10671579287) (lf 1695808) (lf 10671579287) (lf 10671579287)) (lf 4362444829) (lf 1859683) (lf 3424567))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 44535120437257) (lf 16040943843)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 1728595) (lf 7986798647)) (node (node (lf 88520954912905) (lf 11543740460) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925142) (lf 14564270233) (lf 3227925)) (node (node (lf 53330676293649) (lf 1597536) (lf 53330676293649) (lf 53330676293649)) (lf 34638576148527) (lf 59930430971941) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 786511) (lf 55528088969251) (lf 55528088969251)) (lf 581699) (lf 108203214782563297027211302)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 97318121824421) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 117110136283269) (lf 102265050841116) (lf 117110136283269) (lf 117110136283269)) (lf 3691405347) (lf 12544200349672429617172) (lf 8389615723)) (node (node (lf 120407194820755) (lf 13087719478) (lf 120407194820755) (lf 120407194820755)) (lf 12416639129) (lf 68725987057741) (lf 3506467))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 97926681079912863791333380) (lf 15638257893)) (node (node (lf 9731940489) (lf 12080021511) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 3557072917) (lf 103367511432038389123694614) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 13893058618) (lf 1302559) (lf 1302559)) (lf 1126002723126591642) (lf 69825498701855) (lf 3244337))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 56630687899719) (lf 1908937)) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 1695943) (lf 2056419)) (node (node (lf 31338296188949) (lf 100067101294636) (lf 31338296188949) (lf 31338296188949)) (lf 93696104730989123407855638) (lf 53332287332425) (lf 3547567)) (node (node (lf 14966579351) (lf 15301640256) (lf 14966579351) (lf 14966579351)) (lf 8389042205) (lf 6913024035) (lf 3211577))) (node (node (node (lf 110511187435657) (lf 3359091) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 9224444023324234498218)) (node (node (lf 83418980840616371454885892) (lf 10201096216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11215841098488869093392) (lf 6107619411) (lf 2023607)) (node (node (lf 119309428072601) (lf 12080119860) (lf 119309428072601) (lf 119309428072601)) (lf 1515577) (lf 104576584825608357357961242) (lf 3277079)) (node (node (lf 88521290514576) (lf 1015875) (lf 88521290514576) (lf 88521290514576)) (lf 69823216672815) (lf 13134550210374361710628) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 1015887) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 6789194545579406164104) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 47830433718291) (lf 109961632350236) (lf 47830433718291) (lf 47830433718291)) (lf 92484965266054652776169490) (lf 119311307415701) (lf 16846250171)) (node (node (lf 2214830101) (lf 116560447045686) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 105181121517887267174711324) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 15435874400) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 1908967)) (node (node (lf 14026940553) (lf 12482723847) (lf 14026940553) (lf 14026940553)) (lf 97318390243469) (lf 14832771277) (lf 974899)) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 8191327264458147414166) (lf 3195139)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 4362559517) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 127008023060679) (lf 1925227)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 53331750395977) (lf 1859763)) (node (node (lf 84628054252200188107210772) (lf 13087637548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091751) (lf 119311441764553) (lf 3178765)) (node (node (lf 53328528793625) (lf 13423370312) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 15772475619) (lf 3277119))) (node (node (node (lf 7379382255801213173892) (lf 3506547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 22542605918217) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 99516339626131) (lf 13892780056) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 14295916691) (lf 2023641)) (node (node (lf 7969822186296669536392) (lf 12080242740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 14832853147) (lf 3424537)) (node (node (lf 6644080675) (lf 13893173320) (lf 6644080675) (lf 6644080675)) (lf 105015911309487) (lf 128108474179749) (lf 3457353))))) (node (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 4362592305) (lf 1062977070777794724)) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (lf 57727649128457) (lf 8560262142083443769480) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 51132995625029) (lf 1908953)) (node (node (lf 10404369013426366930962) (lf 125356405981236) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 31339638497305) (lf 9224371956933029675162) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 14227865684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505183301) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1925339) (lf 1958065)) (node (node (lf 47832447049751) (lf 10469769244) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 990910679573102740) (lf 69827243663455)) (node (node (lf 121506840682637) (lf 12214829110) (lf 121506840682637) (lf 121506840682637)) (lf 105015911211163) (lf 121510666272924) (lf 3457321))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 15436054630) (lf 125906229436549) (lf 125906229436549)) (lf 125907840311429) (lf 128108608430249)) (node (node (lf 1543675923) (lf 1105987) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907596) (lf 14832738445) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167217803412) (lf 1777753) (lf 3326211)) (node (node (lf 10805829783) (lf 1597504) (lf 10805829783) (lf 10805829783)) (lf 4362510381) (lf 12986944728738600517664) (lf 3522869))) (node (node (node (lf 84122371432581) (lf 3162479) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 44535120453701) (lf 109412288176133265261609002)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 14027432081) (lf 8523800663)) (node (node (lf 101715631349911) (lf 11543511084) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 14564368585) (lf 3293455)) (node (node (lf 35736342700049) (lf 14362001475) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956087) (lf 59930162520101) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 14228774996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806208975238511067168) (lf 108203214782563847118798886)) (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (lf 89464347826474012186542088) (lf 745549) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 3557187619) (lf 12544200349672429731908) (lf 135255501242552)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 53332555767885) (lf 3178785))) (node (node (node (lf 78582687194285503361908741) (lf 3359067) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413499043) (lf 14228111444) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 57731273269289)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 6241787981) (lf 1908945)) (node (node (lf 100615582834835) (lf 10470015004) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 103367511432038939215151126) (lf 14093884496544902529118)) (node (node (lf 990879889489084556) (lf 13087752250) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126004372998078634) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 15638241481)) (node (node (lf 10403094675) (lf 1695879) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 778319) (lf 2023651)) (node (node (lf 31337759301653) (lf 11275305000) (lf 31337759301653) (lf 31337759301653)) (lf 30239992635415) (lf 53332287348809) (lf 3482023)) (node (node (lf 12819095707) (lf 14227767360) (lf 12819095707) (lf 12819095707)) (lf 8389140525) (lf 6913040483) (lf 3473719))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 99135754527527676485877828) (lf 16846282987)) (node (node (lf 46732801122309) (lf 100065759117336) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 5839167571) (lf 7986667575)) (node (node (lf 119307280490633) (lf 11543756844) (lf 119307280490633) (lf 119307280490633)) (lf 9076626847213796245654) (lf 977398781112287384) (lf 3277077)) (node (node (lf 87045020344130017658339344) (lf 15301640259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576148511) (lf 59930162274341) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 1695840) (lf 55528894275619) (lf 55528894275619)) (lf 680003) (lf 128108608413863)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 1695949) (lf 61030076833839)) (node (node (lf 7822122132367603810436) (lf 10469507100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 119311307530437) (lf 8523833451)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 68725987057693) (lf 3522851))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 14362312790) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 15638257893)) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 7315497029) (lf 1007735)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 11363446580124630417428) (lf 119311441649815) (lf 14093884494345342271550)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 9224227823600260169882) (lf 105785658228184424664121374) (lf 3309873))) (node (node (node (lf 22541666164741) (lf 3424615) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 98530627489893313900199942) (lf 1908905)) (node (node (lf 14161240211) (lf 786439) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 1827023) (lf 2056403)) (node (node (lf 31337759285257) (lf 102266124582956) (lf 31337759285257) (lf 31337759285257)) (lf 93696104703966975552176150) (lf 53332287332377) (lf 3178761)) (node (node (lf 14966841503) (lf 15435874368) (lf 14966841503) (lf 14966841503)) (lf 8388976669) (lf 15504023779) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3391859) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 11215908654132681342992) (lf 5839151123) (lf 16577781975)) (node (node (lf 6789122479188201341064) (lf 12080144436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 14967087323) (lf 3326231)) (node (node (lf 88521290481808) (lf 1597564) (lf 88521290481808) (lf 88521290481808)) (lf 69823216672799) (lf 13134568224772871192612) (lf 3375433)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 1695868) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 9076870068535266394278)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 1794255) (lf 16040943847)) (node (node (lf 30238650343447) (lf 10469629980) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 990910679573217476) (lf 16846119099)) (node (node (lf 6241394717) (lf 117659958689846) (lf 6241394717) (lf 6241394717)) (lf 833265998702641304) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 1015904) (lf 125905424130181) (lf 125905424130181)) (lf 117111478853765) (lf 15638257865)) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 14832738501) (lf 1007715)) (node (node (lf 118209782210711) (lf 109962437656616) (lf 118209782210711) (lf 118209782210711)) (lf 101167217918116) (lf 9076798002144061571222) (lf 3227907)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 8389140539) (lf 53332690051105) (lf 3391797))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 7896134315035445444742) (lf 7449976939)) (node (node (lf 46730922074131) (lf 1015815) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 53331750395921) (lf 1728691)) (node (node (lf 84628054252196339615170568) (lf 109962706092076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091735) (lf 14564384981) (lf 3162383)) (node (node (lf 53330676293663) (lf 1597519) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 15504007331) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3539315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727112241189) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 14698602707) (lf 2023609)) (node (node (lf 7969822190145161576584) (lf 13893009460) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 14967070931) (lf 3473689)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 105015911309471) (lf 130307497435301) (lf 3490121))))) (node (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 13422788680) (lf 15235063971) (lf 15235063971)) (lf 4362592289) (lf 1892455)) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (lf 89462576903014139050622984) (lf 8560262142083443753096) (lf 15906676941)) (node (node (lf 99516071190661) (lf 10201563160) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 51132995624981) (lf 1908921)) (node (node (lf 10404369013426501148690) (lf 126455917625396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953443865) (lf 1810525) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552483) (lf 125358553464916) (lf 95119098552483) (lf 95119098552483)) (lf 55531042054213) (lf 1908841)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 1053962173398220994) (lf 1941737)) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 1761367) (lf 69827243663423)) (node (node (lf 121506572181645) (lf 12214845494) (lf 121506572181645) (lf 121506572181645)) (lf 138001528610987) (lf 121510263619740) (lf 3506473))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15436071014) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182341) (lf 1908965)) (node (node (lf 1812111379) (lf 1597575) (lf 1812111379) (lf 1812111379)) (lf 1062944631225090188) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 1253401) (lf 11275075624) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 53332287348821) (lf 3350935)) (node (node (lf 12819112095) (lf 13422362688) (lf 12819112095) (lf 12819112095)) (lf 4362510365) (lf 12986944728738332016672) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 40136939708425) (lf 16040960235)) (node (node (lf 46730922074117) (lf 92369177608216) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 14027399313) (lf 8523800631)) (node (node (lf 119307817394327) (lf 125355869110316) (lf 119307817394327) (lf 119307817394327)) (lf 7010591510958326464662) (lf 119311307448473) (lf 3326223)) (node (node (lf 53328528744465) (lf 14362894422) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956079) (lf 55531981545509) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 14362001487) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 108203214755541699262988326)) (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (lf 89464347826477860678582280) (lf 876621) (lf 1067481769849749676)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 3557187603) (lf 12544200349672429731860) (lf 2056315)) (node (node (lf 120409073885339) (lf 12214337590) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 68725987057749) (lf 3359011))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 14362083414) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021381) (lf 57731139051561)) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 7315529805) (lf 1908913)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 103367511405016791359471638) (lf 14093884496544902529086)) (node (node (lf 990878240020267148) (lf 109963645616186) (lf 990878240020267148) (lf 990878240020267148)) (lf 1126004372998078618) (lf 69825498701911) (lf 3178801))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 8412526040113757855876) (lf 8412670172895966150788) (lf 15638241449)) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 909391) (lf 2023635)) (node (node (lf 31338296188951) (lf 11275321384) (lf 31338296188951) (lf 31338296188951)) (lf 93694038668630720082395158) (lf 53332287348761) (lf 3514795)) (node (node (lf 14966579355) (lf 14362001472) (lf 14966579355) (lf 14966579355)) (lf 8389140509) (lf 7181475939) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 99135164195684672269221896) (lf 16040943787)) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605737) (lf 6107603027) (lf 2023655)) (node (node (lf 101715631349897) (lf 100067638165556) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651826838) (lf 1794139) (lf 3211543)) (node (node (lf 88521357631641) (lf 15302418532) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 13134568226422340206660) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 15302516836) (lf 29140078370853) (lf 29140078370853)) (lf 811075) (lf 131407143526599)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 101716705222823) (lf 1679555) (lf 69826438324271)) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 121510599237829) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 12214460470) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622761) (lf 68725718556749) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 14362329174) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 128108608659657)) (node (node (lf 10805715081) (lf 12214255623) (lf 10805715081) (lf 10805715081)) (lf 3288703013) (lf 7315496973) (lf 974947)) (node (node (lf 100615985488019) (lf 11274813480) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740197) (lf 118211661586583) (lf 3162371)) (node (node (lf 4228128799) (lf 117660227125306) (lf 4228128799) (lf 4228128799)) (lf 4362559541) (lf 122610177917086) (lf 3326257))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 98531217785703672605851654) (lf 15638012073)) (node (node (lf 7748434236364146507923) (lf 1106016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 1958095) (lf 2056371)) (node (node (lf 31338296188937) (lf 11543248940) (lf 31338296188937) (lf 31338296188937)) (lf 93696104730989123407757334) (lf 48933972287513) (lf 3211529)) (node (node (lf 1318945) (lf 1015872) (lf 1318945) (lf 1318945)) (lf 11658630516849915559964) (lf 15772459235) (lf 3391803))) (node (node (node (lf 110512261243017) (lf 3424627) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526761) (lf 14430150867) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 13087703092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 14832853203) (lf 3375385)) (node (node (lf 1335331) (lf 1032259) (lf 1335331) (lf 1335331)) (lf 96111964126363120197550110) (lf 13134568226422339960868) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969221) (lf 1032271) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 8781695141208057757862)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 8560081976655523119240) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 47830836387863) (lf 13892812828) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 990910679573217428) (lf 138004414546106)) (node (node (lf 6241361941) (lf 12214599734) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 121510330736797) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 1032288) (lf 99517413499013) (lf 99517413499013)) (lf 125907571875973) (lf 15638257833)) (node (node (lf 14027071633) (lf 524295) (lf 14027071633) (lf 14027071633)) (lf 792728653582860428) (lf 15906480325) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 11274936360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217918100) (lf 9076770979996205891734) (lf 3252619)) (node (node (lf 6375858207) (lf 12483264570) (lf 6375858207) (lf 6375858207)) (lf 8389091381) (lf 53332689952801) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3228009) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 8486430125394151096454) (lf 7315742763)) (node (node (lf 46732801122323) (lf 1106044) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 53331750363153) (lf 1126035161941164210)) (node (node (lf 84628054252200188107210760) (lf 13892943916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107859607) (lf 119311441764505) (lf 3211535)) (node (node (lf 35736342732825) (lf 1695939) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 15772442787) (lf 3375425))) (node (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 26940786663433) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 14430134419) (lf 16577798361)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 16846151899) (lf 3490073)) (node (node (lf 6644129827) (lf 117661166649416) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 1062977070778040516) (lf 3539273))))))
set_option maxRecDepth 524288 in
private def p1717932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269a03fc8e3177e05ac05b8bc300fe07bc0b7892d078e262a0b5c0b7006205ac03d4bc39786262c5e2c3c914912f0e5df80b711c605bc1cb807b00660d120b7cbbf016e238c0b581ef02de24b41a283cb006625b4119807c901320242494bbf977e27625e0c3cf12592efe5df81c3149201bc14bc8e313f228841e483cf079a0ef44c5892d12da0a5c4e04bbf949202dc47183c9079e0ef44c5892d138207bc18f8079006200cc1a14bbd863e0d0a542c55501d2163c5424bbb8d121812542c1610f7b2a143de4bb9850e09441b84a9d871a2a725c1c5cd0c562d4c5c185f0976f194c3864bb589be11ca56cc36d06d60b9456c44798a7a11e42a14bb386821b742904bb1907617225d7c6d106792eb62b5865900ee120a5d5c58f0a1d2ea635f850e974f047408c873e974b08745d1c30906692e062138b808f7b1ef440b8ba1866a2b5e363850e8f4b2b5c3d24b9f84ca2ac2447c1210dda0d4a425c4530c1d1e06391888f10951dee440877a8ea71d4c3c04b9d870627623afc75f01212e6e085833e9733044419f4b978a4610842384b9581120b1a3a6c74d0f492e4e134836894cb1b5c3658019019629941b682e506d52e4621b864d0bfd2e3e36b86d30c021c1c19e47a391021e8a5c6c24106852dae31986008eff038c5b5474f84a21dfc147874f0f4d2986148840d14c21e8a5c5c13b06d92016402849297131e94438877c970f05845c2ca85102d2e0e42387a0970317342f74b7f8c8e290a5bec1350a7d2dee2b5870c96f316f40ad4b778aaa07a40ad4b758ac61c325b9c65314112dc62f986c30a212dbe2a984270a252dae0f08b6a96db155c5b5c05f02c12da6074851096cf09941b44b6581120b221f5c25707d60d425b1c6d5086a156c28e4b6190821dfa5afca610ef52d765a5823d0542180430184bf006a112a5adc13506d92d662ea86f508b618dc3104b418dde19045a04b578dd6096c1a84b55808a011c1aa4b538c56096c144482184b618b4146424f912e2082124c2490022093a5a8c31f06791f6e3b1886b0fb52d3e11e82a08ed302f405140f1801603c439b88830ed12d362ea843b0c6e180a5a5c23d088e180a5a4c69d0bb6186a5a3c2fb01452d160848520900301b421e84828e731ce440084929687221439d464588c2191422e4b4188b62bbc36c8620967f02a4053840c8b03073c2c085b6967b13b4296473588e202ac236402f853a0a7c1c7802f016601ea399c7350d6a1cca59dc6bb0d821cc259cc6cb0e1920664408818966f07140f94b358dce0fbc1a94b3382160d0a598cb2701462cbe0c583fd075d2c9e1568b26953310ec2ff465f8cbe17d214bc23315320d0c19e80fb003e0abc14b4b2d831a2afa595c5d90c012ca64018492964f0fec1d64b25877226fa591ca3d16430f344b2429787661b4c38d871d041a129c14b8089057d2c7e36a853c963b0abc1d94b1b864a062c1fe8ae68e8f1dd4249874710112c662d78730962f070c57ec3af0766071c57e4b1585ee028a589c26707f60d9a588c6d90a3d0e861d08180961f0f141db8954961b0a8c10182a49617099c0514b058ad22c12584ca830a212c1e1e48906960b04140bd4b038de61c32580c3c5079225aa57fc2ff046e0a9257ec2e3014508ae11582a095f717542ff4af9845a0d0a57bc6750d652bd61198af385fe0a92578c26905412bbe22d86f50a7d2bb6535860e95d729ac2f94ae98dde1bc42304ae786d61b2c1d7488f90e2223a572c43b0c052b8e132832706d92b8600f8adf8832106c2414a5f866a297c2f94add909621c440d436f8da20dba56dc2df15b3071c0514ad78e9a1f0256ac4d109a61212423c88b108d2b4e114833c95a30c8419e4acf890a120c25c844e8e931d2441d4acd89da1442565c45b09091e0e4428782959303fc55f4ac786462b1607b833e95870bfc4ab4ac194a61f823d5c8850f55278e4f1801e957f13ec06b4849910221224d6c9ad117a007a55ec895106d2aee533879e957317643014ab782b61f1e3e388970eed2ad604884930ebe22144014ab3894a1692558c36906da07440a04aaf8da20d02556c4210a412aae36c85150c0520fe420883e8bf71c142fd852095530e64553c5690e192a9627b853e95470c8c07f833e90ab220442a47d18ea61f42550c59103c6171244ac89711292a7e1c3840c953b0c741b54a9b89f61b7a54cc3230642007a54bc1cb01a204fa54ac89b0f9722043e54a938a5a2a4644d8a8f91022092546c4f90dbd2a2e27b855d0a711f163a987c4951313dc29c4a878f7a2a164458778950720743e1487390e61b223aac09100c61d744418754950304441a14a7f81060b2253ec7f30ecf02443a3876694f716542e24a798106030253bc20904e929d63238a7094e71a24120860094e31a243004a6f81b20cfa40ec74f10392226445888894db140436f4a6b908a214644b885094d31f7c533c8970f8d299600f827301960db2531c2070bc1298644087e28e7f002c048873b110a1d7a39ec00b0e7e1cf252fc7c114bb21c442547e78ea61f9a52dc88b102d296606c834294af002c249873d10fe20123dfc7490f7d29563e3835294a7222c3de4a51874a0b1231fc63f04d20a8a527c3970e1929364d789bb136a109c28644a38946007a2d8c1250b620f8c29686c706a5292e1ba837d11d5) (q (ReplayFast.packedGroup 6 0x2ca644a872e95d30fbc373831106fe2bfc53c835095bf007400d886494f3095c1298b4094ef132c53e845894cb0dec1be88e693f31bbc3788a3293eb18d42ea89f18c06180425f844a93df045c128880093d71b9c1a8493f927e24e439f49e7839603440a249e381060afa4efc9e91426235439f47dd881e1f7439f49dd855e29e400e49db865a2ffc00d49c5865a2fcc2cf818d00361c6c1d7499394a61f224bbc71d0b09256e29d853d0dea117a49dc32d0656128248cc30d061e1cf247ac71d0f2e0eba46cc18b07fa0eaa469c32d157d22c62bd871d1162232e19583b2918f1b7429148c586120d4a461c30906a122c638e84a10f2e0cb41d9461f8c3e1b343114797832a1282112c7370e7a1e5c4028679044922b616282bf0d061a2400e8013049922a64e582b10026272c15782b1003621e244bc01514c9222e04c8ade910b1bb459b401f91ae007a43fc8df10fd21f6452887c90f722e443d4879918221e243bc8b510ed21d646889e290e3234c43a486b91b621c2432c8a910d5218646c886490bf238c4304857915a217a420c8b110ad20be46488408c8b134c32244a7919a129a3eec8cb105d010602087dc8837014420d440f918a103a441c4d315d122060278a7688c3134c230445d89a6117222fc4d308bd20d6466883488b3132c22c44578996115a22ac4cb08a91166209845888af104c22b445588261152253c8c7094d007600e84a68027004c253401b8036129a00fc9eb003d21fe4fa801e90fb23d400f487b9326007a43cc9c5003d21de4bb801e90eb279c00f487193e2007a435c919003d21964f7801e90c327e400f485f9276007a42bc95b003d21064ed801e906b277c00f482f93ba007a3eec8c3003d1286250801e8837106c00f440f881e007a20ec41d003d125e24b801e8833106400f441f883e007a3a2c7dd0e891ede3ee87b68f0f1f743c347758fba1dd23acc7dd0eb1124e41a8492812320d4048400b906a002a3a0c86b0e8120464358810905b21fc42f479b90fe1e6a3b8c87f0ee11dae43f876a8fe321fc3f84829910a2ca239dc8850e751f6644287d88ea3220c3a847e991062192100c7e9040100b63f4802c8f531fa43d4479191021e423fcc8810ff11e3e445878e8f17222c3c547d791161f5a403c84110511ff642087fc8ebb21c43ae474390e21d0a3fdc87110ad1ee643887fa8ccb225c3324573912e15ca3b0c8970ec1070644b81c08d9321e4364479590f61b223c9c87d0d911e4643b86c88f1f21d4364466590c219922b9c82d0ae51e2e41785728927201c249431b8f720c6a100c79504011d963c982008ec31e3c100475d8f2208020e0c78b038102463b280908ea31d74048474b8ec20242016c75100591d0e3a5802c80171d0c00547418e82002a3a2c745001511962a6846496170e3c5854a65803629925a0c045174d2cc60098b5c962f0c9459845b18dda16c2401c4cf10051dfe2a9877e95bf027c58b4acf95be2b3a3aac0430ea92cde2a58b4295cf0c9457348018ac22d022b3c5671001191620d8644964f0c945934b13864a2c4a59ac0bf166d2bfe1888b348c97192c57f4263808e098a093c045024d0986023826089c313242704433882210ca34dc4cf0d3516d626685b48863104421840638086018a030c04300c11166024845888af012422b445580921152095c045025504a6022812897af135c5eb4a9d8de62a72574c41b15d1112e20c844a80fb012c03e4079809601e203dc04b00f513a626884e8828301340a04145809a051209fc04d027d050e026814294ef0b8453b4273809e09ca138c04f04e109d602782748b6f13542db444988321122226c4190899298e20f8a628bc3107c2f045b989aa16e2230c41b08c1117620d845c8d3f135c34f445f8836117a2c0c4d50b012a5e0268a96981717343064c098dea116c30d4b4389da04842964adb8ee60ec61d880908ec7002c5a1876e87ef1d8c1fb473b8e76002a3eac8970fa902f605e8ada90e7225c43942f986020be40514c07855e0eb253cc71b075901ce0398a789007124c34d8803110a219a602c53d0db21872601c6f9027a0daa5edc4c3098a0b124d9c9b301460c94026804f06cd26ce4d98bda98030c945ffc71b05620eb25fec42117752fee213878d97da1432232c5c308ca14aa0f6c09103da1d74441878c94ab08dc3024541912e295229dc53b0d9e15023edc6f508b615021fcc3f90ec71f6c04843b190d61d8a1d5c3b10dae0eaa5fcc6750e452fde26185a097eb0c245ab4bf38af215ec1d74bf1937227042d789b694f3139c53c4bef810606a2227c419089d1e965a987a506692fb636185090be52fae097853c97d313b42874be789ae134c3114b0b86d60da40988b0a97cb11445ef4be39792035a5f0c6910e5d15de2bb85750a712f7e210847c969f13b429745a7894a16822d1c5a70932168a037c06f169d2f7608b853c97b722f40514bd9822e16a429e4bd78baa175c34f4bd5844e0abc15f4bd386ca0a8a5e8c63d0c3916ae27985ab0a552f3e4468722979b1c443984bcb810607c40d8473791061cdc00547ed90fe1fb2412c2cf06a1205e4458421102e14323a4c5c50e9220925e4c1ab035215dc26285a0978f14fc2a084fd0b6d2f0e31d870c80ff01fc4ec4bbf948e1bac4d3416f872e0d120b5ca370dda) (ReplayFast.packedGroup 6 0x1b143618b0996120cd2686c4550fe2201262fc21d18bd342e5b0883f02b62f642e24a7d94fa1152684c7fb0f99341e01d844c9a0b0c741c5836c8237047c08d873e9a070c4c18a873a9a031bac3168d010d8a1b0c5ab8ce90a553406375825b06f6183c42d88590fa2201c5ab86c70a5533fe36c852099fb15543a4888499f71dec41d4c9987920f341e7897112aa244c64c823f045a26b464d8323067d33e618e838d067e30bc1168cc299ef1b942d7872c98af1b9412788950a56315c3964cf586fe334a679c31d071a057c0b0811701b20db466d8251041e0a1a678c67b18950b9e37786210c360b9c1384cef84822eea676c4270c5e17bc361850c99d717645394ce9900e1f3a673c53b0a722a5c2758bc901b22eaa0a4c4ed0a96163c3918887111a22441278819107e143c0a480e91315339612082450462338a631c6f118c5338e4868c0f10813386488810d10f530ce3798c3299bf04ec27f8aee959b152c5664cdd81f60d0a665c5550b1e332c3914cdb871a0c741a04cd98f72206a66bc37f070e263a66ac54b17d105262c784ed0dca16bc5d5852d02921712669c3ef062230d454a888e99a3163c391888d103221246684c3b871a0c74617833f007208b461d4cd1871a0c74617833f041e03642f886c31755333e2aa8baa999b0c8c36f4ccb911a20642894cc9925203ec4354cc78baa29ca0dac1b5037a1712662c5951241330e08680fb10e90c6618c84f10f1d330616c82d3051132fe1698802997b173c2f743eb86220faa1f6c311023a0fb265dc6c30c1d32e640285d10e7918f631e86f70bba09b430e4c99867a0d1419183211931218e1de83bf12e50bd604887b505e919fe33f849310c532de34b872e996b076c08e815e9967249407d810d003d07fe43981ff074532c6191887a995f1054208850c993b174464e4cad98b2321455a4cab86a229e41a94c5d98ba057a654c5d9083d329e042803e994b0a440fc828e98bb317414743ed87da0d4a651ca1d003a004c00d887e994316a43984c9f87ea0fcc3af4c9d842617c264dc0fb193304344d641e580b207940b04c9781f6043443e4c9585a61cba63ccc7906222642649c5890b893246022804302bd323e27085c8991b12b425585128fdb203c2f887ed0865322e270883f0b8d322620e841f0dbd132626484cd0b8d321e25a85128967143c2598510833b06742874c85882a10442884c8385e2079420641d983b206f40ad4c818b5e04aa2b9c4ef0b1216b42b94c7f89da13c43b1812a98fb1d443af87eb0e7613c42878511096610ca0dcc1b703721cc263dc4cf099a1cb263cc415082e21ca1f8c7190b660fc2063c0c7129931de348861c98eb1e4444d4c73821a31c611f8344818f031c4d289bf18de262463689d698df0edc4eb4c6d863a0e341dc83bb185e0cfc4b5892b047e08b46344c6b867e080c01c8c6981f621fa633c3db153931863208c6098cb19043864c638c9a31862b0870c8f371e6c131463789de162428743f187e21cc221bc4370c6e17fa62fc5f3109e21343e2881d066a1b1c5b44c5d84a2045c1b84a659396299256fc01315bd316e37989a698b30114021815c987b30f429f4c5788a21a4430d4c558b6604aa629c3e707d21d2a627c5cd0c5617c239cc4e10e72202a3bfc0e30b22313c3bf4c518ac227444e3859116de109c40d8a5d0be5313e3bc8a5b16dd31263d487531891313638c83df16312d0e4be8b42989708642f84c49863a0a44147820f04a20d041b680d9022e0572623c36906da07440658140988b03ec4174c4383d2077c4924c4193320074009801b10f530fe1278776987b04f42db8538987703ec43c4c398aaa038c2c8850e986f0b941394c358e322c625b5c5d516d530ce1c6870c98631b4c36a862106be14fa617c38d063a0cf2616c0df01da295a615c72d18532a442954c27884e17ca612c745184716242c688089843137c26d8c1696331b9458c40c7818e275a60fc74b0fe2115a60ec6eb04b618ac60c4b79824213b42aa87bb0f86093c5b0881d16f1306e12d8c198b9a183a5bcc88516f2143a5b8c62f084e2dc24c9c99306690aa604883b10f5a1e1415481830745305e2d685b31569304e02c81e702c12d760098b5c97ff13c42874b43803a006c009887694cb007400d801310f127e622d86411685031e06383b7137d031e4df8989018e034e1dc896a818f28ac06383bb1255031e60980c70e12034c07d887f07bb0c84116833c81a706ac19f80d3064221fa063c2b5120e29940638a4907ba0c445ab8a45111e28d450d89f311ba1b9c57f8351022e09444008a07147a0c441ee86e706a2094457f81170e322d5c44789f903d218ec5ff840d0fbe225439787310d2216a46024bff8aae017c18883dd0dce0d4412b8aff023a2d5c44782f105022ba453b80e717fd30363dc877c818f292451e87cb11361b9c1ee87190e6216a43978a670fbe1f3c5b087c90fae06641888907143623741a381e90aaa16bc2d985ad081a28d417882ed0de202441d887ad0f0a031c1d18663055207dc606887e982b1b6430d4c13810a04340d84c11803e303e19180fb067d303607d84ff03562a5c29e40c78306031c08c815a97ff0584214877d174f1ee42384b5d803600744204b438c362cde36c853893df223c1a8835313de26da52cc20f14b1))) (q (q (ReplayFast.packedGroup 6 0x1bc46ca8469135e158461c8da90a7130e652d89b51ae626344e086e7137e1c446ca8c391b5316a4398889f107e26e4673c1e91b4d30e66b389b709fe13ac4da89bf1ae61bc46ca814708d226bc2b0853b027e07144dc85551872339c4894da78aaa163c2e24d679ace27026d1cd030ebd359e6b9898d1b2a0dfc6a6c9bf0e2235cc4c68d9502421bb429389b917e22c64450889f0fa2201c6a644699b2a35cc4c6837f137e017c23489b7024215446d189c10e2226e4311c1e91632057c3a988a088d335cc4c68d230de211a469a8d951ae6263413b8147137e22f4311855d0e1a26e41ce81e913821c4464d84511ace04441e789129acf1b9c2ac84f700be118c1bf85210a3e10842c38abd0b52256c08b815f0eee1df453387b906ae0a042384abd8e622af42e24c9b89ee15743788a8b154a35940e9851f149b15d42db462388d20bbc4aa82f105da34d46ca8d73131a26fc4da85570c4626f44dc81e91a420f3c4898d67149a29cc67582410db6326c1a14d6780be0dfc3e487790f422d5c0b08d671041188e6ca89b50aae149c02f8d73131a0dfc45d86070c4626ec3178427137207a452687790fee057c238811d14ed29364df89b50b1e26ec3178d950aae118c45d89ab1362296c4238b6f149a33b407380dd09de2fb433c8a798cee084c52b4623937e17545398d2088d3365402f8d73131a0dfc4df89ab1362188c4dc855903d2369c4da858f1b462a7c3ef87e10fc61f945338a5b0ef620fc0af81610b92039c23484df0a1a29e436386b906a1369e6ca8d73131a0dfc69a84630c4618b44de862f137636a46918da69b5317543778d951ae626344df88bd136e117437681210c42186c4e082510d221c441f28d8f8e5e2a541ab46239ae626346918622959b1bac0908453169d188e6ca805f08c634d46b9898d06fe26fc45e8acd136e117437681210aa2363c128825b137a1bbc31186210d221b6c4e087110e5e22843a987a902ba0a4452c8d20959b365402f8d73131a0dfc4df89ab13621bc46d389b50aae26e40f4858f153e1f843f187e514b61dec3d187f9107e2b340af828f0b92137c53c4da79b2a017c2318d73131a0dfc4df88bd09ee15744e089b90dce15640f48a9f0fbe1f8c44a877b179a34940af4d6781b20c1c6b34d8f851e2aec1ab4acd9b2a039c214815d08e214446c78acd022e1144275853f136d369606e80e70e7534d669a86271b2a35cc4c6837f117626ac4d886eb04b6194c32389af1376017c6d18da50fce1f443d48c8306a20d5c146828f06260c5408e821f05da1cfa6d2c6270ca626bc32389bb1b4617346ca805f0c0e22f422f8d73131a096c375837f137e22ec4d589b1109e216c450860d0c1e114c4db89c1179a1a6434985a9151626d42138b810be619e410f82131b4a0a3c1788c17137136961bf879f0f46299c3f1835719062d026d1cd731a4626326d0c3e307c20dfc3e887a9051a0a3c10f821305e22d043af8d0306a93516320845b16b217546a28b6a9b3f1bc46bd4d9d8c9e1c326cac8ef137e36541cc8d211351366e52d850c9b33191c3864d978dde2f0a6cac9bf193226a26c9c6ef0c6a1c326c8c7fb1035363e2a289bf0a26163c4dc4d8d884e317a6c5c0d902fd36261f383e91569361e32c8d858aca1c326c0c00f1b02360c4638ab09b0700c401c82a09b0300d401e82a094f7078453d4d7f8c86188a6bec2e907fd336666c84749a87350c41c4d7b8ac219643864127818a049a232c83f08ca14326bcc6f3178535de1b682e507fd35d60858241176535ce4df8d6b13512dee1cc8b7a9ae30c741c6833e9a7f017c18486eb04b6208469f821b04222d026b7cbcd152214c255cc647157135b621085ee9ad734841c68c989ad30c9c37b826d06e119be17f802f0d660b0413382690cde1a7a017c2ff005e0b226b3c20f068534b66968530956f2adc4624d658a7e14e40e980cb027d358e44a8be09a931f3c3e58807113635226b0c53b0a7e2f1c36e81d518052a4e1b4836d07b6045c54987329abf11842b0845e9abb0ffc1b54d5b8a6a18826a9c7151aa53566276852a9aaf21443fa4d5589ee14726a9c71715690f663af87d907b135460848521006a05ea6a7c1211a9b153c44786c70a59352e36185f48c1721443054c4f843a313a6a4c52d0d7e2c62616c5890b1a30b26a3c6211a8b080c173427b8c52173413d4d4394b6143a54fc1e9153d09ee4118827108e1ee43fd85f308e209ec3074d418c16216442a8807113614ac35f8cf69a7f0d543e3815c9a7b164469dc4ed0a1e14ac69cca5b104534de40e87ce95bb2b742864c5f81d2317a0efc1df0a1e2e140ad4d358c7626f2699c44700721812698c1e102b534be44a8b189a03114c6804a6996ae29a42064d2d900e2162695c62f00be34a61488b8902bd20f63dc883c9a470f944e04bb386822ecc19183211a45349e2ea86209a4b045c2d4895a9a47111c20c4d2187920ef44b84c99877a3262527c659149d31b663683b71311347e4d483c310c60f0448a8c3b12ad347611d860295171bc45454d1b872e343a68cc4e3098d17de213862f16de2b742fb4b4785c22d1a584c025004e2c2268bcd1510fe301e1958c069a2b0cb40c683ae9a27223c6748884968f0824159430386062d1a688c30907ca0d4a687c23316a1317e1c2821d18be) (ReplayFast.packedGroup 6 0x376e6ed897e9bff261c1c189d49bfb09a430e8d7d86d20db40e88d7c9bf737ac0a68df793060e0c4e84df5930a0e0c4e94deb920e23c40a683c911d536fe37183e70d321cba525c8ed149636fa6a1c1e30b22350a6f3cb51193131a63728c689ba708a411c885e9b87248451281e11ba52b4e1908ad29b73043463a4c698b5e31a26bdc86101f6249a69cc3db157931d611c816e89031c64626831118e905361b98d9f090205344ec89d70dca27442d788f11b8631a44e68d87175e08a411c8dea98d313b46bd8153029e34e45d5414d829a29244848de7185e08cc1e6896c829b36e44838db90cb20df40a68c33134905366dc8a3d090215142b28a2b06fa269418e81e90b5e1b941b9814d0b2224ac617833f045208e46344db9890236e4480837d133e30bc1198b229b731b942d78df71bf637d46dc4dfb83d235ea6fbc3731bee0df46fd8c2f13362ebc6c34dfb846637ec1e689609bf708cc32c8565186637e61e689529bef23f46c386d1067a37d611983cd11d136e62d787110dca163c2a38c2f11da0f942048abc9af7153c2c7814c89030dcc6cf88ff139e35ec6cf8a35063a120419e4d7b86e60df46dc8d7b1339120611986f31af6273c1e68962829b171441b8839049e296c59e814d19a9113e3598481097e113a69ccd39167937ce6bd8dcc9be3262c1bc89a69bdf316c1bc898a9bdb1c4458c889911121c8a6f5caa310f137a628f851d01fe10626decdbd13ad379e4ec837d134d379643c837d10f50ace17182b29bc721e44ab8de186460f5419f80fb1229377e025804f0545377641b824f1679376e1c189cc9bb31b9c64f875f0b661cc26a1cd430b89375e2c381d70b89375637285af049e225459e834916312e765ce898a9ba71b945128a2b124216bc2ca8abc998b03ec6624dd18b222af26e7c38313ad37364e783831301372e4be8383139537266e48dbf131d37261c18dba9b8f21dc1c188789b8b03646654dc3939e153c4e84dc19b82370c512854f1445370e2aa854b145d370647e89010a8e23fa6dfc97306f223c26d7c49509a2134c6d7847c9b7b0df44d24dbb949625ba6dcc6f30de226741be88fe839707a41c38d668283072c0a0405781ca015c0b04db7802209ca6dacdb5126e0e0c4734db587020e144784db39b6224dc1ba89329b630e041bb898e9b5f00d42274dab864e106a6c6c5570c5e36326b9c29d01720a8230bc2690c86185c5f38d7295e32bc46d58dad12e60f3c4c44dad87a60f1c4eb4dab921e365648a8d7f879224aa5c5c329171535ce35282a29a8309a43218d7f0c3a14d436d836c98571a9414e4be7809609a43218be71afe188436986db0bba0db41b48c8903a20ba403380a295e3190c386826917ce0c741b68369009a07446158af10a6a35fc31082e90da617740518c890606019c31f4af184d20c741b6804d0c861c345588b7b02d211745788621047208a43698c88985709a418e836d01960cfa56fc31f075d247e48f8ade86df1bbc321870c86cf0dbc1b3476988a61b942a685af1a821af43618c2a8387070c3b44d6780be15640b042e58e3a328a106c2e305ca0832568c23115a135365d487229a6b087418780db06690b3614482cd055532e62e78cb88abf04d437c855f154910c625a87370fd610c2578c38f15e1348e0bf81c502f5331e3198cc699071a742ed861c98c30bfc5b24c398156029c2e34bf1997614aa362cb5704b61b143064b878d82223a56bca6714b62b5c1a949ef868200c403d49bd8aba1c324dbc2eb054524d627b855d0a3d11a64df8469126a26a44d8cc99072e34824d7c693156926ae32a870c9227095c129873e917b1bbc630446988d226a245dc6eb0242154422985330a5e1b1c36183551a12183a299c6eb1056209c3e887fb06aa1b1430744699ae62634691846888ef0c8419189ac88d311a44d78d951ae626341bf89bf117626ac4d88c3908a211dc4da89c10e221b9c4dc8d4d03d215542c789b7157a0f3422d85b3137a22f4641840d05da1d7c3b38813122614cc3e487cf111220fc39185c9095e1382489c55506fe1b1c1898d031b4a01545c38cce917b35cc4c6825b137e1c443738abd0b5a26ac4d887df0fc21f945338851112a222441f85330e5e1c8c2e486c50d2612bc307862b0cfd14ce6ca8d73131a0dfc299447788ee2702299cb5713de26f223bc53317e214cc6b9898d0dce26fc3888dab04ee36540a388bd1872220c23489af0aca34d4386839d06fe22ec4d589b108b613dc4de853d04b6045c1ab87c914ce1f2c44487df113626e4641872f0b6616b454f86910d261a6455a82eb079e164c4898723022219d429084770d6514ce6b9898d0dce26fc3888c3908a211a44d78d9506fe1cc4450889f0fa2201c29989b708b6359c4de45338242223c36385329b5716a46b98d95187211a44d7898d06fe359c4de845b136e35344e04da98fce20aa6b3c9c11ae6263412d86eb04ee36540a388bd1872220c23489af0aca34d4386839d08a20dfc4df87110e62228444e87d10ff62d5c362860f0c5626ec21d83cd19de255261cc469135e34d46ca81471ae6359c4db8561138236a464d8c389b5335cc4c686e7137e1c443788d9506fe1f2444c872f179a1a442d485390a761b6408b861b06ae096c4de4c39936a35cc4c689c10dce26fc3888d67136e)) (q (ReplayFast.packedGroup 6 0x2afa0c9ce1b052e2e746e781411c1237dc2ac81531b9a31a46ed88591b8e13ec4528a4b0de619541b985170a4611040c985f90c01161648a8383121d064e27d83290da6175c00d8585157e0dac0c987971aed161606881370b7216122fccc691bb6110427d83290de61a042fc801b0dbe1c74337451786520dcc32a86f31b9e37dc6348ddb0e1a161c28b86030c0a2eec36985d70cea1aac3438ded053a006c1ed8b470af60ed433748599c360a5c5ce8dcf028238246fb855902a637346348ddb1496195442c8b4b1c2d216670d829706e619540a98141114a11745ce8dcf1c1237dc2ac8dcd18d2376c007866b1bfe16bc37286f31bea05443e9c587029e00ba335c6f304d22f9c150402f8e2216bc37284530c5217342988823104e2a3c44487fb11361c8c3078b19080619d433d8251005e255a0a7c7110de60dcc08b814f157a0f6c201836b064a347a0a8cdcd114a0dcc6c0825104d237fc22986290b9a183c42c87fd100e14ac29884eb02a22e5a14bc1530caa05041b98c3311b615b47088373052e2a8c43f4297863a0a5c19f45358a6a19ac38f8a9b191119ae24d84a3089a13ec29145358db21784291849b08990e261348d7d0c3d0a5e07f811110f20f3c43241538de6386c32a814106e626f40a989fd145a28ac4e68a2511a2376c38881e90ab20c7446d838910ea13fc09d836d06d609a41ed845f1452377c37185a90b022af466280d682a71bcc70d865502820dcc0a98a49147a281c6e789d711be156446d831d03d20e2443f84ff02760db41b5826907b6117c5228ddf0dc616a42c080d701b203ec4958591157a1afc6a141538de6386c32a814106e6054c5ce89d9063a236c1c488e310be04ec1b6826908be377c2c0829682a70dcc32a86f31c36054c1ed8b670a6a292c452867d06d619ac09d8dc68cfb0c94337c86308d119ae1ed837306d2300c13380a31c0e380420189728a6b0dcc379815307b62d9c54e813b0de60c7470783891c5621e21c4c239185d054e38886f31c3619540a0837302a623247048a01138e0c742aa858f03d2236c714882f02760db4134845f140a377c37185a91579054e0a989d106e6050470d8df71646195446d831d0de62bd417f82331a1e19ac14e801f00f6099c09d80931ab9054e70d85570e2219540a083730b1e054c44c889f14b6222441f87230cea0e24452853512e603a42898b6f1c02108452a89d28a6b218c23483250b1e1bcc32a8373070607a467383cd0b9216a44a884d905fe19bc3598235044e371c27f813b1bbe0db429e86191abd0e262c7831d067a0cfc11d823301b22dbc4e983cd12cd054e70d85570e221bcc32a814106e614d43488d4102a6003c00a8019065213fc09d845f0a8616a42c0873101ae1ae437180d913aa37fc6a18cc882a70dcc32a85350d2235042678e1b0e221bcc4de814113de1b8c34c86930e62054c19382651b92236c00b837314960c0c14e82271c0225441e6897282a716b42c785570e2219541b983891b8e19f41c181e912ea22cc61081530b9208f441c88890e460f3433a89510c0a00d4325467d8aae0dcc4e188bf12e60f445618957184208d40a982a5006a2eea1c4c34704ee0dcc1978e2f13860e2443c87d3047219ac4148cdb1586108c33e8dc49c5f1bcc18e8e0f1c5238ae2518c8909421c7c68d83cd108127be70d865502820dcc4ea8dff1c56236e18e89ee8a6b386c38886f30caa05041b987330e5e16a437185351a8227546ff88db063a117c6ef8e2b13df08a41328d7313dd38ae4358e298472379a6efc4ff0276150a335c2391c5514d637186f30caa0dcc3528ddf0a6a37fc18e8e2904ce099434f866d0cd61b7c27f886b1bd638ae66d8031054938a618e829d05460db40198229027621aa29ac6e31c561bcc32a837304d218fc14e80331c5214d45c58877044e38b61e689508a6b09a4379831d18660db409d853517cd38a63798973063a08a47144e2b8de619541b9832f070637fc1348d411a3e1a947008325053a08d41138e2986da04ec43c4d418de635043864e2789be07ac2e44e2597ae17fa70dc9071c3623ac1e488f09c47137c2e34e1d831a06ba425c6290b9a212a70dc90711e20dcc70d4e118472044c66d42fb854a0a8417d86ab165609d252bc5cd0c521b9c1f2854d0b5e2c64229889f113a201c3fd85310696183a212c4250856295a6e5c5af16321afc29549ef93de0a826e4c36d03a20da2452ce111149292e6e588fa82ab372452541539b9e38246fa8df71bfe376c213858f0c52054c2e488391076296c3fc8b6f02aa11d20a9c42702ae054c70e4e218e221cb270fc927021a35ea70eccd916dd386e64c83cd1a3623a26f5c229047210725a5cb4b088e37ac2eb8e198b3e16740094e179c2e25cc1e7890e9c2f0e0c70ac3d31229384e290851f097a1132708c015001a005c6e34e0f809a013c1b64e0d8c521734213881910922dbc705c5f301b2083c1a04e09938e0e0c4bc4b9f864e2e7a703c2fd00ce08d41524b67864e2d9a6f5cb4b021e1b64291414d81960daa0a0c14d1bd60e0c0a089d8829b05040a6898a9c0b1084701ca5b16d105066f5814d028237226fdc54f18d105060a68deb1bf60dcc3798d870282376a700c3831be70f444ab41418282373e6e7898882831554379837318d237ca068c0d10281) (ReplayFast.packedGroup 6 0x218c51f414598b61bc451b80230862253c084890902420fe44c582490176290c01086ef148e287c47089f70dc21b3c2908421087a00d450484530c52154445d825104be09740a28701053e27642998845109a299c12787fd118a14bc39a83e30cfb13d439f45338dde291c05d8a430c5210c44a783f9131617342f9822105fe25b20a2c6ef148e316c3788a370176290c31488bb04a210c44a782490caa0a82084c00f0de21bcc367810900d60e6c6a88d23028910c605d8a4307f2262c3778a470b9a008c3788a3718b61b84367825b0c560ddc10e8859086224240848521084210f42f98a09108a114c42883888863316c3778a470de228dc1fc898b06ee216412d80bb14860c2401186e10d9e0484337835514121f2421e8a530a4203645d243f98492008c3788a370dde291c62d86cf0da2044c1a088db06e61c0c1cc894f0a42242421e83f884931b3c011803d00721bec29040bb80461bc451b86ef148e316c3678447017608f41228039129e262c290837710b102ee01184470de228dc3778a4718b61b3c36684310c06282432786ff129e14840898109131624241bb866e80471bc451b86ef148e316c37086cf0d9a19f4468894f04b6008c1248a430176262c184837710b210c450484530cde18b448481050a42147c51f84bd0b3a15343358533022e1a043008701160a05e405b807c88631b343268ae487f319bc5044249804623444a7867d0de228dc3778a47143e238462d86e10d9e1b4412489090ad20414290842114920fe44c5839906810fe631585cd04b60c241bb821d0be621144278a6710a21ea41aa88c30c1a0a24146812505b610141df80a907f109263778a4711a2253c31585cd18b6096c3788a370dc21b3c090837f10b202ec4c58309043a0d543e48a53108e2e942f980f181b22ab205dc0230cfa1b4454040238dde291c62d88d1129e096c33e85030de228dc47186e10d961b3c36880bb0492290c2e6862b00462424090837f0cde2164078822d1bd2217c2ce859f149219ac4ec83bd08d206340fbc2b1076503c64a7837f1486083c47089f71316093418481f706aa1f245298847174a34d42f985f101ca10c2011c6ef148e23444a78249148618ac2e680bb041e316c12d867d0332140c37086cf028e15a40828521084217cc422884f14ce1f143d480f113160ddc011828c81e308b41cc8c0f10bd008e521894f11c227dc4c5824d06122e940fb8355018a008c07842498176090447a40bb91a2253c47188830de228dc3778a4718b609244f7890906fe19bc42c8a090c9a10ec23e8483017601e24f7c96d149227bc1e8898a93df19f408289bd8da227ba124c96d041e234433e86d11486092408889bd121227be1cc833e937b23444a786ef148e316c1bf8a490cf62e0c17789d891eb19444c548db8da20e5c1a048d18cfa29244ec83c90bfa262a33ec67d125901fe03f81f2919301dc0bf8485166a05ea431cdf110c522961ba89d890c704842a78d308a670d5429987cd0a5e1fec65d48598aca15a4504866f12111f4e4a7837b13b11e5e5af815a8cfb1e5c4c5867d10be1bf4551479787a6292233ec6fd0da20cf4116896d07aa2922337c25b0c5a22ea335ca21003a006c42f4651978a276231fc7e3081917f61cb8c0f15a636e442f45f98b9a18a42f8457d83aa15f42db45858b5e344a159c195065a006400784a511ea0acc1d9453584d21bdc22e44998b5e16b4686406f8ca201ba22ec6391a4d0a5e7078ab08527014422e4193884219d4665407b9ae601ec1504191864a099c1fd836882af147428f803b0196107a0aac24310ed054e66c850c82a31b7429c40b3893215d449a8d070a3900be1b98e1b005e05546de8ad302a237941918c0f067a02cc11983cf07aa255a0a8c373047236e405983c3067a0c7c234414f8de226f2059c91106fa2452017ce1b0caa05041b986f302a60a5c4528df71b9a2e746e78e0908ba15643728c690b5e376c38685170166146c0a88dc70072043c01882a50d5618146fa85850b2a053c335802f1bfd05466348ddb0e2216bc1b9832901fa032c1b583db1632227c41f8a7b0b0902ce1b986f302a60a5c45285171c362e746e781411c1237dc2ac8dcd18d2376c2d786e508ba19540c880b31bfe114c0c9825104ce0a4c0a88dc7065213ec0ab8531022e053c55f836b0b2a07341ff818d0b09055e229855918d2376c38885af0dca208c413824f151e22243dc87fb106e226c67b8691071237d40ab85230b0e170c26c8bf90d65055e2ac84210bfa1acc26c85c702ae11ba1c4c629183105460c982510282386c14b8e0902a637341b988a508ba2e746e78df70ab231a46ed86f3032202cc6ff84530b5e1b9432a823d1bea054431485cd0b0e183c0a78d2c8327050470d82971c12054c6e68373114a11745ce8dcf1bee15643798191016637fc22987110cfa16bc372836d06d2045c1ed853115222c62059c6f30caa2bc4134861f0c421a9436d863f0c2e0e24019807b016602dc0c681a883230dcc3798153052e229428b814108ba386c32a8193032237fa28bc019173d064e1348c2b0c3d064614b8e1b10b2371c5ce8dcf028238246fb855902a637346348ddb0b5e1b944528a4b0de6195430381931bea18a43b486910fa613ec1948523089a12fc25c84990d6614d418181370322)))) (q (q (q (ReplayFast.packedGroup 6 0x51c38786cb0daa158420183cf079a0f24488895312de2e7c06c810d01f6342c43d8891055e08b4391867517292e7e1f283df131a1c6c38e8c410112158436a86d7177a08fc116887b031a387406b8139035212f425d81f5016e2e5e329848696c7161c2c78b6313352e461f283df131a269438d871d1882153c2ac8555170226544cd8b630b3e2e2e1e7891097130ec43b9812a970328dc1f2899c96fb290c1f289a0876b0c9437c84f7154a2a2c44b804d0b021c745468575076a082c0ab4b7381060b125aec59503c616bc2a68abc9697322425184a10e3d2d1e081833e9663194c6c2421b8436084439e4b098d0e1a046514b05840621fa57ac66f14692bc66078ad31b7221fa42ac5cd0dce096c315860f10b621543e8889b15cb2cec5ab4ad98a3e38647094acd82be1f1c1ab482184b61bac02f8da110412b1627b8a891aca074c709800f027d2ade3738d109043096c375805f0fa21ea45ab835710420a3c189821f05e20bb45a04a59903e213c2888a590be52ac6345868319452ab60c781ae95370ac4341869d0ce525de0c78976914b33fc2ff449986f63402209c4130931105620a88a49067190c41942b3802a0aca380c6f70e012a4e26984d70c3d29de40584e094d3321463e4a5586fe34fa525c6e5152528163798cf293df0dfc65541bf8dd206fa240c6e509011096208842493bb133461049bd8dca372a4c9c5471ba90de61bc8ab69227011c489493f8dda353a362c6eb0d89046e022811a91a30dec53447dd80821f7245dc4cd182d1266266849882af1b640ab48ab879a3782452c04518fd225e37c8c3c91171be46184883915624fa431c32b13b921667078ad880df01bc598407f816e01fa426c3851a6920ce1c88d408a2f005c28b47d38d1631823aac37717491cfe00788968cdf0dfc33742b38e3a0aca39ac62917011c0e6d78ad48e030e4457846ff828e00ba33ec6f916f919ae6b58d1e8c8b0c8c66e45738e2e15ca21bc5d5086d17f63438b908b6b0ef4636454b809229da299c093111513d637c8b8a88ef1be46ef44618222330a22fc103192d0fe64af8b5c85cb1c6c17243e3863e11da1f0c0510c890796028888283b30144230415d80a2117a05dca21002619aa053c20904e5008e4ec815d014e02ec62d86ef148e1bc451b837d0242008c51683f904b61b8406c81d913161b4437e833e83bf057c5c4828682bb1b8462d8023145a02ec3788a3702420fe41be86ef148e029c12d81d91316152c50f88e113ee1b340ef835506ae0f841f1815d0efa1d340f2828d050e189c31582ef148629cc4b641e580b213d20aec37d02ba079427ac0551b45077e62d86f1146e02ec1be8023145a04843e78b6116ee28fa0ecc30901d2264c1aa40a798b602ec1be83f9004628b43788a370a96048427686ef148e287c370894f03be262c18480e9066a1eec3e18a67049e2d841aa8885159a056c0ae81d904be029c584875483bf316c05d837d004628b43788a370a96048427685fd125a038c0ef8a4888631f443c943f98dfa0fe20efc59903bd0fe6328898b041e2eba05dc8f501762dcc3778a4707f2083c05d86fb12120e640118a2d0de228dc37081bf16fd0fe605d8b7f0dde291c62d86d10de228dc0118a2d12120e6405d834101b219544a7825b0c4e1b845b981458b9a13b42298549084e183c6c88510817724241cc86d1067a051448486fb0176008c47188830dde291c62d83f909ea253c29980f70072290c315825b0b9a083c5678053051a1e84423885f045a10c2299c9bd121114be368833e89eb08e403b8ace88632924678896c87f324241cc86d107f1051648483990df61bc451b8023145a1bbc52386e10da228240a2820f037e290c1fcc231048a2b1442f434b822e075c0bc41bf8a92114c27685cd0c52109c2f98845109a093c3fe881d0a5e11c4288811700a603640bd41458de228dc0118a2d141215243778a4708a60e642768c5b0dc21b441a080d9020e05145218629084e144440a881b10a21ee41c4847104a2096c02982a1129d051636689f081771bec4848c5b0fa60dcc01188e311061b440a2898b0176282432c8077037e2b3c17dc10704720d020dfc0770cb21bbc379823b05f502ee0a2898b004628b436681bf017610842138d1d148502ee0df86f1146e008c516854908c60dcc27686ef148e316c37086d10d9a0d2c1a080d9020e144440a80bb13e2290a1a5c20f0476290c2e686290176092642285f2837f1bc451b8023145a15241b984ed0dde291c62d86e10da2189c3278a430b9a109c05d8815108a382c2884145914a316a05dc453049e2144297834b0711008e01183f90862253c05d8def121204262b48108817710c44a783f91316092405d8a43004600843788a370dde291c50f88e113ee316c37081450a8a1bfc38185650ad228244848a3f08a618a445d812104a2097c12e82a100a613d40df877702ba32d406d873e837f299c12788c50a6214bc0df867c89eb137c0f3847309e730340af41458862253c05d8a4307f2262c011802111c6220c3788a370dde291c62d86f30dc204244848121028a0364087803b006224b42998a67049e23142798a090cb2120a279c121143e23844fb84530c52154445d825f04ba14c429781bf09e613d439d88330ebe16d426f805b10c6303423945338eee) (ReplayFast.packedGroup 6 0x20d424e897d14220e3429c853b09fe04fa04bc09709a2135c1bb87070f01127604b84d109ae0ddc38386b305d6288450e8711142a272c41a897d071a26641f2884f153d0dde4e583771439125621384ed0b5e114c13d852a86ef0f244be83cd12be127424f8495079e379c48f8c0f06ed233608b8530881310242018abc909f34bc3ef4835998628723c0c9cb143a1acc17f83cd12bd1cfe18e838b067d1cd61208bbc8e072cdc31246fb83d61d9a355c2b907651a3e12d834e8bf308d460c444f862227aa1bbc22d047e20d204bc49d012e285c3448c09161105b66d4852a812f127c24a85e3012e1a3a050c779108e1cd204bc5e3163a09dc33a88cd09a61274050809709a2135c5588a210e220ddc50c863b0dde186c54986db0bba09c44e586ab157623641c68c330bf208fc19f862f083e05b44fd80ff089d17e636d88cd185e0e34619823f067e151420f8a1501fe334450643778cea288431585cd0dc61cfc36886f30de22664508825b0df60ddc4fd866f08a623ec3078853108e313c2fc897d041e2cca1bbc27709a6134432985650f0211f456a842100a617bc42787a906ee25f41cc8b9a86ef08741bb828c8df71bc450885e30cea283438186fb13f51c0e2e6845315da1cd237dc6530df61c0a39fc62b14421c442f18277198625f44e5873f13f6194c5bd88fb142a07a43c08a0d0e061554668858f0ac2266450885af19f91e06269809709a2159423e8ad5087a01e239fca211396330c4be86070e22178c13b84d309aa1e045068a8b1422114c50a85af0e7e26641f28a5710a91cfe466849f185e0c741c6873f14c608fc1168aa3083a1b7a3c0ca150b1e1e0439a473f8dae30bc1c6823f045a0cfc39f8834963b12744a08b1d1562195417f8cc312fa08cc1cb833d053a1b4463f4cc38792272a63fc4d30142135c36d831d0642186c13a4b1d92be2c7450e4c0992be2c761e689ca962b0e4414e416d82da00c403c4abb814209c461788d9879225f23d2c14f1b0a0a4a342c64118110d5e1cb8ad2840f08341ab868b040d083600b82af041a0d5c34288d911951a161ab8017055e083458e87a5017a1a141138b15058e062c55d4685841a0abc1c083570d0a24dc34582c7045a2e0e1e489308f4b0abc3d24b1d86ae005c157820d0756062c465c2f90f491a161578017163a1a1446583aa963b0d5c157820d0f4b1a2c162468586ae0abc10686850d160b1a342c017017a0bac1ed835709520e042ef8011163a0abc1068685041e08b435282e90e1e0ea40d681a90b0e03646308b8312e6274c4ea898f06121e925c1c27717060f244c3896f12fe26144c586770dc61734315825b16a61e7c3d08851112a296c307873116de104a465c18b05f10d5e00b8011163a0abc106801d1196062c63f801700222c74341801c869f0d5c35d834e840f1bbc10682af058e080c1034bd18dde2f425edcbdb0b41224e074858f0aaa1c8c449888d0f8a20645d04207855e083410382c4990b1b944c0479b8b0e1e02352cdb112e60dec4b74207840e18ec352861c87030834157801700222c74558879b058e0b141078203040e08b411382eb05f20ba40c588d90d961c3c52483ab134a26244a689d707b602f41c086e70352291406c863b0eaa18746b187ba9577130c0d6438187020f9455d4bd58a222a0c3aa4b5b8de60e4c5ad4abb96a62aec5fa479b802e004458e82af041a1a1452047638f36314a093c763024d218e1e4898e841b005c0088b1d011208344314b15802e2f5417e8b1488ff121c23f864103b11a161178685058d2e0e64283c9130a25bc4988b83130d32164a689a514822e0c52240b9839a02f416f80a3017205dc0bf835d13cd0ba619582af075a0ecc0e6820d002e004458e82f905d1177e1958c97055e005c0088b1d0bbe218c1d5808903160be45ea8cb08bbf005c10685df017a32140e682f899771c4458c4cb5996a1032642c2af002e004458e81ad1196167c00e46858d0a321265ac1e913c72c1c47545df841a0cac64b82af002e004458e82e993c632c215ec2930c490836157801700222c741958089010600742ef88cb0e36073458b8401041a0ba415e867293c70abc00b8011163a0cac1138bd513c6022400e85df119608340e680a299630b1434588ac9957251c49e8945129a24cc4a588e70b5e114c0908d6e992f08b45404c858d1a007263fc2f9058931f621a859f0a3931b621e810f0a4131a61238033090d31864c18c5b9862274261ec98318630f2451e4c2b8ac615ac1494bb580ba2ed24f5c3ef13d5169e24d85a698430c7c19f4ab389362aca58ec18f0e3a24ec58e450f81d2143a5ffc0dd17fd306604282c8982f0c846584c0d8e620b6c3964beb83ce01640af4be794b622246a64bc594b62e82465c71b11952ebe3408600974b167c2ce8c40973f1c745c8c18f075d2e0627f8bea96c70f941ef898d134a1c6c38e8c410daa2d8c2c3858f133610d42b2851c96c70f941ef898d134a2e045be8b630b5e1b945c881e90e361c74620870f0daa171441b88431072101420183cf079a0f2412787a914b62224488895312de1c8c68d8933173e266c21a859f0222148a5cfc4ed19aa2cf4286814b0bda2e562f4829097030f941ef898d0e361c7462086d30bf92d8e5c083e507be26344d2871b0e3a31045b18b9103d2)) (q (ReplayFast.packedGroup 6 0x99c0514a158b3a006a05ac1ab035e071405a81f48ab713dc2ad8c7c94230ca46d54247803a091a506c4e10b8511062238441094e006c00e84188b37167c2cd49fb822e057a4f5c10f0a45014602680510a7d276e50389cb9482363451549c5809a013c1b34999941219644a74009801226644ec49b39366291a4ccc3c9133126de12883db06cd26ce3748a3693330024524497d8b0e14924a5c4f7158a14fa103c2370baa29c204bc097040d083604b820c9197025c465491f812e2b6245ec097196102e604b80b885d3025c1744381812e0e022efc0970bbd070e04b81c2915b025c6b04303812e0c0a009c0970025006e04b801a90df025c4e24863812e276a42cc0971159007604b801c817b025c05e4831812e2c2a408c09713650be604b82f88fe3025c42c47ed812e2f1a3f4c09715f91a3604b8b168147025c05144458d1a11123c5c98f0dda273a394c5810a791b5e5808df313ad1aee234866b18dd176e346857e8b37043c22185248aff090c222c4450c0912b66d68d948923025c5f9801b0026129c644445981d20e0c5bb43058a3a00ec28f40098dce00244d286e710c600263718009148a1b8c22c400980120c1437084910916126e23483b7077e275a248c6e5091b273c15dc3c91469002600482ba891709a41c884f51066190c192861707691226522845987922752182c6e7060a0e1643189a4860b0024371830512960c9e32a84d6860b00240ab82bb929a0f2449b41578c86135a004c2bb08b200241c283050dca1b9c37186e113aa263c4e789d30aba087431d814f02ae271c31783270cd60d7e1e983d1122a255c2ce859f14ca0d662ed871b15350c9e2ae84f70d6e1aec49a851d01b2108452f415782ae116c24443058012275a15dc45900121b9437386e30dc227544c789cf0baa18d42ae814f0912116c00486e313aa116437289cf0c6a053c27b85d50dce263c37082bb0dbe0c9c194835910f2187422386a10bfd0aee00484590dca273c2ae86e10dc62754373898f0baa18d40a7848913ae014427b82770dae0d7c4ad85810afe0f4c2db8915013a024c0ea81c906e235a430c848b09361a042748b6b0bfe1acc01e8305057621e407e81a88917157438f8a650b3e06121afc9d70c6a053c2ea86e102760d7c30e86a116d617fc01e8879045e37ca244caa506be188222cc0090dc627544e680e9070a1ae435d89d708b2274c4e88ccf103e0f443e28957066a1a241078b6a88b303a41c286b90d76087419a87c3103a333c4e843b59ab60db2142ca8306690a0605b807880130f240048a3c84032d641af87da801300242aa83c9040228aa10bc4a512bd080600485450ab20f240a382170402281a10bc6e5079213dc51a42018dca1b8c1db8469148a28d4577845b117a326c1ae83b4830b24d407e810f10f6106c1da40e58d1225aa004c009041e087410b86e3079229144b58a410d122daa070c96b148218ec5dd40098dca1b8c00480d901d203841db846907920f1448f895f01b71c6c522896b0bb62a6a004c1e901b600241c286bb066a1f0c3df8b61107e1f8c64881cb1826132420683e707d21ca43a881bb14ee171a06dc3850d7601540728161150e0cd2004c2f105da0bbc0f483850dca1b8c00483c9078e0edc20281850b52036c26d828101d20802140c6e50dc61ae435d83350f8620742598201946a29145158a0708b62a2a06dc1e905de0bb41788009070a0f241e383b7080a06142d984890dca1b9c37186b90d76036c19a87c316c2207441f8c910396056c25985c90e96045c2c38771123e04ac10080c3148a28ac4d2892b04da043c43f40db89120e1437286e701b203a406d891f0b0e1724421875319221d2c048875f0ee21eb4095848b038309fc0af4185891e123424483850dca1b8c35d81bb106e210c41d88950f8a1d4c3fc8733066a324434d80db10d2219c43787f10f061eac3b38459030a122c0e0825104fe0a0408b820109b611ca100c6e50dc628d45228801140d06ee2e284ad0b8d002617882ed05de07a41c286e50dce1b8c35c86bb07920f1c1db840503760cd43dd87c30f8222545b0881d107e297464881cb02b6058408b8285001212441008b690b3616a451a8a45140e15843ed459b8d6e171c39984e10cba1fb2100c2010b6606d42e3859b09c22044418420189920ec43a888311016166c6474009899208042d988bb0e96002435ac771025508062e3873309c21a6c3f4880a83770e1437286e30d6e1aec06c80e901b6247c2c3895f0cb627cc35a85c5106e210c44a87530e6632440dd869b04fe21a4433873d0f56080235ac8dd117506ee37186b90d6a32440af88bb0b8a20dc41c88950e6632fc34d878b10ce06ec3c1818092bf28ac4a0c92b0b3e1674651491f946a24d4515448b8d6e1aec245848f0e760806155820091f71d4c3f3836d06d2045c1ed815f081a014c4db48d9864a0db20abc5dd0db2116c2ad8aef1512225c026857502ad213e2138b68906b190c377839b154d1e062d78d4889af0e44581419f84720dda0cdc19f0336171226ac5af167906760cd819c89a7040c39f44d182160e642b48aa9176617ec24fc231048a127627d841c86ef041c1a24209953e1f7c533824f127d027e1048270812f0ddc04b88fb073220d44be409786ee134c04f84d5028e1bf438480971282) (ReplayFast.packedGroup 6 0xc0c1524d4581ee041c00f4d438202350a697c0711a5d26de44a89b69a8703d400f4d41845208e443a4d3f88062f324dec895049e2f3450389bd146926de12788510a561afc3618731136e183a69ac06b020201c40ba8d2f83de028a650c38f00e22c6c1b049bd88a626f2038c07103e205d250bc20f05410d864e28a1706cd0b7e192836107fe0b7c151454389d61afc65085428e4b1cbc6df869311751af635e87250c19344e2c881e3157a1afc59945db84da176c6978d1313b134be1368545028e34bc4e488bf13a227542b1856b0ad2273c4e389cd0b5e067627684530a56208c1278a8f14b620dc44d89d70e22163c2e2819d037134c62e6842715bb2b742f94d2f8bb609b46894d2788a6078c2c88749183d344e379838b063a16d419f833d08d2058c6898a4a9a3f078c6e84d1d8de6158c1c5831d067e0cf407b810702c621c4689c2031a09176e1368545028e176c4b989c9117e27644e889d50ac615ac2b489cf138e27342d784ed08a614ac1278a8f106e226c4eb87110b1e36b40dc45db987a09b42a285db1316261c2b1856b0ad226044bc897f0b5e13b4229852b049e2a3c41b889b131234462c78d1084f7109c13d45db84da176c3284c378d122f2617c82c894970c9446c8c3706d5176e2ed85691431176e587856b09121aec2ed83c9140d176e2b182bb0c5a1da4267854508a6307c41183930de60c947078503079212b45d889f311ba08345258b7118fa0b945208bc9092e191c2ed4bcb8ad22482593c5691445029e19283ad06d20b840534a4b89da16bc1928e0f0a8a0834593868d04e602941b4836d14960f6c08b81630d322cf45e58823049e2a3c2c38a5b106e226c2e185c50a1a2c6425581dd1aa506e660685c50b8606e4057c0af03d934465e684070b89343649484531235012602280490a611ce620681bb0b8e0bc439c4bef802a06345f780a29a0f0dc41d682e104e53406118824510f133ce51a8871079a08fc4b14cf18e5e1ccc38885af14692fa62c880eb17d10f862d782690dee2c6439683db0d220da436d83e099bb17140dd8589105101860308286983f16bc6ac44cb8996307a66cc00d10e133463a58c5305da1032616ca35189a26fa5b8c427108e296c10e8b7097632c047168988961f2ec449843b9961e25c41dc8950935b26b443b4b718be61e345b885cf0ba230b23c6c427108e296c3c68b6e8e7f07742e2426f9a42126c4c4426d84de15142b1856b0ad2134c13689d9139e27444e689c7122a275c2d785910e22119439883db0e7e058c54e426d84da332649283cf147909b61368cc5925a0f3c524426d8c761bdc61582650ad209b44908cc3879e28aa136c38b063a0cfc2b580f7020e09b44174cb194562d763888b5c986b16bc61a8a91167909b62b1838b0dee0c74707854501ee041c0b18d05153a09b41ed8c8910ca21c438785910b5e119458c4a5f871e09a437b8c2b0c86297a137c6f70a8a158c1c9856904de32c44c18973131626044bf890f0b5e078c2c885c5106e093c44a8b3d189a045c4b8832506d60f6c65d8988996309bc2564ca7878e24b2647c3c7124930662d78c1884df23d41378c60990b02940514c7f8792260a137c5690ad60e4c37b854504de25cc4c0897912fe16bc4c4858f1a4211941928cbb07b6101c1b585c5022e3772137c569185615ac1c986f70a8a09bc4e789cd138e16bc27689d70b1e126c192863b08ca32ec71083db0d220dac30d81170baa2cf44e98823084e366a232c4ed1132227c52d880708c92ec61e4894c84df09bc1d4c3b708d109be1e283c90dee0e4c19281671c1e15a44b5809718fa2f2443f8085036206a40c5818f0b4212ec137806505f20302137c18b0dee0c94707868d01460ea4137836882cf059c5d84c7d81ea040443f4c6f81ea04044384c2781ea040443a4bc9864a04b40c680d702e62f2260cc4ed16653026192812d16592f1e0eb81a8977f1bdc13783fb06e105ce0b98bb183e21fc25bdc22d047e217a5bac63b18651ca619484ff02761ca406b4b5b8b3a167c5a145dd8d72108401a850d090a206426c8bb084cb177413241cf8fda14ec0e781c903512d6607f811319112d1642f86e510e12cde0048c85131529de0c680d688bb1b6c1348a7708b92cce0758d42958b004c00e8ac4963b111c5a24b178a9611ca585c4bd0b412c1e52486e713492c0e52486e314892bf651f86e5145d2bb652486e514692b66097817a95ab04046534ac5803621f2039c30103e201ca132c26d0c4108ae132822a83e702540f94a87950e151c2a989fe950f288c2a689fc801300245434abb8d72109c2a9850c950f2a1c5444a9b977e2a4e37186e713452a264ec86e7131d2a1e32886e707922692342cd450baa1a84342416b82d61b9c372899c9507242437388ec94ef18e40374a71826a22b426b8a638c8619640ae4a5f8c42187c36d836d025a185a52bc6b70c5e309a2afc1350abe053a510c44115f512364ec86e5139d002600486e11442123448289b30ac6185609a88ad176e0572246ca210c76002437086510dca18945ba848c8abf13dc2af8d510c2a28445ad49b393661b8c3728a32920b24243718904944300241c98625960e23c21f0c62507c2187250ec015001a005c46f83c910f128664e683c9145526b61db89ac88bb09a4508845c942f))) (q (q (ReplayFast.packedGroup 6 0x29145208a070b2208ac706883a8183242c4908929124e246c686827b01810a5651a83cf124508ae2a38aa0818324846868c1e80cb33946174033817a00cc4b980c10dae019435d4163849e23344db406592e6230425686f307262cc45538647020a302414a86f307261a3417481f100ca05fa060c03312e624dc3798393017a27340608d9313a6058c63289c682c708744eb858f0e22230445f89c90de60e4c0a3862f0aa61e3433584ad0dae36b441c8899064a025c0dc85a90b5e273c09a81630a7a040407a841c818300cc4eb89cd0b1e1c444b988bf13921bcc1c980bd028e07bc4e785af0a8e19ac25686d71b5a08345258117167a093c5478837113606e2019c6f3072602f41158aa70c8e2cc435786ad0d4e00cc4c483cd12a20f3c487826f116a1bcc0828c090bbe0a5443b868d00ca0214060403384de00cc2564299909615342298d2c852b1b5438d891e80cb0c943468065191100ce0828c090de60e4c1928e0f17620f242ef887f0b36021417282c90d1a00cc060c1f1018108ae05e83931af22c3c05e86f3072608ac386426d89ce1212115c6530455099e1e48a40845702f40f78a870c8e08ac4c3897f130a25e424a89808457191c1c98a19057612241e48a41140e08740df41ef8de60e4c30a419d8de60e4c0c4c135115905de38889450b5e250c2c7840882eb15f41d741678df204d4456816302f6059c0ae41738876192423e41698b5e2af203ec6f9026a01f4456816302f6059e0368a1082c71be409a817b02f202dc3f841318162171a04ec5ad1925024e36e8a110cf901f609a86f902ba19f43f6853b0dba027404981ef0afa05dc1b88db700f902f613685db071e02f451f8a470ac628dc3798169131604c407b810702c6059a098c169131615a451684ed0ad628242a28cdb041e08ec52186291a6204c42c8892c82d30e3c4ec86f3078e24b40988163020203d40b3cae310bd04c62b58a0908a615a4516838f0a8a059c08b8169169e208c41388470ff619540988a430b9a18a4213884b0be6094450b4131826204b4471838f0456217c11e8d4882cf0e3c3798ae30ad628242298569145a238c2a280710772014c035885f06520db41288267052a0a64051818901ae1b644f88a430c52109c4258d5708e102f62ed838f04da158c379856b0ad202f451d8a2f140228940b98ae302ce341412881751a8a336a0bac20f047628e42e68629084e2bac42541678bb60e3c37980bd04da28ec4e8817315c6260c0b38d43191d059e05e85db04da28ec4e8817302ce323a0b9c563145e15ac50084530ad2289446b838f0a8a045c096813102d22d3c41387fb0caa0c0c58682a3054a007c128823d109628e20b3c569017a28942b18a2f09da15ac50088d704da28ec37985db071e01c40b9800f0652059c1b6836b02ea09441338299052a028c1fe81891372035c38c830b0db227c451c85cd033a212a0b9c5db071e1bcc57180bd003e01ac32a8172833b1fec36440bd8ad215ac2ed826d0a8a051c05e82a10b5e0d844e488bf13aa271c0ce89cc86c316bc18e838f067e0e3c379831d1c1e15a42a280f70206041c0b18a9d15c60f6c43a8c8910ca1c3c68f42a18de6158c1c782a101ee041c0b18ae310e10a862b189cf19b608cc58940bd8ad215ac37985630bb60e3c1368545017a058c57182a112e627544e789c7139a16bc1b0845305362452150c5690ac615141508987145228cc27685af166624a408080f510d50a862b4856b0ac6151415089ad06c316bc06c8c27020203d441784531a76163c63e42a18ac6260463784ac817b15a42b585630bb60e3c1368545017a045c026812d026205a415089d5139e271c4e685af08a619541818b3d161a0a8c152882710f2094411e87fb0712274a150c26d054212244c342a1817a05a4098812d009a045c2b4856b0bb60e3c2a282a10b5e0d844fe84530a6219541818827161a0a8c15287fb10ea094411e884b144d0d862d78169026204b402681170ad61bcc1c78545167a209c1278a8f0ff620dc44d8c4d08d20c941b08b6706d2094432a8365140e212c1b143658b5e34421b1c303054a21fc11e8a4086c304c4026838f02d20d9416fc65505bd0a860b48131025a01343798563071e19541b08b6710e220c41b182a1046a2c4a418c6f3071e20c47038b1392c60f3451a4361809a0d9416fc303054502f62b4856b0de6158c2ed838f04da151457180bd12e627544e789c7139a16bc2298655183e2a3c44d829b122a05cc035887906520dac1ed8bcd13ad0a6e0758d3c82e70e3c0ba807102e607bc16f8360817b15a437985630bb60e3c1368545017a0ca41b583db053630644c38a2914662c4c4944c19853615a42b585630a8a26b6256898112f225fc48785af1a4d0a6e1c786f306520dac1b68267002a01c405183fd04dd02f62ed838f0de62b8c2b485630a8a0a6c4d6806b017926b643b887110ea306443240bd853602f44d6846883e7071c0f983fe935b0eec1db890e817b176c1c7817505361bcc57183251c1e0dac05e89ac962716bc68949ad935a21dc1e38864935b26b432a82a4935b08d45d8429b8bb60e3c3798ae316260a6a1dcc38f0de601c40ba816703de0d8432a82de85370e3c4d683b9001a01ac69a82f7046a099c14d4b13871e01c41928b1319420ff470780a29a93) (ReplayFast.packedGroup 6 0x1f2c52d88470ff620fc3ef889b189e17cc307860d02ee1974216841283bb1bd41a7835304a21b0459d872f0b521a4438141758fb62bbc2c086dd02e906f603681bc82a302ac2e4412f8da2054207ac0f5025d05de39887330d7e1c5438b86990e72077411040eb8ad205dc0758cc913a103ae0bb85450066099c4c789cd122a158c2b58c2b139e271c2d780eb12e60d9c1f789a907320c7c4eb838b87aa0cf419f8957047e03dc14dc22d10f103ae4e389cd126e263c5f480eb0536207c22987c513aa1d5400889d286cf05f44eb42678a8a00cc1b3893312860f942b1856b128a099c49e436782ee151401985630ad60e241b683e506f60d9a1b6c3cf13490d9e1b68367144632c44fe436783c616441e789f3146a281c2d784ed0456126455e8837108620e438a8717112a1f9c52d8733081a0d9c28643898a8a24445e5892b1246246c1f2817c86db078c4c8899b133a26542c885af09da171455e8837108620e438a8717049e22543f38a5b183e1ccc206850d08a60d9e2118cbe86c7077437d4361808a011c1a741778ad205da193c23f10f507b601b844c82ef1c240bb89d1147a0f244c18103181e0d1419f8321003e08fc59041778332151401981470ac615ac0f68177139222fc4c789cd139e271c2d789d70e22163c4c98465106e06e20bbc03303da15ac2b18545064e05dc4a6432786f6266c4ce89950b5e26942c784651a7d07b62b585630a8a00cc0f689371266250c4a2893d07ca099e0be894c83db30ac2b585630e1206642a28033028e099c4e489c3117e263c4e689cf138e13b42d789d70e22163c0be8465037207b441c89d514b60044286842713a5099e615856b0ac61514193826702060d8451583cd12c2303c19f8345064208fc43a436186c20aec503436187ca0ca42d7817d093229140088a4107ca05f450d88dd13e613b42d78c0f067e0c7c1908469185a21fc61a848108ca008409185d10b9e3092194ca3505770cfc18f8c9884cf0aec0f78a1912fd07be1f281ef12f205f44c441ef8b5e0f9418483c9065227cc50d8a0703de291400882670c7604c2008c6ef0c6a004215dc2bb13010ca6022878116a90c9e4d283c912de0c2e64c8103184102be2e280af0b85070e04b88c1025e21e41218085058e0b240d881af055a070a097c32d025e01fa17dc47108da09fc2e0840c85d3389c0da854b08e211b413f84db081a354c2df8730852b1c54401427b865a01fa0e3c1c7080103be2138a5b0f1a2dbc2868213043e13c43a0876d01dd08860f587671aa6308c2e184ab0a1907ce122801e83db0fcc1fa85af04b6114c3168c1f104e093c3dc87fb106e2ed430881ed193e1a4c66e41ef88a62fd46748c1e82fb16bc2c78465197504c63178b710f922264461817d0e6500462ea82e70c42004410189f4815b02b409841bf831a035c0d486d50d5506761a883530246244a0bec69104a2187a0b3c42f0be5051604281b1035200fc2bd8b0a826b2184520807f077a26ea096c18d1a2a049e36a80d68183299c44a8ae4817b0f941ef898c812734041a1407f89fe29da03ece13007a1482019c03301820c741c58b9a806700cc05e807d00fe04b44c5407f806602f4516807d02ae291c1c986f31b3a290c4fb88e1068e01fc029807714120574093819d146d01fe05e803300fa0e4c379827700fe2664386407f806628b405e807d02ae0a5451b8a4707261bcc6ce8a43037e083c11082a112d901f605e8167017a0e4c3798bb7006628fc51680bd012604d461981ef033a28dc2a3807d00fe0e4c379894f148e0ba4504817d022e05e468280d9028907be23d815c80fb30cc52386f30726040c66d807d176e083c51b8a090c8e06fc5214135812600cc05e8a2d131607bc51b8033017a0e4c3798053176e0e4c3798a4713ee23841a38a09024e04d2049c0bd0126059e5ba80c1806623d2049c0bd006628fc51681ef146e151c01980bd07261bcc0498bb71411024e0198a2d129e02f41c986f3012603040b380d903de28dc6198a4705d205f408b81f3028b09440a28b7e82cf00cc51f892d0b221bcc1c980bd1866291c1748cdb02f605fc0b3820f022e2cd451b84ed02fa2824326847f148610842e68adc81830e4c049831d168d024e0198a2d1316276405e8ca707261bcc4a78a47147e030404981d904f6163c524427b84f6040442f83b71382025c1e2896c84f728dc2a3817b022e05f413d8a0885d3189c386427b946e13b413d883914b614342108653090509ee0bf81d70b921364329848482fb114c5a7827b026b366452140938de60e4c09a816702fa04040f880930fe106f621f824315a904b632a8c3280970c741c7804b025a06f2025c07700d6012c0858341045208ec24e8e12837b042c0bd834105f601341148deb08321482096c0f7025a05ea093c4530c52051c2768549084e06fc238821504461fd43fb824f14b62d3c2958511037a031409342a18caa2bca14ac38f0de629c2019c0bd064e00ca0f9c1f302f909b632b826c83e723640f98366813702fc3f84099809a013c04c809b138a23641ff40c1825a03d40bd40338066274451e80c1079e134c49240c198c200ce1c980bd00660c746198b750c8e194c0ae819d17360e4c06089cd13aa274c4e389cf185e083c0df40c1950e0e4c18e84d3052a16bc06083cf1456)) (q (ReplayFast.packedGroup 6 0x22fc4e189c9028e0c246d981bd0b5216b45c0806d0c7607344e9821d0456294c42388890eaa1c8c06f80ed0cf232e43c784eb17da14e4317845b138d08ae3e48899118a230c397811704a21a4460241cd8c7636cc4eb8711131e0f4c48a86f10b1e1a144e38553039a1f2444487230dae126c33a809716d608861218878839b175446288c3022e094429e861d09d61a44350872f15f6205c44c406d8b52275c1e98915118227542dd89d30dae126c04b806d10f106f61e9858f117e27245e688a1113e1f4441f88c517ea230c08b89d504a2095c40089c70aa612520cec6410dde2f44310869108a230a439941978f022312008c011032e0f3c4a641978022242c07bc94d07920674498406194b6201c2868be5183d0046075801101ee330c1bd83e5028e16441e383cf131227cc46e81310732181c0cb85a90b6616bc51a86f1176e0184503815d1482154c29c842708f613ac69b850c832f0f941bd83cf018220dc1158aa1146a154c3788bb7140d03de07b8010824707340cb40f780660db2039c10718e100460088d7f121e0e6449583cd121a326418f833f067a03dc083822d10c900460088a2b079206744bf40118a5600442d7812300e626040818399065104ce1de846880e703ac0918133026200cc039819d87320c2a039c6f10b522e040ce8147116625d445a89871762261431d816d00e625e20b6c58f0e220dec1f2855302da1f2441c8e2702521c8c4468819109233b2094c5af0b6616b426686770cf222ec40482570eea0d441a7831502510676323870d073222d44c38bb10d122dac0ce8afa82671bc42d985a906f60f940a381330e22163c1de846909a622cc4ba822108c606f44c2862b08f61f243e688890ff61c8c60d86770cf2104a0dec3bd08d2134c3788b811762025c0de8876844325d445986070b520dec1f2897902ba154c29d8539022e13ac34787c90f9e1f2c52d883f1136143471384230e4904ce30386f1028e27cc46e898900c20e642698a41176e11a42e6847b02ba0c4438c87c90a7213ac3c741238b5e0f2451a83c5079225ac46f88dd13e616a407580330de22e040918a450c7607bc5208221140e01ce22d80730fb614e409986d901460b9c1358620844316bc2d984cd06f60f942a984270c5e16fc3f087c90fee20e444c8ab71186095c1b341ef8baa039430085ff033b090c1178418824716a43788b8106f60f941e2896b0c0e16ec52083a911be025c43f806d810a090c0de8c3702ba04cc29d40118a560f940758033002201b409181310b1e2f3444c889f14b6201c41f83bd08d2134c4c389810c76151c27681ef02ab170c2868c1f09b22f92098ca450dde0552091c37b07ca181c12d80c103b2049440a883708d2134c4c489810b1e151c27681ef0b86143432984d917bd01b6295801106f60f9407581470de2048c09881550e22163c5e688a111321f4444483cd06c21c8c1de867508d2134c07a8975130e26144a8863b012e21dc042816d12f2116c0368409090a1ac4164416d8aa618bc0774155931229141cc8bc282631bc41f280610e22163c5e6864711321c344448399079a1c8c4c3895104de19d404b80f502aa2daa091c6f106f60f9412d8123024a11a426980f5131226145e683cd10aa22844a884510fa2025c3478877022e040404281ce824b1c642278a950e61048e1bd83e50c0e1bc40308bcd077a0f3445084690fa2134c07a868f12a2045c04b8877020202140de815d039d01864c483991b3100461bd83e50066051c19783c5079227cc46e8a1b12d60edc2348131146a151c2768221148a036c008863b148208740f78463033a048c3e687cf14ce1f2c3a68807107e1f7c44d8c1f0e621ccc22884570e2a1c5c34887f30e72187c3ac81eb08160944030412386120dec1f28ab71186048c092825302d90676076842f17a905b61bd819d0e760bc40f587ef081a115c0b641ef8a8e0dec14981ee80231bbc04b8689002217540de843710fe0b94651832d14d908862a3837b07ca12645fa80c10f961f7c40a8837113605da098c3c906f60f941e2896b143623744f983b708d2025c63e80eb0a4e1bc407a887f010a17045208221148a18ec0988a0702cb116c03681cf081205140b28bc2826308841bd83e50aa6109c31781310b7e11443f087c90fee20e444c8ab71186095c17d82e8844308741bd83e517ea18ac13387c90b7e08822e0c96b0d1217041218b6b1489170632386f10c0e2fd43e5889b179a1cc446f896b01ca1c6423480f5012e21fc0428243037a180461b815d0db204cc29f45bf8aa62dc22dec5390db20b9a2ddc21d0612096c5fa862b0b9a1f243e68a53108e1fec3aa86bd17da1e3a1b3c36705d1004614980108afb0cb40c681f7003515260c780128a5700cc4888033134a0e14285c3bd12de134c23441c785c6071a269c1030732308224ec25b181512560da80ae890302c4048c0910f6a0bca115c5af0455059e1f2862b0b9a2d5c362869916a6059c1788da288ff1b441ff447b8b9a18ac12d852716ae1a3c18a8117025214ec3b784511a06183c535816688132b3c01e848282cf087c0b343ff860e1b745ee83528773045c0ee438f847e0d0a1b3c5bd0b761034178827f162d099e3158bf50b9a1f2452988470eaa142c2f9422187ca096c3158bf50b9a1f243e687cf14ce) (ReplayFast.packedGroup 6 0xfe49588df00660044038839b007e01dc32c8b01054208d41138c7d15b22b8201fc39b0de236744958b010936237c07a838118fa21fc0358085046a0514691803f03e2028c22482f7097e2d9215fc01100660afc1c2896e857f0e6c1ab8107158e21ea0f5c8491032352c286407180e20f1c1e7822e80e315ac2b18545071207ac1f28071057e0f240b8817d1362346c4bc42bf87ca15ac2b18545079205c40be81bf879a25720b8c39b13020d5c0838ac710e101c61f285630a8a0e6c51a822f06ea0edc0cb86d708d2045c1c08c7d00e206fc1508c7d02e201ac43f832d031a2f8a0dfc38111be08d443f832d031a06fc06b86d50fd108be1cd898906ae041c563887e83d726941e4896f09a626c20eec9811b3e25e2083c10718e9067e04785b3033d073e2d9873e837b10342e482d30901067e0778c230f6e0d8c20680ad05e505960f5840d016217220aac39515a62b1c43a8d4106ed03de5698ac7033e21e2077c4cf099a1cca008c01113a2316c4c18399147a0f3c64c84d3124903ae0d481ab01120ae445885a08173299c23f80b9068614ec11f822d083502e644a8a67022e14dc0ee401181d6004407b89d701de1bbc5e1839912e609ac05c851f06be126a05cc033131e1bbc5e18373073225cc4eb871109ee273c2d780b9039e055205cc4f713ae230444383d112ae12b405c849a81df03dc4eb8011118224dc019898f01d6275412d80ef12e6042c1cc81bd0a3e148425e8421045e274c31585cd02ca273c2d782bf197622640e18847138e17cc5db820f155d0afe1ed83ef1352134c18f8bf30b4905961cc810b02c908be08589d7037a0e644608b1d1aea2ecc1188de2839b22ac43c41c3913e227440387fb038506f61cc810b0dba0cfa077c0f7126e00cc4c789d504b6275c00880eb1b660c2411780ef139e07341ed83ef135209ac2908421037a274c58e851f057b1b5c25685df10de21e2077c22f0066263c4ea826b0a42099c21089d3043a18ac2e685f3108a212444680ef095909ae08284ac84cf1bc449a852108760574545853f03a62932117c9d70066263c4ea84f7139e07340e7c3ef13520f6c4eb88c10dae066c70a41cd99762a545fa41bd843a18ac2e685f3108a299c42881bd06aa14a460d41c38a9a18b42298bf0837b18ac2e6885110e61c9c24e41558d9e1b64533889511861ccc1288691037904c6692873081df13dc4eb871101de0fbc4d484f713ae041428f85210b0e167c2ce86d70e4622a40988675039d03be18488c114ce22540808bf501de2752098c0f50bbe21e207bc131129a03dc1e7890a81ef03dc098c03302620dcc1bd86a5134a2e2c019830b134904c600881550262070c4c4892b0776042c1cc8c2108d1070e1e7890f02160e6415d413181d605540198011039a0f940e18131079a04cc38884d31302254465d8899111208ae2ef88b5020a02e428f85210b0e167c2ce8b5b0e461c6c15886750afa10640e7c085007a0b1a05cc5df020a1b7436a84f909f6066c20e859b010a004c15883b30172294415f8675007a25f43914131946a262409885af09a6096c0928468838700cc075801102aa073427b86f100a2070c4c48105126a16742cf8b430b0e1bc41e689510e22041427b852100a20f9469080f50bbe1c6c158841918da021401e82c70cea19a439186df110e0c1c08041cd8a1626920e1c399020a059627b86f1176e134403e834482ab12b4019816502a9066e2ef86dd0daa13e427d841d075a166c158801282ab055400880eb0066066c1c241bd97a20af20cdc3c909362c042ef83c5020a0664197850311be28d42d7819b0a3e14842cf859d12be0b942be841918da281c2a6849901b5066e46f85df020a1b7436a84f909f610742cd808500260ac41d683b3017221620b2c3e5070905560088105126a16742cf80eb0de22c0424d810509ee148402880f50bbe10640428013007a0ac434182c682470eb409183b28183299c0608bd90d1d04be3268a988203299c44a83531a4a2f32077caef08b60ee2036c3cd164901764b583bd12a900460088033131e01b41f789a913ae01744b9839909a60c7c1c5891481bf041c14d405d802227344eb858f0e2200cc4c7806d07e60fd445f89c9028e0c241e9805d139e16bc2a384ed015e20dc127889510e6307c71085cb0c122754377863b18ad01760088033131e27344eb87111b660f4c48a806d07de26a449b858f0dae025c15a83f307ea0f6c45f89c3139203ac0a386f101ea21e40108101010a04bc4e9821d01de275431d8165138e154c31784270b7e05543d087f70b5201740cd845108da2ed44ee89130cee037c2fb419b8de216f202ec289051a017417a4165810a0404378816482ab154c2df8839015d03be184825b0c5603bc3e4885306aa306c08b8451039d03be31585cd043a0c24529884701de1e3a097c0f5012e21e408086f10c8e1a24121857f038618042d386d30db61242077cbed0ea901b600889cd01d6275c2c7806d139e16bc2a384ed197605f444c889f138e296c403883f0ca60552036c011139a275c2c78937117e270c0758033028e1bc4036897307322edc5e1870d13aa271c0ae86270c8e154c4e980ed0b5214e409784eb067a083c69840ed8aa6163c5e68899113e296c077883f03362dba036c6f113ae163c3888937131e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a42aa80cf076e11a404b83c9143623744f9874b004e083c10e821b1482039406186471776180443f803b006a00dc36986db028a14cc61b4027865e0e0c0748555019e0f2450d89f303d2009c1848ba30f761f0c5338b6113de041e02a8160819f0bc46098b5f1969009e1c183c9143623744f981e90aaa03a43a580cf0fbe1f843f187e5049e294c52d81b90ef620fc19a858d08b205841518026819f0e0c1e488dd14361d9c3a589a513e607a42aa80e9065e32d417580cf035a290415183350f761f0c44a8b61107e116407b858d1846041c6a985cf03df13c443941ad876e11a41e480e90bc6191c34481ad148a07bc2ea8afb1a2a1c3c17285fd0972281c35981cb0d222ca43bb41ad87060f2446e8a1b0e961dc44f981e90aaa03a40d683350f761f0c44a8b61103a20fc22c81cb02c205dc02a85af14d2001c09541ad91ba27cc0f483830d82246401080551a2e05841728777095222543928b3a819f0e0c1e488dd14361d2c0f483b708d227cc2aa80e907fa0fec05181ad148a036c31d80cf1482272c50384cb09ce0a8c19a87bb0f86093c5b08c1f02c228d4029856115950a8e07486c7123201542178161170a2da2067c63b07f60ff40518083064a1bcc34481ef0baa2bec52882c5074e1b7c28080cf194612f40d741ad87060f2446e8a1b0e960edc23489f30aaa03a430381ad148218ac62f842d085e354c48c83350f7622543928730835b020c2aa8383079203a4323868914a20b14158869f0d66139c05f8a07035a072c2c387bc84db00cc312417981d207a42aa8379023a0c241c1817884d704840cb4261903e1f145d1422f8cb2135a115cb77004e05820bfc08d03d2155459f81610eee1dec0bf883b18460592113c64304d22c520f8cb77011605820dec02f1b6906e65298bc4833f07a41c1850f039e1afc093417f8e2a299c44a83510e5e1a4c130417b8e2a0f9434b872f11421f9c3e88825081905e61f287bb0f861efc5338b610fc60d440b0840d059e2cfc13f809082ab07a43df87e3081a1f0c41f87bb112a16242c685550e621ccc38a82d3033e32b2093c1bd0e5d022e0458026821314cc0fa410781f22c64397812b05a62b6a07cc58d0e2a354c61182d30eea320439940278d8e0c341878b69004e1cec39b876f0fd610cc23584670b8e307c62a408b8d8e0c34187884f16d210bc39d87570ede018c0458c81187103de2aa80e903d2073c2e28cd10b5e1dc407b881f17fe2e8409587c316c2116207bc7c50ea621340958458806700cc4ec8a4901ee03e44c5410582062b1c5bd410382060d1207cc399079e0aec081892c81ef00cc32840778c9a1814300843f195100fe1ca8ad3158e374c1bb885e806700cc0088077007e260a057c6db068101de0198c5a807f0e6c1ab8107158e007a019c011015e00cc1ca80f6806700cc057803f00220e6c2b4883500e2076408280770cb2361c5d68b39090a159c36686cf086a1a8c35886a9161a0a8c43c888101f219cc28f8a151191041608280af002200fc4b98033131e0e6c03889cf0b5e20d44ea856913ae271c2a684530caa2a9c59c86d10d9e049c65d83db07de0d244d48531049e20dc135810913ce0eba093c5af113e201c41f8531022e09ac084c51f1bae05e2082c011007e02bc4b98033073601c441a81d90ad22304135810500ee19646c388c902fe348c24286cf05be0c0c354851f0dae22040d282c4820b00fc05789730066263c1358011073601c44e7856913ae1c444e3854d0caa2a9c36781090a3e161c08283db07de0af44d441058b5e2af41a58196815f00fc00880af02160e542978655155103d615d834515462b4c11c887e815f00fc0088033073601c4057898912de260438883e5197622644448989073601c42b483cf1a422ec411582e8815f00fc008839b00e200cc057837507ca20d40ec839b0ad20f2425686d70936049c46f8a35020a045c4f381970a9a281c03b86591b0e09b40bf8b390da21fa2057c033070901c632a814e80d707242db403f807e0044035815512fd01ae50c803f80220e6c01f806b01ee25ca035c03f00220e6c03585470aa603d44e7406b802200fc019898f015e0c244eb858f0e220e6c0a3806b1b5a1b5c03880770cb2192c150840903ca2eda038c9cf09da16bc45f89c9138e0a4c2328cf703721a44038406b9b5a01aa07acd9f138d01ae01f891500221b5c035849b01ea025c43c406b873601aa0b8c1eb111902be18489d70b1e1c4445f89c9028e15142b1856b1856273c4e385af09da05f42328e21181a36b41fa8691015e01c641b824f10e6307c2e5860913aa190c377861a807f00440198071007e151c0bd8171002105ee2a9854700220f241e3839b125628d450380770dae0a8411a822718fa2b6443f403f802200fc11783cf02f505c60b886f1073626aa0bdc011007e08bc2c78711006601c415f83e507360ba40f881710b5e13b40be8cbb157a26c40bd889903ae346c52d8979175601dc6c541f1807e00441cd82e903e208bc64c839b1a3603d404b887700d701ac11a82a083e300440f882e98736243c1ab8107158e21920f8c22f02f726c42698bb0807f0f1c1e48033002201c415f8375065e0f941cd892b007e0edc51a8469032e045c5d8812791be0e0463e817b02f201ac697887f055a0cb40c681270765) (q (ReplayFast.packedGroup 6 0x96107849b0dae12b4460821d13a6191c3448b6b177618044ea84210da6144c0128815070a299c5fa4055806627440de88f10aaa275c2c784ad09361b5c04b83d1077e1c4407488c1117e270c4e48893037219d43e488391132015449b8ac30caa02841ed80e1015a274c33b867901ee033c16583f305b6263c67b83250de60e444e7836b180604ec0518e0710f103de07485550b1e06e441c81e702a22a12067cab507ee098431b40ad8caa08dc30087d30da61b6c2eb8b9114c9028632a86750e2222fc4e1872f0e622c64348865d0b52273c35984d90b92079c05089d30cf222ec34c82d913aa230c419898e8143195404b88c1046e18043e982c1059229fc36c86db0bae29941568085014625dc2508139034e01fa02ac03311e203a44e88555037a275c2c781b9113220e43d087790e22224c33a84ad09361b5c04b83bf117e270c4e48c130142038405689d31b1a19dc33c80cf05a20b5c6068287051216b402a85e9100a144c48c8284819f1d9c45d8813141902b647880e90aaa06f40dc88990f42191c06780ac81c316cc0db8da6819f0f6c13b88c105960fcc16882d705b630344c7828719ee16a419286f300be273c4e38c630ac2080413983710276088403b40ad91e203a42aa81b90ef2304c13b87a1117e270c4e4832f07ee0d1c5d1839d0f862de440e89cf0a26318c21089c715f629544ea40a181d215542c781b90ef2304c44c871111260f4445f89c313921cbc3988b190d2219742d485ad0b66273c37880a11b1a19e44e388bb0ac21a644fc89d48143197407481b90f4219fc25a84b70a26207c3e28335061a0c3c01689190e761d2c42e82d319821a6416c863100be0a1a016c0550059023e2ea845d1bf9018e2aa85130b9205840558c8d08d6138403187591025001e50c80071861022e32386890c0201d63698024804f0f3c49240258d1a0c0453f400784da0edc23483c9143a0cbc1e284ad0dae00941ed83e5080a269437983251802001c587865505fe0e4410881911c0e0da468b826905ca1a7c34584e50d65001e1ed83b708d20f241f289a518020c94003820f043a290407286470c021b4c68b83af088a1522003c38307920f944d283b708d215540748007014a304c02c868d0ef21df436982e514a6296c0dc874d0d16022419a858705221b1c3138b69084217fc68c89da800f0e0c1e483e5134a1bcc1f383e907b607a41db8469012e286c46e89f30aaa03a46298771105a009c19a8ac1000d009e46e89f301d21b1c15189191482039401080550c8e345c0b086d30ef238142ff40078ece09dc19281e9076e15540748383066a1eec3e187c1049e2d8440e883f0e9a11640e58161022e01541b882510512001c31580f7099616346118c1f1aa6173c0f7812a800f0c9408b837104a222543af87ab14d218c400385d30c0e04ac3b08d070b5e0aac331870f0e590096256826d03d20edc23486d7012e0f141c183c9143623744f98a1d0aaa03a41978033004e2c3c32a82ff0116083c19887d300ea0e141bc821b0232023c65a80a101220b2c0bd82d3059e230c3e487cf0f96296c5b0883f113605840cf872f00a6009461186bf053e1d145b48275042a108407040a1870603a42aa81e90792195417f820f011e0de408b8585146a046450d88dd13e62cfc0b087770ef6299c41d8351015a09440fc85a9053e0284111873b0e8a1e640bf40a18de229040728bbb0c0200d422586d908f1023e3ef87e314ce1dec1a8816104a2014c14f4075895a1b5c3e982e505fe03a419283910422089c59782a1010629fc244805300ea30dc33a8161140e0284520408b87060f2432a81e9076e11a404b8a1b11ba27cc2aa80e902f226941c882111c0e029443f80c3019e022c3ef87e10fc61f941278a5314b606e43bd883f066a16340f8408b811e0e0c1e489f311ba286c0bc855501d20cbc65a82d301160cd43dd87c3112a2d8440e883f0e5e116407c819e811707a42aa80e907061b04363872f1142226444f875314b6201c41f845902c212cc04540cf87060f244f988dd143605e42aa80e9065e033c2d98177196a0bcc3d981ad066a1f0c5b0881d107e05540e741ad8aaa1b1c59d81ad123222642178e0282f303a41c181791745084604b86f307221a340c882e501461f4c58d8235026e21fa067c3830792286c46e80e9065e1d2c3a887710f5e0bcc65a87e10fc605dc529877b0b5e2e8c19a8459061e04aa013c3c507060f2450d88dd13e607a42aa80e9065e033c013808f05da32d43ef87e10fc6299c44a8a5b0ef611640e58161140e0154329822b041e0cc4108821d13de10545208bfd16d108ae52d863714a606e419a858d0d82246439781458d2e2012013c32f070603a42aa80cf03d20edc23483c9004e06cc2d982f9043626940a2820f043a2904072864714fe1804369868c828b03a41c181770289086e08e837882ef1f7c3f0889514a62cec19a414587060f2450d88dd13e607a42aa80e9028a178c0d683350f761f0c44a8b61103a20fc3988733039605da0d6c1e90aaa03a41c186c116762af44508899113e16343a98a5b100e20fc115414587060f2450d88dd13e607a42aa80e91482272c0a283350f761f0c44a881d107e1cc439981778c6e05dc0dd8294828b155436082a316762af4407889f0b1a322a013c32f0706) (ReplayFast.packedGroup 6 0x45c09583710ee609441d88059050d080637981e90aaa22d45bb815f01b2017c394897910ee090c03b41ff87ca25bc1f383e9131207a42aa8ce70b5216bc4c08091842a25ec4ba88b3116a26245d883cf121e025c100887705f2021404889850372029434680a30e3a0ab445e4091848630da012c9890e2200cc47585550b1e07a455e85af13021bc41e7890f04de0f344a885b30b5a25ec4ba88b3116a009413b865505fe011c4b7813d0e1215840ee8127106e210c41c88950fce22243978cb50e461a4416986750cba024435980a509d212a4401867f0c521e32093c9890e2223ac2aa858f03d22af42d983cd12f622cc2e48e2709b2084465a81270122228444c82cb059e1f4452d888906a21c8c36386750a1a1acc21084271c4a261209ec95105fe09dc04b89890e2223ac0f48abd0b5e26042d985a912f622cc45a813d106e210c41c8a67112a1f9c3a9888907fe1cbc65a872305a619d404880a902c2057c06c811700fe17e443b413d85fe09dc3888abd0b6616a42e484d9042232d40b281270122228444c82cf0fa222241a78723022e19d429e84ff0bf21072023c65504ee1bc438881e9157a16cc1c88191008e20dc42188950fce1cbc65a82d301220294051813d1635011e0c8832505fe09dc38881e90b92136410881271142226447d888904d21c8c33a86b30d3e1c6c1588b730d1900964c4871111d609bc2aa858f03d22af42d985ad12f625d44598931004a0d1c1ce8047106e210c41c8a67112a1f9c52d88890e5e32d439182f105da19740778ab501ce321a023c9890e2223ac2aa858f03d22af42d985ad079a25ec4ba88b30b9207fc3ef87e10fc6299c4288895108e22243d1872f0e46197425784930cfe21b40b38cbf0d360234074804683ff23ac2aa81e91312163c2e484d90e222af42d78981079a25442d9897b12ea22cc65a816505d60bb43af81b9130a191c63186890d6625e4348872f11421d4c3e881cb01ce0382012c93113121c4447585550b1e07a455e85af13020ef42d983cf12f625d4459896f043607fc42188390fce1d4c52d8cb517fe0bc41768cd103021dc44c2812b18c600940af41ff926225bc10d89890e2223ac2aa858f03d22af42d789810b6616b42d483cd12f625d445985c903fe1f7c3f087e3112a296c444877b0f461cbc5ff87230cba12bc33f81bd011a3304317805483ff23ac2aa81e91312163c2e484d912621bc41e68951079e243c04b897b12ea22cc65a816503fe0bac1768877037213d409d8477042a261452587050d121864359421b93121c4447585550b1e07a455e85af13021bc41e68951079e243c04b83bd0b6616a44bd8975116622d4384870704020be410a8877010a086c42188390fce222465a872305e20bb433a81810592090c4c2421b93121c4447585550b1e07a455e85b30b9207fc26c8210842b13fc09d853c84231c443ef87e1112a222439787230d222bda100c325165e04f458f41ff91d626241e6895103d2163c1e7890f010a15544bd8975116632d40b282eb05da06e44c2868904860b220dec5550b1e06f20fcc0fb03e3043443f41ef812e117a0eac059156906f604e85c9037219e433b80ab100a1ad40af41818b1e1c442aa875f0f0606e441b883914b622245ff8723030219e433b8573156906e63b388130b1e1c4404e85c9036e2ad4270867702e3109c0b88722836f19e40318bce824f073c09341ad86ae0e5c6dc8c10834f1e5c206419f8dfe24ca0c7c7e5107e07a42aa8155008d03be07789ef01c21b046ec417f83d2304c178877b0c7d05ee3ea85890b1a164406c80e701ba141c6b88c791846201439e8787062e060c0ff4179922e03ec086840e82ef242c497809701f6043442b416f86ae0e5c0b7833f047208cc191884082ab16cc0e78abd1072296c5d4402d991a12ac2588815103e00b453380e0808f15542e4809d0fbe1f843f1889514b61dec0564043808a010c0238acc82a307a42d981cf023a2af441b86c10a8103e606e80e701de0a44143825b04a60d346d2873d10ba201431887150b9e1cbc3c9865d0a1217d207bc31f125e2514485823f00fe215a056c555192203bc0b08513191a104405640e984ae0a1c0a5834e81c3340c4f740cf8ece204c048805f09c102b62358054814318bc3c64063895612bc0f5405589c2203440588290ea21c5465b402580be25e2003c033000e23c44e489c3117e274446089cd01d206f44eb84ad0dae126c1e88055041e0cc401283db0142274c10e8215044624dc56187d300c619d416082c91152021438e818f12760eba031c58f0e221554665872317ce179c2168887111a1de441c88731032018c07084ef09e2079c39d87450ebe202416d82d50cc9028604b86470d12180436986db0bae0ebc68a818f10f215fc53240258aaa275c2c78331041e12b424d86d7012e0f4407488bf138627241978025126e2b0c3e980a113a6085411180ad0cea19dc16082c9115202142b7887901860892056c58f0e22155445f89c313920524665872317ce273c2f3842d084e221c44687791072226437889c710e62064031872f0e62158427584ef09e2079c0ed85a90a721d1439d845b10121d7c34a89d481431f4c32a809711821a245dd860105820b2453f80ad0db21b6c15688a9010a028c0e881d5074a25dc20c81a701ad))) (q (q (ReplayFast.packedGroup 6 0xb6405480e71105010e2818007004a0e5c2aa858f0e2207a455e85af010225141de8469079a24bc1e7890b012e0c7c0bb8343047e215c07b813900660e3454b80b5009a045c5c689491272015402185b3099a172426c82f901220ab405180a50372033c20687070421033e16782d31b1d02062aa81e90a06001c012839700aa010c2c78081107202e452d8cae810315542c781e90b9213642818007004a1c441de8469063e0f341e780810822105c4ac8917195e025c40a881f103620640bc88950fce29744468b8d0e5e2a7c39189ed0d220bac33a85f30c4e1aca040c5550b1e07a42e48503000e00941cb805500861c441de8469157a16b42d985af099a16a41e683cf026e0bac17882ed02da06e406784d90e121c1c37e808112c6052c518408180861d4440584e10eb6020426c831f0066140c077814b124e025c70f8343047e04d4430811701862b340af89130efa10a40738742829709040a540ef921a03bc4b3416d8b1e1c4425784ab0e46332c44380e714ce225403140ef8ea2202c55a84e10cb6118c077810d01f60cec4f885d9108103be18f8343048a08c4420818d056601fc27f83f9016a14e434384bd15f6057202ac38d00aa24ca046c647025101561c681e90b1e0f3c48883cd12a622e44c888b70e220ef42348555157a16cc26687070252268402a88430fce2a7c178808c80ab15540f487110b1e2af42d984cd077a0f3c02a8a9f02ca0236176818080ab15542c7871103d217240db8abd0b5e16cc2d684cd0fbe1f843f180ad112a2224050877b01ba1c8c02a808d037900b60038025071a01844f988dd129a269405c80e5005a28d2072c5af0b0a2214063ca91167502e60f48555106e210c53388950fce1d4c54f810700c500b637e87070e12001c012838d134a253403081e90aaa00cc04e802d08d20c440b68587018e01b44b580e5014a05fc17881f501b2103446881c9038a1f7c522853d09fe02e2072c183077624ac4b5858d06221c6450d88dd13e607a42aa80f9028a2a7c17582ed02fa2904072824101de068c164418387da2a541f8417d908e1f5c1d88ab50f0a173c18c878f0306141432f83a2828b15543ef87e3028a1dec083416d877624ac18887190aaa07a404e8a1b11ba27cc2e48151026e0bbc17882ed12d603e40b68a41048233ac67780ef0c8a00ec43f416d908e296c3eb8751101615545ff80a109c2123c25784ab055217442fa40f98f921de40838ae881df2e3436d8a7280c70bc417680ee805b15540f4809d0dfa1c1c3848007004a0e344d28a1b11ba27cc01980f901c616441e5815502fe172409b896b09b20bac17683b10ea21d7c3c2880b00c60cec0a58a410efe00b4270414b8d1229cc35982c1055a2f5a031c59101c60e7c2aa8735177a290411f822d0efe21fc27080c300c612c40c38789034103e61cf855503d2027450d88dd13e624ac0a585870b1a03e40b3c09703f2025c18f8bbd047e21fc0c680b500fd04a604b873514e6043407d841e81f3286c46e89f303d215544b582ef081a1f7c3f087e30fce2254423877b0f46041c0a2817f00b22fac14880f901b218bc0948a40820f039c0834145912a299c4f780ef0d820c54189872f0e7a05120a5c55502a204dc17782f105da0f6209bc55502a207a42e4809d081a1f7c3f087e30fce299c44a88470ef61e8c05680e701d203bc02c8e2717d6137407c40ad8fc61dec3f08a5b0fbe22540f4855502fe02b2094c31f06860914118887f031a0acc03f84ff016a2c242d080c1097a2bec5224061800e0094019890711ce01841f288ed071a03b2030c033120e163c38888a311e623e40038025079e2394076838d11da018441b88431072299c42888950f52211c4448bcd0e5e0f3439185ad0b66197447483bd08d2025c22f87351206059c0948679011a200a030c033120e0184076c3cf11ca0f3464c82bb03de23a2030c033120e163c1c687090e0e03b46e088ff0b5e13b41b2817d0b86226444f88f709b20182076c03311da241c1e788e5114623cc00383cd077a04dc474846911ee025c22f8735120605b431780ec826f241c1e683bd11d211a404b831f08be2ef411f887d002a063403f80b50272169c17c8091055a10045f780a317e602dc05f8ac5097a121a048c8b117b5009601988eb004a014e1c3802f1261009601283df08d20f944b783250de60f9c1f483db131200cc47581e90aaa25ec4ba88b3116a02441c8865506d606445b381170296210c3a98b7702be038c0298bb10542192c11a898510ee060409b8c84829707a42aa897b12ea22cc45a8ce70b5e2604601813b0606028c43b80a500ce06e4152823d130902461ef846907ca25bc19286f307ce0fa41ed81e90aaa25ec4ba88b3131224c40a5836b022e024441b8843049e1d4c5f58b7702be038c02f818112f2261463184d5130102461ef846907ca25bc19286f307b60da4128836b022e262467385af130216a449883e512de1bcc1ef846907ce0fa40f48555080a02442b0897900be077a0a5c93107be11a41f2896f064a1bcc1f383e907b626242c787110aaa1c240ff8837108620e412787530f52296c4448bff0e462ec41e784050cea08044c085af09da3354296814b022e2ee2100c469121e025c4b783250de607a42aa897b12ea22cc293821517d608040c08984842b) (ReplayFast.packedGroup 6 0x2af42d789810b66014c00080a912de01842c780330a06001c01288eb0aaa07a40298975116602e42e48711157a16b45d883cf121e25ec000820f12f2017c71384db028a32d417582ed04f22b3401b8985043e084c5a040378d12191c3028b65059200dc22540a98e223484192834704ee1bc45d883cf121e025c2aa897b12ea22d4459858f041e01844bc805f0116261410f8213084e023408b841514962c6c2868bbf05f22064051888d17f229fa046c213043e15540f4858f02be00b43bd80dd0fc620ec39e816519a101d62818007004a0f7c4b883e512de0c941ed86f3000200cc4758053011a24c41b58117041e01d44c2802d01c6243c5d8832518021f4c5cf8b4280eb22d45d883cf0d1229d403a890e811b0f7c4b883e512de0c941ed86f306d6045c1b4825107d20f9c4bd897511661c441078bb1080a029c0468984814f15542c78213005a36943af8beb00b21de43be88890e9a1c8c2f5828e805b15542c7802c811b09dc1f2896f0de60f7c4b883db14ea1b4c2ea80a680a7014c475402580020094046855503d20dcc2c78711041e0e5c1c680a9079e0f3455e83bd099a16b4234831f068603640bb804d02c21ddc3bc877b112a296c5f3883b0e5e32bc28985c90cba17b4255867e8153083c1f280bd063e0f341e7834312a6244407d809719c10236000820f00660f3c47283cd11d20ef4234809708be2ef2026c55502fe0a0c0c78a9e805b2ddc3bc8a5b17ce17b428940258002083c6f340018a06001c0128001009a0dcc1cb838d005a0f944d2404d8a0600040038025009a25340468323063e0c84234887f077636e4495408d8a0600040038025011a11a41dd892b010e034a046c503000201344a68007004a346c4b58af101030f2c495404d8a06001c0128001009a11a41dd892b00da25ac0408087867a0cfc6078039045a21fa040cc0f064231cc43f4067867a0cfc6078039045a2d2a026c503000e00940008033120e010c026855503d2286c4f988dd063e019c2c885890b1a24ac02a8c0f067a0cfc01c80d910fe05fc1c0896b05de2a7c0d38145022e269437988d880cf140c0038025063e00040198907008601342aa81e9143627cc46e8067106e210c41c80b9112a1f9c3a98a5b081a0bc417782ed067a0cfc4b58039045a036443f815516ee2ea40618b190009019e2818007004a0c7c0008033120e010c026855503d202740e785c90b8a16bc51a8061140e019c4b582ef153e29bc0564067863e15540228a41067e028406c877916d901361ed83df07ca26fc4d2831f0de60dac1b4811700aa24ac071859116ee33ec0264055863e31ac19e404d87be26fc18f83db07ca2694379836904a20dac08b855503d217142d78a3500c2281c02f815f03be1de417780a112d601145204043920e0e1c017894c8003140c0038025006600041b9804301d90116120833c808700041b98503000e00941be8387033e010618e8002800b01145c44003879a0f3c15d8c99067a05dc01c80028003140c003802500660014281800107be11a41f483e507b6163c0038025006607a42aa8055009a339c2e485af008202c40558e270086020403340438086019e1e6896300c22572021c31f067a0cfc01c8241045a036402181610ef21df452d8be70e9a2e542894041879a339c2d783df08d20c7c1f283db00820204497896312a61bc46018e0f06d606445b3813b1022210411c80670caa3522040c31f1a1e0cf419f8945126600e411686f106d604ec42b404199ce16bc2aa81e907be11a418f83e507b601044b189530de20dac1b4811704a201844ae805f080a077a030c6f10ac22eda020c3df08d20c7c19e833f045a01041e7817880870f6c5be88610de60532020c3df08d20c7c19e822d04820cfc01c81e90aaa13241f483e707b6010c379836b019601040dc8860809b155418f858f0e2220dc4218839112a1d4c52d888918f632bc5ff8723079a0f3c15d833d01b200e4672863719aa2ddc289804d025612d433b874680ab15541ef8469063e0f941ed8397071a24cc02a88430ea60f341e789531222025c0308beb1826045c06c8343025a0c9a030c3e5079a254c1e783e5122222e44cb8991116e07a41ef846907d20f9c0c0808d16f901561f2838d0aaa07a41ef846907b6163c2818ce70b9216a42d784d9133a1bc402180a51c4e26542b08b631bf222e418f8adf180e0eb454b82ad056214f429d80a301aa160c0c5841b1882168c043868b0872131a021c3e5079a254c1ef846907ca339c2d7899d0de222e44cb8991116e15540f4831f07d20f9c1ed81b916fa191c6758b8d14e633bc369803b1912033456f40018a06001c012803300020016030839701d900061e7858f0e22140c003802503d215541e68abd077a13342d98469063e010c15d833d01b200e4672804d00aa000c0bb817f0002063c4218a9f0ea60bb462c81808007343c5698ce2800315542c781e90b920f3c1e687110576015401c80d9157a16b42d984cd02fe02b454f82ed037200040018005115e229c1168c0f0fb901564ac822d02f101364938967012e35ea021c503000e009438883bd08d20c7c2aa858f03d22af42d985af079a0f3c1cb8055010205dc485892f0686025c11f80f710ae045c0618043106e210c53388950fce1d4c1a9834f0e5e10340af8b770626)) (q (ReplayFast.packedGroup 6 0xe1c1c18930827704ec13d415794be055a0b0c37f02c105261c88148811f1bdc04741258dce0492094c6eb025104761c9811c808b0c7c0224165952632aa0b0c62f104105562ae8184829b153c311414b86fa08220a4c6f70c2d023e31c808e828b1ae42a1413d8df20ed209bc6e516b904961f78124826b1ba40e1412d882e32e2095c6e9053104a6315849c824f0cb4096411d8ac6157a07cccd7033d03de319820681df1bdc13240e98a06085a072c1e50f4903561908c96815f13040f6409f85c2027a03dc31d182d01be2cb86790e45018e3278397047601ec03180af00dd034e4918963048204a4675864519b1033e45c89110252254a064c23f177902e63e881170d1d02c60bb8bbc815b259c055cc2f1ae208fc1168d7a81530b945c88ca2814f15f438d801a812b24443228ce1177902461ed840706d21d3c0af408d80ca249c4b3820d1c3e35c203ac20310c9018e6c1807a809b17343158c4a804f1bdc5c9400b801608cc11482391081002e497823f045a215a000c001147a000400589470a06001c4c181ad004d002e000800b079a28f2005c001147a000428180071306002c1078027033201346598bbd02650136000802712ca025c099400b800228f40998001147a0f34005402b84622caa005c503000e00044c1831f006624040058a3d004e066446b8965012e32cc6b88343133e08fc00f818d01d6075c03a804d00fe161c015806280ff063405a8e1d01ae022436a85010af9013600080331202009c281800713060c7c0cc8097196635c41a1823f003e06340264063870e018c0d34075822e048403f8a2e80c7056c0168ad70eed00ae281800111ae00cc4808a3d004e259400389830332025c659831f068608fc00f818d01d6075c6b8802b009b37042ab807f0272280405a81f5012a02dc05f840117e6011c25e8862805700cc000890101ce0e1c0058503147a009c4b28097000e260c18f819919660d0c11f801f01861cd451c8d71133e1c444f488d5009a00ac20687df0fc21f8c533889511121e8c5e6872f0e4603a45a986770cf21a6c401886910ce15c439e8d030ba21e42015c965012e007c0c680c3133e0e7c51e803312020e1c4f488d511ae284c17582ed05e2018c44487230cee00ac0d98401012a0b8c0fa8091035500ae46a8a130ebe00ac3d582aa80c71f2401680e1023a1d7a026c0330002240407383870016140c51e8027012e001c4c1831f033232cc1a1823f003e063439a8a391ae2267c38889e911aa235c509812d1a2a0eac08b80b50e3a0ae415685a1035212f425d81c50286028c05280b7009a10343ef87e10fc6299c44a88890f460384347872f0e4603a443386770d3501361c3802d14b6211c0238a010c5e2fea023c561172d00b63e4877903820d3a015c9e911aa284c3af891313be038468185d1004b1d743e6400b8a06001c000898307be26e418f83e5133e0f6c1c68c2f0de62a746b883690072032c101801e8003140c003800100162622000c00b004a0e5c4a680470aaa07a4012838d06e600b40058001041e23744f98a1b134a02e40728a35009a11a438c8311030600ac06c80dd01ce0d0c031850700ea2a7c3ef889502f621cc330872e80eb0c4438c82ed05e21d7c07c8da503f61e3a031c6db06e611a40c183110e321bc40f485c50b52018c3ef8a67112a113c1ff8b570e5e09443858c771489018e50d89f311ba07a4107806d02ca33444b5873d042629d4520402b83d2155405c809d02fe00ac2c68145153e0a0c13c81610f8e113a026c00b004a0dcc023802d071a26940728a3503d215544f988dd0172027450d8001041e00cc18f834301b205fc01585870b221634495814502ce2a7c15b896a805715540bf81e9009a063c0b08a9f0eee1de4533889514b6018c0158512804b009423483bb00160004107833d068a0c8c19081f1125501661078c2e808f002c0198906804b0094000402d801600b40004037907e1322016c3e507be11a4012838d1349009618f820f0679002e0128503000e163c388803311d607a42aa800b157a16bc4c0803706e634841e7890f079a1bc40168931072225bc3848707027900b601280330a06001c475803706e6002c5d88d21079e243c4bd8975116a22cc000820f04ee0e741a3802d01162612016c58f0e2207a42aa8abd0b6616bc10f8213005a1d143a0873d10261dcc095808d00b2017c66887e10fca222441f87230b9219e4270400b804a140c00383e512de00dc1b9803311d60004107839112622ec41e7890f001626141f2896f07be25c445a808a80170f941ef855503d225ec4ba88b30b1e1c4410f8213005a1d0418d800b029213b42d785e50b8a20fc3ca400b8426087c388802d0e7a314c3a0877307d20f942aa800b108604ac3a98bea805b15542c780dd09e22ffc01688151032032444688730bca1c8a005cce70e56163c2aa81e90b920274109821f07ca0f9c1f484050e221d143a0800b0e7a1fcc3b9879d18a604ac5f58e2709ba029c3bb84551972098c13e860a806f00942818007015224c42c78711006623ac0f4855500ea2af42d7898100a62ec469083cf121e0f344bd88b51166000410781dd1b3e195417f8047053a00dc4b78251130a049c21388371072299c52d83510d8e1432054c0250a06001c2c78711006623ac0f4855500ea) (ReplayFast.packedGroup 6 0xc941c880ad03d2014c070898704d2190c1f088fb114103864c085af166e25e44bd89751166114c314819f02c61da43ef88370d261a642e381bb1052137c3d88d8905e6103204ec3cf079a0c7c0018075072e242c0bb80b1001606344698143016a07444374087877a11a41e783cd008200440a38277013a021c2ae810702ba03841ce8d9681c3051c083815d09ee157418f8d9701c204440a940e1828e041c228855d0de213dc02889111236310c49288a7122e243448e805f0c5e15640aa82eb01c2161c49a8d55060a068419d82af02fd038602f862f0ab2055417882ed0dce0f941c3871102a22af43af85a912b6045c0af87770efa299c3dc817d01c106861828de882ab1b9c1f28387153e1f7c3f181010ef61e8c0af834d051d021e1c38711010e25e44c0896f00be05144c1408782d60a4c1c383cf079a1c440a380b301ba047c2d780870a9e26541f28121029305143c0814b04fe0d3a043c31f150204441c38711028e017c043814512a6268c04b823f0dde18ec5a4887b174a01fa08fc31f150204445918097047e05e400f40878e220e1c02f81490c5e19bc04388b70342267a06ec3871222246c492805f028902ce18f89631246025c540811102f233ca04ec3bd08d20f3c02086f3013a157427b805102322ec448780dd02ba365c08e83fd06ba256c05985b6823b025c1a3815518022d6a04ec3bd08d20c943798011070e0f3c3888041028e0a4c04e86e5015a07a42d7854f00ea22cc4ba897b12f2243c02f81a1130e18bc31d8b4916b6068c0d3811d19762af40a688a11132164c390858b023e1f9c4238c9d081a0bb4178811b156a10ac65e411d80be07a41a3838707b6101462e8ca5051e1dec08e883b1c45069e31d86f30e221e7c3d3889516c233dc0e5869101b2186c3848b108347153c2d781e90dca0c941c38711012232ec55e814d1142226439081170fce1ea442388d9081a327412882ed05e20a3410f811a81230e1c1ed840506d6045c04841a180be153c2d781e90dca0e1c388862b08a61da43498699031e136c26f819f1b122ad408f814c833f16ac2c58748831f171c41e84728313181c372816314961ddc4fd40758de60f3c1c682bb185e2e645518297022601d20c2c51d03070c1407e841882a701f4540414993ca26440a289e88233157406e8b7502b902764c0809d1245041e2ae86f1129503762ae84f7151602cc44b40ad9306249404ec31d012b0e345cc4087899e283c3b48a1280f715642a88a2e80b30a3412a811a80830104021c009000d01060088147008601044bf8985131225e44c180010aae109c2c781e900a61b8435c86e30dce143432a898712de348440f826907220c9447d4041808600440a380590dc206142b686e70dc60e5c0208a45134a18ec1348833063a021a020c6e7072e09dc02083cf000624446dc807a810f04f427a814880b3010c1cb800114560f3c49083cd12c208cc0b04041872e09dc02040438022046435b86b90086059c4bf88b312ea25ec4c2898912f224c44c1805f0aae109c317858f03d22aec0a9881f1036206426d875314ba20ec0e5810714ae17bc04e80dd14f1010e37380431456266c1e6818912c1010e37386b90d6e1b84008814700b229044a689a5140e010c51e831d071a017c2ab84270c5e1dfc495808712d60bbc6248a5880b31b9c35c801100b22684499899501f2267c2ab84270b1e0f343bf850d077a254c488881b08d2297404b8a57041e025202cc31d071a000c02c83cd079e02b202cc38d030601641e78d6b1bce0aec48d8097047e311202cc557084e063c40d8a5d00b2295a0c7c6b90a2203646b84183837e0f344b2858f1576379c40d820f14ba295a08cc011000225fc4fe8a2b144e250c51283cd12c206244cd83cf124204640c7820f077a060c4da418f944a017c5158711070e051451183cd12c20f941e7892103d2156431789e11416051c1de89b5063e025c2308bbd047e21d400a80c300fe063413d858701d6045c09c815103ea34a4566815f014a0bb43be854b12261ee40bec42b08e105861a2833d064211820a2c3e50242053208cc3e503d200044fe85590c5e0e1c388805f13c2282c467860702c219bc12d815d0ffe216c4508a23159a04a45e68dbf0de2045c08c86930b5a05144ee817d08ea0c4c2124189945633e40c3c3cf124106161cb89aa83072ef404b84608303175c5d7417f815e113425f82c282f717543198b6b0bfe03bc0b6c03d083104761f38762802305b4008817b02fe00cc37186e7166e261c08e896e82db05ec0b6817f801200ca0b6c01102da25fa0bdc9e300230cbc0b6817b002105f62e6843116ad05ee1cc88fd120e0e641e683cf11d2239408880d5077a23bc18f8bbd047e21f40bcc07f01db167c025c59d014d00460be8011009615a4076803282af367411d88da81db365c54d404b865e05b40be801113361b9c0194011865e05b40be80ed02ae15a4025801082af250c0ab8a290dc600ca076c32f02da03b413b801081db241c13b832f02da03b4008c0110dca05ec5ba8563164d05b600086e70dc61b840bc88eb12de2cdc4c3839302d905e600086e702f20e641c688ec82f30004372817902f618ec6198d1d02fb03b4483417b8dc224144d985631866194c0ae818882f31b845418a9b02d605b62b18bc282cf)))) (q (q (q (ReplayFast.packedGroup 6 0xf240248147009e059404681e902d6014c38880ab0b5e2c6455e88a1113e16541e687d1100e24fc4b78647019d013e024816b006e0f941f483e7126626544c888b7133a267c4d1805f03d2013a014c6f3064a00a427b80870c6a17545ba86df0e361c742208afb0a42180c34386890072091a043c6f309ee0144192815d04ce2a945458897019615d438e8d55060a1b7c2ec841880530a4c03d80290c8e30cc5c1407b864a1bcc31a85d50c361a8434e8afb08821c745464029879200a2024c07b01a62802014c9b3070e1c4404381e901a600dc02483cf012a03142d78b1912ea25e44c388a1113e017c229862d026a1d4c3fe814d08e22ed412c82551ace00a408d40d380f6153c4ff404987ce0fa404381e913660e1c01b83cf012a16bc02480c512ea25e44c3805f009d03163238c32812b260404a8922810f0f3c06940218082009c008813307921574149802100ea15140a38087018a059203ac6ef0c6a175430d8d4705ce18043018aab065601d2062c021010e15740298711011a03142d78b191142227c1e683cf0fa2201c06e893f12de254c18f8111171903162ae80ab828e26041e683cf016502365008a2f133e19bc51d40878a8a15740b5803705260f941f483e7126625bc4ca8991116e26744cf831f00be07a402789a30dde18d42ea861b1a8e2dac555860300eb199c36f871d0881013e2d784530c5a067c0c7876909b6137c4d7402187920c94379855d052615143888147010e18d42ea80ef0c361884348804f00420f3c06981e900ea02544bc8b371262260467885af11422af43a98bb10b0e072c34480d900fe05ea010c3250aba15142818711079e034c0f480ab011a0254459897b12f224c44c0805f0b5e33dc450889f0ea620fc0e5815f0b8e0364062811709be314c3b580f300422cb443b40ab864a157403ac14700e9021e192855d010e0664046809501a625e44988981130e07a402f862d01562ec204ac325012902361b98b9902cd021e192855d028e0f3c03ac075121d014e1be80f88083010c01380110082014c4bf823b072e379a029c9b100021b9c13b805312de019618f8003872e000a029c0010dc61b843278277028e0c941c884d70ada122c00189868083009c008813300a625fc32383cd079e25844908ceb0081014e00086e30dce014c4b789a3079e18d41e680ce80a7000437286e30d72178c192808d079e191c069858f0aaa07a41e6806500a6021c4bc8b0f1762243c2ea8689012e29d457d8243084221dc286813b103e03643a98b6c81a7260c492838d181e30bc56881f2811b0dcc1c3800302cd01961c68064810f034c4c04053930e0e34046404188c21cd201ec97f166e0002013c0110082014c1978087007a25341378a07147a15645208383028e009c4d283e5078e024451a855d09ee041c0ae860701b724ac46f8503078a1b5c06d809712be02a2048c00904d5009e5038a3d028e1bcc192839100e2064451a85170b5e009c32a88df07fa028c19286d7095a0bf4703887f09f603f40c68bef01ae02dc5e94027804e0dac1b48a45022e0944095403d80a6021c503801107060cbc020814704ee017c51e81e9076e0f1c234803d012226941ce8d9702ba29140838af4812324ac5208a070c5e087413b88df065e02441ed83fd07f6298405182eb05de25ac04b8083015e02a427d84f910fe2ac40878a51035d02be28180e912be0ac445e40a9830a147a048c92b11be140c36b8c01012e066c4af8185123d00f651e8559070600242ae8a35007a26941f2826a807b28f42ae8a3500be290410e83c7125607a4317827711be0e0c197850301220f144b580ab01b6257c53082eb007a1b5427c85150d1a2ac4651808309ca131a01ec097064a237c01e80a907fa0fec2dc80a312ee2ac453f40a9973e02a45588b648157025c37985af0ab2114c384818881230c94379805f1482156431787090121021e1e48052806f1c4463d8a13113e07a401b4049992230fc024403d849a00f44f54053808200440a380531312021c2ae8119020e0574055894d072e0dba055c011028e0104043805313120464083815d08a226941f28dbd160e157427b8a0711ba27cc50d88df148218bc51e8d9701561f8c41d889b153e0bac177896b01c2161c49a8d55060a0cec057844d0d160b22070c2f105da15640f4862f00be0f940a885c50b9216a426d89dd12b6354c2e781170e5e2b34016865d04f2211c2f840ab8ab2017c3bd87f9039603c4238409d912a299c38c813115fd021e0298989008202744a6839701ea0d5c043409d80a6281c0088a350aa22bb41c3805f013a26941f28121147a05143c08b86813b014c4c480410022051c379831d071a0cfc19e8aa302262c1462340879546044c43f405380a62614020808709ee157400881470232041c0ae83bd079a0f3c2348967124e0d64088891e810f01040088147010e252404e89b0810f28c4501871100220e1c02f83cd079e259c0558a39028a2682029c0410022051c1de83cf08d2021c029855d09ee1bc402880e112622ec4487809700e20e44083815d06b22d6c48f81831aa903861e783cd063e000c1cb817700fa02c2029c147013a25e44c08b370aa2014c4b78dbb07ca04844c185af197602b63c08a91127d014e0a3809d130225e42a88931166e0f3c1e687110de6) (ReplayFast.packedGroup 6 0xe7424d83c70dae12b402d809718da0d74024887e807b004401a894d070e007c01385610de2051c01e89a5160e0f940008a2b09ee326c228845b00c629140388a40806b007c01385610022051c01a803709ee01841ce83c91a420f3c5d8890f012e31b408e887706ba012607e827a806f007c2b080110052000400486e30dce194c45a8983130e25bc0f4858f0aaa34841e78bb108b6337c487809710ee177424180690d1a222c59c4035803e009c2b08011028e00f402480351936018c1de83cd079e11a40328037121602c40bb892f0ab6002c0258934806f007c00881471936116c22884f70ac21bc401b81110ab631b401089350a42083c2ce842100aa01e4040807b12ce025c0538860810325a404b80a710d501ee31585cd0182092203cc953012e029c43d4037924e2444494803700e3215460e85a910b602e429e406388b613dc03085610876099c08980ff06762ae420d4055803e00441ed83df07ca02f45b183e318821b7c33883ac806f007c00883db07ca02f44cf831f00aa2d8c60386df075a0ac42f04035803e009c2b0803d0de200440a383bd079e11a418f80350c82116c01b80570db21b5427f862102ea04fc04f81d10759015e22d8aef0a72359454b81d3149a02d201bc921006e244201ac3bd08d20c7c1e783cd0022007c0138561009200f43788147153600044a1899b12c2248451483e5012e11845c68bbd144e083c11f862b0b9a21d400a84ff031a09ec06080eb027221140fa80b70be6139c2108046804f007c0088147004e2cdc003856500ae237c51e8a351312153c2d783b708d20f1c36b84ad006a181c6cb839d00b6036c1ed835b0db213ac0ce4035804e015c4c486d70022007c0038167076e11a42568097078e237c2b281d900c6016c1fe83fb0146020c27383010ca602bc242847d015200d427d887e80b7025c600819b128202a202bc011028e007c013800700ae159459b81670e220f246908b0f079e2ec44c088b513062614487854f0b5e07a404b808b0de62edc02d83db07fa0fec1ad8cbb157a028c44c85870e42211c05486d909d606740ec89870c56173427386531ada11f202dc097116a30040cd8b5b0151015e2b2864d0876015c0ec80e5169a2bec1ce86a10d121aa431e8c68804f007c00880270aca012401e816b00b628f44a68a35134a04842a785af07ca1e041a7835300e21b040a2406382d628f44a68a35148a26942a7825b07ca04843c0834e80b705ac00881470e220ef41e683cf08d202cc03183e5024201942a7805a80e309fc0a54065823e2492031c31f028e267c4a9891103d2153c2d781110042035411f887b00fe161c69c886e804f00440a3804f0e22018c029816b0002288c4a1899b07ca04846e080270b5e0522031c04f0e2200440a386f3185e0e3418e8d710072311c1018dc100c6288c23088751b86032c633406380021b945a283cf181e248a02cc461030d00f63298c32800f2cdc003803c80af10ec0b9848309ce1aa403c8d33114901561e683cf1219013e5158aed000101261b980530de62eda020c781111e031c49f40378dce0002014c97f001200a2017c009000100a6003897e804f2bf40008a2480430c7c540401f8022009c00f8a3d004200a4234802f006e2c1c0008a2b00e20e5c1374037872201c40478a2b16060002017c147146a00bc01b4029828e00a40208b070002012451540418de2193c26b848b008100a65038a3d0ab2051c5768a35005226946de83e5012204844c4878100c609441a7402995da000451588df028e1bcc1c885170052262436b804f0959008600f80270022051c4a6802100aa11a42da8b07000228ac2ae8c9b02ba365c036839d198e25aa02ac6f1028e015458380011456157427b8c9b02ba18d42ea8d97073a0c7c02b40558de20c9402086350baa015451584f700af1b7c38d871d1612288202ac5d50c6a0c94000800913120e346198045027a0154040896a80832c0c0008a2b0aba021a010c011070e007c51e8027146a0084234803799a616d44d2402195da00045158a3d146a0a4c503805f070e15640f48021148a1bbc31a85d50c42094403d89a507ca04845664021946a16bc5768a0700be0e1c2ac81e911ba27cc50d84530c5a19bc0c78769134a136426d84df0d221a4c34c86470de60c940108989006e26f43bb879f0396057c02b833300b100de1c381e907b636242b785ab161220ac35987530f520bac62e4021870e0e34022816312d61ddc3cf82ef1409007e0138011008200844d88147003e00dc024c07119360e5c0ae80f7176100de00f86ff04ee012401b83c900ca022e0b5871112de26041f2812100b716bc0568b18806f0f244c1823b072e2d4200fc64f028e1bcc1c884d700e2026428b80e50a8a00bc29a801f005200dc1e486f3072202644c08979026e243c5d8804f846e022a01bc1e9136600dc19283db07d20f9c1b58117079226cc3888981116625d44bc89870b5e114c0cf85311056093c5478753106e226c0af81bb19ee016c4d740298c9e135c11d8cdb0a36044c07f841f0c05007e0a386f30722145c63f823b19b6044c07f801e804301040138011004204cc0a38029009e13dc3788c9b02ba18d42ea8d97073a0c7c36f871b0e3a1104290833b0c05013e0148293009e1bbc31a85d50c36351c3508b6a809f)) (q (ReplayFast.packedGroup 6 0x2dd400289c70ac2273c2468168800b1554002877e8023002447889d913ae1c444e88957002202241ea89150056007c4c7838d185e35c403288ab041e04344e688790116163c2aa820313a601ec01e8061138d00ae1ea8915072e0d5c6dc81cc803f0c7c4ab8711126e00ac04781111732274c37e87090cf6020c00f879b0a3d00ae49b800911e20d1c04a89570e2222fc4e489c3139a163c2aa8027139e00ac37889d300ba19ec03d8723138e22342b08653109207ac026842113aa116c048402b939a0c7c00488f10c8e012c045808d012621e406c833b0056064c55c40278b1e1b9c38885af09da001c0908cfd110a0fd41f981e71056208c3af87d114b6333c0738026812b1bfc66b8936812311f402b86a31829007e4e9831f12ae140c08880211732007c37e87070e1224dc041807d009a31b428f89d5049616742cf820319062992047c31f02222e64384806c811b0c7c07d82b304f6063405a85a117ee12f426285ff03521b4c02a408b981e2b4443c40898dae25ca004c0390011019661780651ae1021e4c78cd319ea1bfc49b408380da275c4e884eb09ee273c04185250b0e021c6b8898e810f00e4478854f13a60cbc45f89c906fe048437689d90e2216bc67a80070a5a20ac411824f0ea6222441b8beb0e4629ec64f867b0fb20f5a041c03911e2274427b84fb0dba275c4608083131e335c3c589d909ee273c090854f09f61b5427586dd118216bc67a80070a5a26a41ed824f106e29ec48a8021075a08140b64083871a0a5c66d820302d901b64eb80830dfa01b44ec4083810e24dc01c88f111822ecc6c98231048a21e427d85210bf610ec61989c70106263a043c39702ad01b646086470e1a30cc1cb898f126e01b4043852119fe127c3014087807223c4223843b0882271c27c851f0af2020c2ea8a8d06460c8443c408393aa099c034406d8c8e1c341cb893718662a244c7837313a200e447888c10bae06043408337046204bc452809300da271c21084fb0e3619b402f85591352334c18883ef139e326c133810108a2320c3fa846f04e2136416e86b28073275c1cc8083158e00e44d483c3122a040c11f829a8107255c1ea801109a6245201cc31f067e0cf456380de800b0dcc1e189a9063e16642818199118227240a380e307aa0cfc19e89570072083c120822d046604544e989370186032c0668cd706fe2b9c37988d913b20f6c1fe83fb1496094438880a3014a18ec61989d103c237ec4e78561138e0284317805f0ef21e8441c889918a2056414580050d6e3252040c7130cee1c8a03dc67b02e101e604b805b021e21e2038c001145a000c484406d848a21e427d8ccc80d319bc4e74065807203fc43c822d12ae044448a83d513ad00ce38d8122801300cc004897280b703f402d406381fe2ef202ec9d312ae086449b40118022275c4ab83c11351016e196817880b3167455640538aba0e5c527814f1b3a298c4a54047952e04fc0e281a8806b0c7c5de86df0766082c5ac402d82b62f6453d401f863e0e5c607816117323502001c00100060e1c5ce8053129e30bc6b883570466007c4b683cb1259000e00088f50002000c4e08029877a2922001c0010006331200fc10d01f6217a001c00103320c7c471801f0a06051c52483cd000625b44a78097009e217c07d8645031a01fc6b88735041e00a451f80eb0b0e269c52181e9034a015436a871d01ae02ec0e284bd097607d40a180b7022e15544b688e311960e9c0238035141202840164055831a34540e383b2800b06d4002400384ee000a028c7f508e1012612d86eb0d8e1b0c5ab8d090c2501065ab8d09183900de2798470803f00045248001003e0f244c540279b4a340c01b878e803f04cc18f83db0002051c2018405080e0f3c1e680410aaa007c38d871d12da24b405d80970112013c42f80fb031a19140138b8d00fe06a41078a43097612f40e281f5016e00d608b8147006a01241a381431a56011c504404f821a0e3a00fc3cd079e0c7c1ed8001075e0eb44b6892d180e0ac45cf8d150316217c05d868b003d012e08682450685012618f86cb134e24b41c68369181e30bc19f80390406217a020c001147d00de35b81fd06a900d64a78d1b072e0d5c6718db9121900be5f086b280531c6c0fb402781f6049a00fc00d010a08fc5e4401180da0172005c35106a6097c12e8b408003007c01380010016158437884f700a208bc5278011028e326c01483c9078e24ac2ad8c6d09362ec404b80a9083603a40534029803e009c0008561001608bc008814719361bc427b8051149e26241e7890f079a156c63689511362025c054804b0835002e01380010de2007c2b08a4f006e00a40178988800f04842a780068003007c00080350022051c0138141001630f4020816b07ca012451a89890242153c0cb4049879226042a7808a808326941e4896e8017007c2b2802704ee0e5c1ab8aa3149e1b4419e823900160f3443f40078b5e0102000c03502d600044cd83e5144600440a38027009e1c440038dc1072e0d5c6e18461057500d6013801f0022051c37983911b0e00d43808269000e00f6379831d181e0a5a01ac01f004e1bcc1c88d87009e26cc000801f004e1bcc1c88d870022051c28b800700b235c2013c01f0022051c0138561006a237c01e89890012000451584f700c2) (ReplayFast.packedGroup 6 0x1314163400b8a06009427d85211c2612f42d284a50af215ec36f800b002e006c0a181d117e611a400283bd0776257a017c03911e10096012802f0b4900565518014807b25b40008956805b00b401780250b4a001a015c4fb00550026004803480772b1c03983dd10bd00260f481e3121224b41cc81048007000c516839715462b4c6e9800910bd000e01f89090006276200ec42b0075006e00d801d0aed00ee4898a1f0002272201bc113019100361cc8ac7021615a419f83450dba0c840068520806b28fc00089d080330064157809702450036006816c806700340d04031801a2d62017c00d094100b600684a28057003420e4027801a22c2012c00d092d003e03a800e803f351c007401d88b6003a00dc6f5001d005e30385e0802b004443c401380060012008c00110bd003600b800d002a238c0008878801f27540008a4680170c8c564400982260d12003c4a7003a004c00d8419083a1472002c8bf1392270c4eb89d113b200244788011003e263c04a8007139a010c0138973139e002c007823f004a0434018803b122a0f0c4d4831f1a360cf449b87070e1233bc01589d30daa13f40028123138e22a42718486804b08fc00488f11386272445f898f012a009c4e786f10aaa163c5448711177a0d141a189a90e121b741f78045001e0214023853d0b5216045e38abc8017275c4e8800911e2004400389cd13b2010c4b989c3139222fc00f898f012a009c4e78711006600b448a802510f2303c384800a804b0c8457c400b8e2200244e6804312e6270c4e488bf11e2263c04a8027139e00b448a82b502de24dc37885550b1e2a2446080c30646191460784ff171a083c38389d30016039c01b803d1352063403f827b004a03ac09c803500aa07d417c87cb0e3a02fc44d8bf7005d00f647885551512263c4e489c3007a16a455e812503b6079c489403d931e0c4447885550a7a14e408b845115fe01043e489d50142015c4e34025841e030c0c6807f04f603ac08b813903ae015417c81f5157a1c745ed80a50b6616b405382a712261d2c3af84a9069e1cf4681812d004900de021897306462e344e984ff126e273447888c107b60fbc4d4818d00fe09ec5cf80eb0b42045c0eb828100d612f425d8539090e11444e3805f084e18bc01b400b9386272445f88f1131e009c4e784ff018624542aa858f15121c440058815103e206453388950ea62234609806f010200d445d8bcd07ea2ad41d885730f0a0e8201ac3f304ae0fac1a789a9022e09ea005c9c3139222fc478898f004e273c2aa858f15121c44667863716de144c36389c7085a10bc02b89d5007a2d846858c1303b600d434c83f302523424005403594fa00d201ec62b04b61f3c44887a716ae020414683f507e60752016c2b511e205bc49b86f10aaa163c04a898f117e27244e181e101c60f0c4d483e3177a1cd419f820f045a274c3848879018613fc68588910f4e1c8c0378081005a333c31b85130d8e1b0c2498805085e17a43d6873d04a60b343b2402d83c2207c40c8753107600b2019c9c3139222fc4eb89d113b20024478801f131e025400389cd004e273c02189730aaa163c54480110e220364019802b09d613fc5d5811510f2205440f8819012e08b41ab803d14ce22543a9888d135224dc4e98c1300de02041f783eb11762f32019c6f1139a23c43848561138e00cc48a811506460cf4120823313a6001449b4033918203ec43c8321012e019a015c0d91386272445f89d713a2276400488f1003e263c04a8007139a009c4e786f1008625cc2c78011056a1c444608d6508a200ac527845b00c224dc4ea8339067600cc1ed83ef07ea0fcc4d4803513a61a245c78077019a0eba01ac5550b1e307442d88530ea6296c4448c130c6e01bc0408ab4806715542c78711018220544438ccf0c6e144c39186c7009212d432e80410cfd00ae228800911e215544e3815d198e365c4e9839716de109c49b881b00be18bc5d34007801223c400f80951512263c00889d913a2275c0158973000e26a4043831107de273c3788c9b00a6114449b8033006a0444022c3c3122900d622884f70aba01b470989d308b601044ea403389ee15741f788c1022601b429089d3084210f44e3809d0ab2017c3178050800f0c7c003804b02260e3a003c009008a0c7c478809500320abc116833d0dfa1c24003812300661b54532868b058e1304262851c800f08b4544898f11e2230427c871d006a301c2c08a9707b614f400389ce80970024022831f118221e407f84fb15461c246f48521156612f4532819511622fcc55f82ad03a21002022c31f01aa013c02d887880570044004849b095a025c02d807910f2021402c802b0026110c2cf868b098e231c29181b109ca1b54084402b93a2276400488f10022007c4c78a89012a126c256809700b621e402289c706b21a0c4ea815d0056326c0348936808b23042b28c6d09ee066c4e783db000d007e00889d913a2007c4eb403d8bb229d2015c2b5158617e200fc6f3001219ac192801f12e6010c2568079012e016c43c808500b200ac221859f0b361a2c49a81b1035e1c2426380d1013500ae4608a6511521c6c34182c506021a3200fc66b0de600244788711071a30ec6178d7100ca346c0228915047e08b44e6893713a616540f081150aaa032c54e8a4b07b6))) (q (q (ReplayFast.packedGroup 3 0x15e436f803119fe0d0c021807d087a002a00bc31f0265001e000802908d200dc012802100c6005c42f80190e36001a012c037004e00ac000800d004600940168011006603fc022800a804f0e3461780471546009c0084029800200a2015c00114921b7427c81330daa00dc00c802a807301c44e640078daa147401980070e3e12fc260803f0071005e00b803c8013002401e403b807600f201bc0370079006600c803c808f0f7401e404581da00f2021cb8d0079010606a803c807f0abc01e4039858e00f2016c22d0079009e11f803c804b090401e401b948600044e94017977a00dc0318519005a0abc01385a50986) (ReplayFast.packedGroup 2 0xe1c01389a7000e15142ae8565146e0a4c50483bd0242017c337846902be00dc00787770ef21df400d8a67049e211c3a6862f0b62002c00880150186018c385820f003e34ac14685cb05e200742f9400b8002002c524400780022924003800b80822f02003c00100462924006802b004e005c00380330b3a)) (q (ReplayFast.packedGroup 1 0x23d2003c001079a2922001c003000e00ba001c0030026051c01c40078002000c03883990075000e002803500022924001894f13ee0024011800d1212) (ReplayFast.packedGroup 0 0x1400080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717932 : (runProg 6 (evenMask 217) (s1717932,get4 s1717932 0) p1717932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h58 h120 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z833,(R Z4107 u112 112),Z833,Z833⟩,(R (R Z1604 u96 96) u127 127),(R Z2589 u122 122)⟩,⟨⟨(R Z271 u5 5),Z3861,(R Z271 u5 5),(R Z271 u5 5)⟩,Z977,Z1867,(R u120 Z2780 120)⟩,⟨⟨Z477,(R Z3953 u112 112),Z477,Z477⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u124 Z3087 124)⟩,⟨⟨(R Z620 u5 5),Z4026,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1405,(R u101 Z2317 101),Z3439⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z882,(R Z4131 u127 127),Z882,Z882⟩,Z1712,Z2644⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1020,(R u101 Z1898 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u121 Z1270 121),(R Z2167 u122 122),(R u30 Z3178 30)⟩,⟨⟨Z674,Z4044,Z674,Z674⟩,(R u30 Z1450 30),(R (R Z2376 u112 112) u126 126),Z3509⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z908,(R Z4156 u126 126),Z908,Z908⟩,Z1755,(R u124 Z2681 124)⟩,⟨⟨Z386,(R Z3910 u96 96),Z386,Z386⟩,(R Z1124 u94 94),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,(R Z1338 u122 122),Z2221,Z3323⟩,⟨⟨Z728,(R Z4064 u127 127),Z728,Z728⟩,(R u30 Z1509 30),Z2450,Z3568⟩⟩,⟨⟨⟨Z163,Z3801,Z163,Z163⟩,Z940,Z1817,(R u37 Z2712 37)⟩,⟨⟨Z452,(R Z3937 u127 127),Z452,Z452⟩,(R u71 Z1167 71),(R Z2034 u56 56),Z2999⟩,⟨⟨Z572,Z4008,Z572,Z572⟩,Z1378,(R u124 Z2257 124),Z3385⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,Z1558,Z2537,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4113 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u30 Z1618 30),Z2606⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,Z992,(R u37 Z1873 37),(R u120 Z2792 120)⟩,⟨⟨Z481,(R Z3959 u127 127),Z481,Z481⟩,(R u57 Z1239 57),Z2126,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z626,(R Z4032 u126 126),Z626,Z626⟩,(R Z1416 u60 60),Z2330,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z892,Z4135,Z892,Z892⟩,Z1727,Z2650⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),Z1905,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z515,Z3975,Z515,Z515⟩,(R u121 Z1277 121),Z2185,Z3230⟩,⟨⟨(R Z699 u94 94),(R Z4050 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1489,Z2382,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z912,(R (R Z4167 u126 126) u127 127),Z912,Z912⟩,Z1759,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z401 1),Z3916,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z547,Z3993,Z547,Z547⟩,Z1347,Z2225,Z3333⟩,⟨⟨(R u71 Z740 71),(R Z4068 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1513 30),(R Z2461 u64 64),Z3574⟩⟩,⟨⟨⟨Z180,Z3821,Z180,Z180⟩,Z952,Z1830,(R u101 Z2732 101)⟩,⟨⟨Z456,Z3941,Z456,Z456⟩,(R u71 Z1175 71),(R Z2059 u112 112),(R u57 Z3013 57)⟩,⟨⟨Z581,Z4012,Z581,Z581⟩,Z1389,(R u124 Z2265 124),Z3412⟩,⟨⟨Z777,(R Z4089 u112 112),Z777,Z777⟩,Z1563,Z2553,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4117,Z866,Z866⟩,(R u37 (R u1 Z1666 1) 37),Z2619⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3878,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z996,(R u37 Z1885 37),Z2806⟩,⟨⟨Z485,Z3963,Z485,Z485⟩,(R u57 Z1248 57),(R Z2141 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z637,Z4036,Z637,Z637⟩,(R u124 Z1429 124),Z2342,Z3483⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,Z4141,Z899,Z899⟩,Z1734,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u7 Z344 7),Z3902,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1058,(R u37 Z1909 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,(R u30 Z1293 30),Z2195,(R Z3234 u64 64)⟩,⟨⟨(R Z704 u94 94),Z4054,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1497 u94 94),Z2389,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,Z1765,Z2689⟩,⟨⟨(R u65 Z424 65),Z3922,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,Z1363,Z2232,Z3338⟩,⟨⟨(R u71 Z748 71),(R (R Z4072 u96 96) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1518 30),(R u57 Z2497 57),Z3579⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,Z964,Z1842,(R u101 Z2745 101)⟩,⟨⟨Z462,(R Z3945 u96 96),Z462,Z462⟩,Z1199,(R u57 Z2074 57),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z590,Z4018,Z590,Z590⟩,Z1393,(R u37 Z2287 37),Z3425⟩,⟨⟨Z795,Z4094,Z795,Z795⟩,Z1569,(R Z2563 u58 58),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,Z4123,Z877,Z877⟩,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1006,(R u101 Z1891 101),Z2824⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R u57 Z1254 57),Z2156,(R u57 Z3118 57)⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,(R u124 Z1436 124),Z2348,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,(R Z4147 u112 112),Z904,Z904⟩,Z1751,Z2677⟩,⟨⟨(R u71 Z366 71),Z3906,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1108,(R u101 Z1932 101),(R u57 Z2921 57)⟩,⟨⟨Z532,Z3985,Z532,Z532⟩,Z1317,Z2217,Z3318⟩,⟨⟨(R u7 Z714 7),(R Z4058 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1502 30),(R (R Z2433 u112 112) u127 127),Z3559⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,Z924,Z1791,(R u124 Z2693 124)⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R u7 Z1148 7),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z568,Z4003,Z568,Z568⟩,Z1369,Z2241,Z3359⟩,⟨⟨Z764,(R (R Z4078 u96 96) u127 127),Z764,Z764⟩,(R u30 Z1525 30),(R u121 Z2523 121),Z3599⟩⟩,⟨⟨⟨Z188,Z3839,Z188,Z188⟩,Z971,Z1853,Z2770⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R u120 Z1212 120),(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨Z595,Z4022,Z595,Z595⟩,Z1397,(R u101 Z2310 101),Z3433⟩,⟨⟨(R u1 Z814 1),(R Z4102 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1577,Z2573,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4108,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u30 Z1607 30),(R Z2591 u122 122)⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,Z982,Z1868,(R u120 Z2783 120)⟩,⟨⟨Z478,Z3954,Z478,Z478⟩,(R u120 Z1227 120),Z2117,(R u124 Z3088 124)⟩,⟨⟨(R Z621 u5 5),(R Z4027 u112 112),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1406,(R u101 Z2320 101),Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z4132,Z884,Z884⟩,Z1723,Z2645⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3895,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1021,(R u101 Z1899 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z689,Z4045,Z689,Z689⟩,Z1473,(R (R Z2378 u112 112) u126 126),Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4157 u127 127),Z909,Z909⟩,Z1756,(R u124 Z2682 124)⟩,⟨⟨Z387,Z3912,Z387,Z387⟩,Z1125,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z544,Z3990,Z544,Z544⟩,(R (R Z1339 u94 94) u122 122),Z2222,Z3325⟩,⟨⟨(R u71 Z733 71),(R Z4065 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1510 30),(R Z2456 u64 64),Z3569⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,Z943,Z1818,(R u37 Z2716 37)⟩,⟨⟨Z453,(R Z3938 u127 127),Z453,Z453⟩,(R u71 Z1169 71),(R u120 Z2049 120),(R u57 Z3010 57)⟩,⟨⟨Z576,Z4009,Z576,Z576⟩,Z1381,(R u124 Z2259 124),Z3386⟩,⟨⟨Z774,Z4086,Z774,Z774⟩,Z1559,Z2541,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z856 65),Z4114,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u30 Z1620 30),Z2615⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,Z993,(R u37 Z1874 37),(R u120 Z2795 120)⟩,⟨⟨Z482,Z3960,Z482,Z482⟩,(R u57 Z1242 57),Z2132,(R u124 Z3098 124)⟩,⟨⟨Z628,(R Z4033 u127 127),Z628,Z628⟩,Z1423,Z2332,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R Z4138 u126 126),Z894,Z894⟩,Z1728,Z2651⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1047 u5 5),(R u37 Z1906 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z519,(R Z3978 u126 126),Z519,Z519⟩,(R u121 Z1279 121),Z2191,Z3231⟩,⟨⟨(R Z701 u94 94),Z4051,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1494 u94 94),Z2383,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,Z1760,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z415 65),Z3919,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z548,Z3994,Z548,Z548⟩,Z1349,Z2227,Z3334⟩,⟨⟨(R u71 Z742 71),(R Z4069 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1514 30),Z2488,Z3575⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,Z956,Z1831,(R u101 Z2738 101)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1182,Z2064,(R u57 Z3014 57)⟩,⟨⟨Z583,(R Z4015 u126 126),Z583,Z583⟩,Z1390,(R u124 Z2269 124),Z3415⟩,⟨⟨Z778,(R Z4090 u112 112),Z778,Z778⟩,Z1564,Z2554,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,(R Z4118 u112 112),Z868,Z868⟩,(R u37 (R u1 Z1672 1) 37),Z2620⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,Z997,(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,(R u57 Z1250 57),(R Z2143 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z638,Z4037,Z638,Z638⟩,(R u124 Z1430 124),Z2343,Z3485⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z901,Z4142,Z901,Z901⟩,Z1735,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z361 71),Z3903,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨Z526,Z3982,Z526,Z526⟩,(R u30 Z1305 30),Z2196,(R Z3235 u64 64)⟩,⟨⟨Z705,Z4055,Z705,Z705⟩,(R Z1498 u94 94),Z2392,Z3547⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,Z919,Z1773,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u65 Z430 65),Z3924,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z558,Z4000,Z558,Z558⟩,Z1364,Z2234,Z3339⟩,⟨⟨(R u71 Z749 71),(R Z4073 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1519 30),(R u57 Z2503 57),Z3582⟩⟩,⟨⟨⟨Z185,Z3833,Z185,Z185⟩,Z966,Z1843,Z2748⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z591,(R Z4019 u96 96),Z591,Z591⟩,Z1394,Z2299,Z3427⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4099 u126 126),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1571,(R Z2565 u58 58),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,(R Z4128 u126 126),Z878,Z878⟩,(R u101 (R u65 Z1698 65) 101),Z2641⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1017,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z497,Z3968,Z497,Z497⟩,Z1256,Z2158,(R u121 Z3149 121)⟩,⟨⟨(R u30 Z664 30),Z4041,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u124 Z1440 124),Z2354,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,(R Z4148 u112 112),Z905,Z905⟩,Z1752,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u71 Z367 71),Z3907,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1114,(R u101 Z1933 101),(R u57 Z2922 57)⟩,⟨⟨Z535,Z3986,Z535,Z535⟩,Z1328,Z2218,Z3319⟩,⟨⟨(R u7 Z716 7),Z4059,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1503 30),Z2437,Z3563⟩⟩,⟨⟨⟨Z159,Z3792,Z159,Z159⟩,Z926,Z1799,Z2700⟩,⟨⟨Z443,Z3930,Z443,Z443⟩,(R u7 Z1149 7),Z2022,(R u121 Z2943 121)⟩,⟨⟨Z569,Z4004,Z569,Z569⟩,Z1372,Z2251,Z3372⟩,⟨⟨Z765,Z4080,Z765,Z765⟩,Z1553,(R u121 Z2525 121),Z3610⟩⟩,⟨⟨⟨Z189,Z3840,Z189,Z189⟩,Z973,Z1854,Z2771⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,Z1399,(R u101 Z2311 101),Z3434⟩,⟨⟨(R u1 Z821 1),Z4104,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1590,Z2583,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4109,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u30 Z1608 30),(R Z2593 u122 122)⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,Z989,Z1869,Z2786⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,(R Z1229 u96 96),Z2122,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z624 u5 5),Z4028,(R Z624 u5 5),(R Z624 u5 5)⟩,Z1408,Z2325,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,(R Z4133 u112 112),Z887,Z887⟩,Z1724,Z2646⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,Z1022,(R u101 Z1901 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z512,(R Z3973 u112 112),Z512,Z512⟩,(R u121 Z1274 121),(R Z2169 u122 122),Z3225⟩,⟨⟨Z693,(R Z4048 u126 126),Z693,Z693⟩,Z1487,(R (R Z2379 u112 112) u126 126),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z4160 u126 126),Z910,Z910⟩,Z1757,Z2683⟩,⟨⟨(R u1 Z389 1),Z3913,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1126 u94 94),(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,(R (R Z1340 u94 94) u122 122),Z2223,Z3327⟩,⟨⟨(R u71 Z736 71),(R Z4066 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1511 30),(R Z2458 u64 64),Z3570⟩⟩,⟨⟨⟨Z178,Z3818,Z178,Z178⟩,Z945,Z1819,Z2722⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,(R u71 Z1172 71),(R u120 Z2053 120),(R u57 Z3011 57)⟩,⟨⟨Z578,(R Z4010 u112 112),Z578,Z578⟩,Z1384,(R u124 Z2263 124),Z3388⟩,⟨⟨Z775,Z4087,Z775,Z775⟩,Z1560,Z2548,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z4115,Z859,Z859⟩,(R Z1631 u64 64),Z2616⟩,⟨⟨(R u7 Z305 7),Z3876,(R u7 Z305 7),(R u7 Z305 7)⟩,Z994,(R u37 Z1875 37),Z2798⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,(R u57 Z1244 57),(R Z2138 u58 58),(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z631,Z4034,Z631,Z631⟩,(R u124 Z1424 124),Z2340,Z3469⟩⟩,⟨⟨⟨Z61,Z3733,Z61,Z61⟩,⟨Z895,(R Z4139 u127 127),Z895,Z895⟩,Z1729,Z2657⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u37 Z1907 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z522,(R Z3979 u127 127),Z522,Z522⟩,(R u121 Z1280 121),Z2193,(R Z3232 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4052,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1495 u94 94),Z2385,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z914,Z1761,(R u124 Z2687 124)⟩,⟨⟨(R u65 Z418 65),Z3920,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z549,(R Z3997 u126 126),Z549,Z549⟩,Z1355,Z2228,Z3335⟩,⟨⟨(R u71 Z745 71),(R Z4070 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1515 30),(R u57 Z2490 57),Z3577⟩⟩,⟨⟨⟨Z182,Z3824,Z182,Z182⟩,Z958,Z1839,(R u101 Z2740 101)⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,Z1187,(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z587,(R Z4016 u127 127),Z587,Z587⟩,Z1391,(R Z2271 u112 112),Z3417⟩,⟨⟨Z779,Z4091,Z779,Z779⟩,Z1565,Z2560,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4119 u112 112),Z873,Z873⟩,(R u37 (R u1 Z1677 1) 37),Z2630⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,(R u101 Z1889 101),Z2819⟩,⟨⟨Z488,(R Z3965 u96 96),Z488,Z488⟩,(R u57 Z1251 57),Z2145,(R u57 Z3116 57)⟩,⟨⟨Z644,Z4038,Z644,Z644⟩,Z1434,Z2345,Z3486⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z902,(R Z4145 u126 126),Z902,Z902⟩,Z1749,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z362 71),Z3904,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,(R u37 Z1911 37),(R u57 Z2919 57)⟩,⟨⟨Z529,Z3983,Z529,Z529⟩,(R Z1312 u58 58),Z2205,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1499,Z2406,Z3550⟩⟩,⟨⟨⟨Z155,Z3787,Z155,Z155⟩,Z921,Z1787,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u65 Z431 65),(R Z3925 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z560,Z4001,Z560,Z560⟩,Z1365,Z2236,Z3351⟩,⟨⟨(R u71 Z751 71),(R Z4074 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1520 30),(R u121 Z2516 121),Z3589⟩⟩,⟨⟨⟨Z186,Z3835,Z186,Z186⟩,Z969,Z1844,Z2753⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,(R Z1206 u56 56),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨⟨Z593,Z4020,Z593,Z593⟩,Z1395,(R u101 Z2304 101),Z3430⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4100 u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1572,(R Z2566 u58 58),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R Z4129 u126 126),Z879,Z879⟩,(R u101 (R u65 Z1703 65) 101),Z2642⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R u101 Z1895 101),(R u120 Z2833 120)⟩,⟨⟨Z499,Z3969,Z499,Z499⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u30 Z668 30),Z4042,(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1441 u96 96),Z2362,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R (R Z4151 u112 112) u126 126),Z906,Z906⟩,Z1753,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z368 71),Z3908,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R (R Z1336 u94 94) u122 122),Z2219,Z3321⟩,⟨⟨(R u7 Z723 7),Z4060,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1504 30),Z2439,Z3564⟩⟩,⟨⟨⟨Z160,Z3794,Z160,Z160⟩,Z932,Z1813,(R u37 Z2703 37)⟩,⟨⟨Z444,(R Z3935 u126 126),Z444,Z444⟩,(R u71 Z1161 71),Z2026,(R u121 Z2944 121)⟩,⟨⟨Z570,Z4005,Z570,Z570⟩,Z1373,(R u124 Z2252 124),Z3382⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,Z1554,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨Z190,Z3841,Z190,Z190⟩,Z974,Z1865,Z2773⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,Z1220,(R u121 Z2102 121),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z597,Z4024,Z597,Z597⟩,Z1400,(R u101 Z2313 101),Z3436⟩,⟨⟨(R u1 Z827 1),Z4105,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1591,Z2586,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4112 u126 126),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u30 Z1609 30),Z2594⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,Z991,Z1870,(R u120 Z2791 120)⟩,⟨⟨Z480,(R Z3958 u126 126),Z480,Z480⟩,Z1235,Z2124,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z625 u5 5),Z4029,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1411,Z2329,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z891,Z4134,Z891,Z891⟩,Z1726,Z2647⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z514,Z3974,Z514,Z514⟩,(R u121 Z1276 121),Z2170,Z3226⟩,⟨⟨Z696,(R Z4049 u127 127),Z696,Z696⟩,Z1488,(R (R Z2381 u112 112) u126 126),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,(R Z4161 u127 127),Z911,Z911⟩,Z1758,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u1 Z392 1),Z3914,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1127 u94 94),Z1957,(R u57 Z2928 57)⟩,⟨⟨Z546,(R Z3992 u112 112),Z546,Z546⟩,Z1341,Z2224,Z3328⟩,⟨⟨(R u71 Z739 71),(R Z4067 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1512 30),(R Z2460 u64 64),Z3572⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,Z948,Z1822,(R u101 Z2729 101)⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u71 Z1174 71),(R u120 Z2056 120),(R u57 Z3012 57)⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,Z1388,Z2264,Z3390⟩,⟨⟨Z776,Z4088,Z776,Z776⟩,Z1562,Z2551,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4116,Z864,Z864⟩,Z1659,Z2618⟩,⟨⟨(R u7 Z314 7),Z3877,(R u7 Z314 7),(R u7 Z314 7)⟩,Z995,(R u37 Z1876 37),(R Z2804 u126 126)⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,(R u57 Z1245 57),(R Z2140 u58 58),Z3105⟩,⟨⟨Z635,(R Z4035 u96 96),Z635,Z635⟩,Z1428,Z2341,Z3477⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z4140 u112 112),Z897,Z897⟩,Z1732,Z2663⟩,⟨⟨(R u7 Z343 7),Z3901,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u37 Z1908 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z523,Z3980,Z523,Z523⟩,Z1288,Z2194,(R Z3233 u64 64)⟩,⟨⟨(R Z703 u94 94),Z4053,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1496 u94 94),Z2388,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z916,Z1763,(R u124 Z2688 124)⟩,⟨⟨(R u65 Z422 65),Z3921,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨⟨Z552,(R Z3998 u127 127),Z552,Z552⟩,Z1362,Z2230,Z3337⟩,⟨⟨(R u71 Z746 71),(R Z4071 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1516 30),(R u57 Z2493 57),Z3578⟩⟩,⟨⟨⟨Z183,Z3825,Z183,Z183⟩,Z961,Z1840,(R u101 Z2742 101)⟩,⟨⟨Z461,Z3944,Z461,Z461⟩,Z1193,(R u57 Z2070 57),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z589,Z4017,Z589,Z589⟩,Z1392,Z2276,Z3424⟩,⟨⟨Z785,Z4092,Z785,Z785⟩,Z1566,(R Z2562 u58 58),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z4121,Z875,Z875⟩,(R u37 (R u1 Z1678 1) 37),Z2632⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1001,(R u101 Z1890 101),Z2821⟩,⟨⟨Z493,Z3966,Z493,Z493⟩,(R u57 Z1253 57),Z2154,(R u57 Z3117 57)⟩,⟨⟨(R Z647 u69 69),Z4039,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1435 124),Z2346,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,(R Z4146 u127 127),Z903,Z903⟩,Z1750,Z2676⟩,⟨⟨(R u71 Z365 71),Z3905,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1087 30),(R u37 Z1915 37),(R u57 Z2920 57)⟩,⟨⟨Z531,(R Z3984 u96 96),Z531,Z531⟩,Z1316,Z2211,Z3317⟩,⟨⟨(R u7 Z713 7),Z4057,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1501 30),(R (R Z2432 u112 112) u127 127),Z3551⟩⟩,⟨⟨⟨Z156,Z3789,Z156,Z156⟩,Z922,Z1788,(R u120 Z2692 120)⟩,⟨⟨Z436,(R Z3926 u112 112),Z436,Z436⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z563,(R Z4002 u96 96),Z563,Z563⟩,Z1366,Z2238,Z3352⟩,⟨⟨Z758,(R (R Z4077 u96 96) u126 126),Z758,Z758⟩,(R u30 Z1521 30),(R u121 Z2519 121),Z3591⟩⟩,⟨⟨⟨Z187,Z3837,Z187,Z187⟩,Z970,Z1845,Z2758⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,Z1209,(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨Z594,Z4021,Z594,Z594⟩,Z1396,(R u101 Z2307 101),Z3432⟩,⟨⟨Z811,(R Z4101 u127 127),Z811,Z811⟩,Z1574,(R Z2567 u58 58),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,(R Z4130 u127 127),Z880,Z880⟩,(R u101 (R u65 Z1704 65) 101),Z2643⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1019,(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨⟨Z500,Z3970,Z500,Z500⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u30 Z671 30),(R Z4043 u112 112),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1447,Z2373,Z3508⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z907,(R (R Z4152 u112 112) u127 127),Z907,Z907⟩,Z1754,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z369 71),(R Z3909 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1123 u94 94),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,(R (R Z1337 u94 94) u122 122),Z2220,Z3322⟩,⟨⟨(R u7 Z725 7),(R Z4063 u126 126),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1507 30),Z2444,Z3566⟩⟩,⟨⟨⟨Z161,Z3795,Z161,Z161⟩,Z935,Z1814,(R u37 Z2710 37)⟩,⟨⟨Z450,(R Z3936 u126 126),Z450,Z450⟩,(R u71 Z1163 71),Z2029,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z571,Z4007,Z571,Z571⟩,Z1375,Z2253,Z3384⟩,⟨⟨Z770,Z4084,Z770,Z770⟩,Z1557,(R u121 Z2532 121),Z3614⟩⟩,⟨⟨⟨Z192,Z3854,Z192,Z192⟩,Z976,Z1866,(R Z2776 u56 56)⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u124 Z3086 124)⟩,⟨⟨Z598,Z4025,Z598,Z598⟩,Z1402,(R u101 Z2316 101),Z3437⟩,⟨⟨(R u1 Z830 1),Z4106,(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R Z1603 u96 96) u127 127),(R Z2588 u122 122),Z3660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717932 ok1717932)
